"""Native Java bytecode verification adapter via pinned JBMC (§7)."""

from __future__ import annotations

import json
import os
import re
import shutil
import signal
import struct
import subprocess
import time
import zipfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from sproof import ENGINE_NAME, ENGINE_VERSION, NATIVE_SEMANTICS_VERSION, WIRE_VERSION
from sproof.evidence import (
    MAX_ARTIFACT_BYTES,
    MAX_NATIVE_JAR_COMPRESSED_BYTES,
    MAX_NATIVE_JAR_EXPANDED_BYTES,
    NATIVE_TIMEOUT_AGGREGATE_S,
    NATIVE_UNWIND_MAX,
    NATIVE_UNWIND_MIN,
    EvidenceBundle,
    InternalIntegrityError,
    RequestError,
    join_pointer,
    native_claim_sha256,
    sha256_bytes,
    sha256_file,
)

_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$", re.ASCII)
_JAVA_CLASS_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$", re.ASCII)
_OBLIGATION_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.:-]{0,127}$", re.ASCII)

# Disallowed runtime APIs in the narrow v1.1 bytecode subset (§7.1, §7.3)
_DISALLOWED_BYTECODE_PREFIXES = (
    b"java/lang/reflect/",
    b"java/lang/Thread",
    b"java/lang/Runnable",
    b"java/lang/Process",
    b"java/lang/Runtime",
    b"java/lang/ClassLoader",
    b"java/net/",
    b"java/io/File",
    b"java/nio/file/",
    b"sun/misc/Unsafe",
    b"jdk/internal/misc/Unsafe",
)


@dataclass(frozen=True)
class JavaConfig:
    """Trusted local configuration for JBMC and pinned model libraries."""

    jbmc_path: Path | None = None
    models_classpath: tuple[Path, ...] = ()
    timeout_aggregate_s: float = NATIVE_TIMEOUT_AGGREGATE_S


def _discover_jbmc_models(jbmc_path: Path, explicit: tuple[Path, ...]) -> list[Path]:
    if explicit:
        return [p for p in explicit if p.is_file()]
    resolved = jbmc_path.resolve()
    candidates = [
        resolved.parent.parent / "libexec" / "lib" / "core-models.jar",
        resolved.parent.parent / "libexec" / "lib" / "cprover-api.jar",
        resolved.parent.parent / "lib" / "core-models.jar",
        resolved.parent.parent / "lib" / "cprover-api.jar",
    ]
    return [p for p in candidates if p.is_file()]


def _discover_sibling_tool(jbmc_path: Path, name: str) -> Path | None:
    cand = jbmc_path.resolve().parent / name
    if cand.is_file():
        return cand
    found = shutil.which(name)
    return Path(found) if found else None


def _probe_jbmc_version(jbmc_path: Path) -> str:
    try:
        proc = subprocess.run(
            [str(jbmc_path), "--version"],
            capture_output=True,
            timeout=5.0,
            start_new_session=True,
        )
        out = (proc.stdout or proc.stderr).decode("utf-8", errors="replace").strip()
        return out.splitlines()[0] if out else "unknown"
    except Exception:
        return "unknown"


def _run_bounded(
    argv: list[str],
    *,
    timeout_s: float,
    cwd: Path,
) -> tuple[int | None, bytes, bytes, bool, bool]:
    proc = subprocess.Popen(
        argv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        cwd=str(cwd),
        start_new_session=True,
    )
    try:
        stdout_b, stderr_b = proc.communicate(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            stdout_b, stderr_b = proc.communicate(timeout=2.0)
        except Exception:
            stdout_b, stderr_b = b"", b""
        return None, stdout_b[:MAX_ARTIFACT_BYTES], stderr_b[:MAX_ARTIFACT_BYTES], True, False
    if len(stdout_b) > MAX_ARTIFACT_BYTES or len(stderr_b) > MAX_ARTIFACT_BYTES:
        return proc.returncode, stdout_b[:MAX_ARTIFACT_BYTES], stderr_b[:MAX_ARTIFACT_BYTES], False, True
    return proc.returncode, stdout_b, stderr_b, False, False


def _validate_safe_rel_jar(raw_obj: Any, base_dir: Path, pointer: str) -> tuple[Path, str]:
    if not isinstance(raw_obj, dict) or set(raw_obj.keys()) != {"path", "sha256"}:
        raise RequestError("shape", pointer, "JAR descriptor must contain only 'path' and 'sha256'.")
    rel_str = raw_obj["path"]
    sha_str = raw_obj["sha256"]
    if not isinstance(rel_str, str) or not rel_str or rel_str.startswith("/") or "\\" in rel_str:
        raise RequestError("path", join_pointer(pointer, "path"), f"Unsafe or invalid relative path {rel_str!r}.")
    parts = Path(rel_str).parts
    if any(p in ("", ".", "..") for p in parts):
        raise RequestError("path", join_pointer(pointer, "path"), f"Path traversal is not permitted: {rel_str!r}.")
    if not isinstance(sha_str, str) or not _SHA256_HEX_RE.fullmatch(sha_str):
        raise RequestError("digest", join_pointer(pointer, "sha256"), "Expected 64-character lowercase hex SHA-256.")

    # Reject symlinks anywhere along the relative path inside base_dir
    cur = base_dir
    for part in parts:
        cur = cur / part
        if cur.is_symlink():
            raise RequestError("path", join_pointer(pointer, "path"), f"Symlink path is not permitted: {rel_str!r}.")
    resolved = cur.resolve()
    base_resolved = base_dir.resolve()
    if base_resolved not in resolved.parents:
        raise RequestError("path", join_pointer(pointer, "path"), f"Path escapes request directory: {rel_str!r}.")
    if not resolved.is_file():
        raise RequestError("io", join_pointer(pointer, "path"), f"JAR file does not exist: {rel_str!r}.")
    size = resolved.stat().st_size
    if size > MAX_NATIVE_JAR_COMPRESSED_BYTES:
        raise RequestError(
            "limit",
            join_pointer(pointer, "path"),
            f"JAR size {size} exceeds compressed limit of {MAX_NATIVE_JAR_COMPRESSED_BYTES} bytes.",
        )
    actual_sha = sha256_file(resolved)
    if actual_sha != sha_str:
        raise RequestError(
            "digest",
            join_pointer(pointer, "sha256"),
            f"SHA-256 mismatch for {rel_str!r}: expected {sha_str}, got {actual_sha}.",
        )
    return resolved, actual_sha


def _check_classfile_capabilities(class_bytes: bytes, entry_name: str) -> str | None:
    """Inspect a Java .class file constant pool and method flags for disallowed features (§7.3).

    Returns a diagnostic string if unsupported, or None if within the narrow allowed subset.
    """
    if len(class_bytes) < 10 or class_bytes[:4] != b"\xca\xfe\xba\xbe":
        return f"Invalid classfile magic in {entry_name}"
    pos = 8
    cp_count = struct.unpack(">H", class_bytes[pos : pos + 2])[0]
    pos += 2
    idx = 1
    utf8_entries: list[bytes] = []
    while idx < cp_count:
        if pos >= len(class_bytes):
            return f"Truncated constant pool in {entry_name}"
        tag = class_bytes[pos]
        pos += 1
        if tag == 1:  # CONSTANT_Utf8
            length = struct.unpack(">H", class_bytes[pos : pos + 2])[0]
            pos += 2
            val = class_bytes[pos : pos + length]
            pos += length
            utf8_entries.append(val)
        elif tag in (3, 4):  # Integer, Float
            pos += 4
        elif tag in (5, 6):  # Long, Double (takes 2 slots)
            pos += 8
            idx += 1
        elif tag in (7, 8, 16, 19, 20):  # Class, String, MethodType, Module, Package
            pos += 2
        elif tag in (9, 10, 11, 12, 17, 18):  # Fieldref, Methodref, InterfaceMethodref, NameAndType, Dynamic, InvokeDynamic
            pos += 4
        elif tag == 15:  # MethodHandle
            pos += 3
        else:
            return f"Unsupported constant pool tag {tag} in {entry_name}"
        idx += 1

    for raw_u8 in utf8_entries:
        for prefix in _DISALLOWED_BYTECODE_PREFIXES:
            if prefix in raw_u8:
                return f"Disallowed API reference {prefix.decode('ascii')} in {entry_name}"

    # Skip access_flags(2), this_class(2), super_class(2)
    if pos + 6 > len(class_bytes):
        return f"Truncated class header in {entry_name}"
    pos += 6
    interfaces_count = struct.unpack(">H", class_bytes[pos : pos + 2])[0]
    pos += 2 + interfaces_count * 2
    if pos + 2 > len(class_bytes):
        return f"Truncated fields header in {entry_name}"
    fields_count = struct.unpack(">H", class_bytes[pos : pos + 2])[0]
    pos += 2
    for _ in range(fields_count):
        if pos + 8 > len(class_bytes):
            return f"Truncated field entry in {entry_name}"
        attr_count = struct.unpack(">H", class_bytes[pos + 6 : pos + 8])[0]
        pos += 8
        for _ in range(attr_count):
            if pos + 6 > len(class_bytes):
                return f"Truncated field attribute in {entry_name}"
            attr_len = struct.unpack(">I", class_bytes[pos + 2 : pos + 6])[0]
            pos += 6 + attr_len

    if pos + 2 > len(class_bytes):
        return f"Truncated methods header in {entry_name}"
    methods_count = struct.unpack(">H", class_bytes[pos : pos + 2])[0]
    pos += 2
    for _ in range(methods_count):
        if pos + 8 > len(class_bytes):
            return f"Truncated method entry in {entry_name}"
        access_flags = struct.unpack(">H", class_bytes[pos : pos + 2])[0]
        if access_flags & 0x0100:  # ACC_NATIVE
            return f"Native method is not permitted in {entry_name}"
        attr_count = struct.unpack(">H", class_bytes[pos + 6 : pos + 8])[0]
        pos += 8
        for _ in range(attr_count):
            if pos + 6 > len(class_bytes):
                return f"Truncated method attribute in {entry_name}"
            attr_len = struct.unpack(">I", class_bytes[pos + 2 : pos + 6])[0]
            pos += 6 + attr_len
    return None


def _inspect_jar(jar_path: Path, *, check_capabilities: bool) -> tuple[set[str], int, str | None]:
    """Validate JAR structure, expanded size, duplicate classes, manifest Class-Path, and bytecode subset.

    Returns (class_entry_names, total_uncompressed_bytes, unsupported_reason_detail).
    """
    classes: set[str] = set()
    total_expanded = 0
    try:
        with zipfile.ZipFile(jar_path, "r") as zf:
            seen_entries: set[str] = set()
            for info in zf.infolist():
                name = info.filename
                if name.startswith("/") or "\\" in name or ".." in Path(name).parts:
                    raise RequestError("path", "", f"Unsafe archive entry path {name!r} in {jar_path.name}.")
                if name in seen_entries:
                    return classes, total_expanded, f"Duplicate archive entry {name!r} in {jar_path.name}"
                seen_entries.add(name)
                total_expanded += info.file_size
                if total_expanded > MAX_NATIVE_JAR_EXPANDED_BYTES:
                    raise RequestError(
                        "limit",
                        "",
                        f"Expanded archive size exceeds limit of {MAX_NATIVE_JAR_EXPANDED_BYTES} bytes.",
                    )
                if name.upper() == "META-INF/MANIFEST.MF":
                    manifest_bytes = zf.read(info)
                    if b"class-path:" in manifest_bytes.lower():
                        return classes, total_expanded, f"Manifest Class-Path is not permitted in {jar_path.name}"
                if name.endswith(".class"):
                    classes.add(name)
                    if check_capabilities:
                        cbytes = zf.read(info)
                        err = _check_classfile_capabilities(cbytes, name)
                        if err is not None:
                            return classes, total_expanded, err
    except RequestError:
        raise
    except zipfile.BadZipFile as exc:
        raise RequestError("io", "", f"Invalid JAR/ZIP archive {jar_path.name}: {exc}") from exc
    return classes, total_expanded, None


def _parse_jbmc_json(raw_bytes: bytes) -> list[dict[str, Any]] | None:
    try:
        data = json.loads(raw_bytes.decode("utf-8"))
    except Exception:
        return None
    if not isinstance(data, list):
        return None
    return [x for x in data if isinstance(x, dict)]


def run_java_bytecode_request(
    raw: dict[str, Any],
    request_sha256: str,
    base_dir: Path,
    bundle: EvidenceBundle,
    config: JavaConfig,
) -> dict[str, Any]:
    """Validate and execute a java-bytecode verification job via pinned JBMC (§7)."""
    allowed_top = {"version", "kind", "candidate", "harness", "entryClass", "unwind", "obligation"}
    for key in raw:
        if key not in allowed_top:
            raise RequestError("shape", join_pointer("", key), f"Unknown top-level field {key!r}.")
    for req_key in ("candidate", "harness", "entryClass", "unwind", "obligation"):
        if req_key not in raw:
            raise RequestError("shape", "", f"Missing required top-level field {req_key!r}.")

    cand_path, cand_sha = _validate_safe_rel_jar(raw["candidate"], base_dir, "/candidate")
    harn_path, harn_sha = _validate_safe_rel_jar(raw["harness"], base_dir, "/harness")

    entry_class = raw["entryClass"]
    if not isinstance(entry_class, str) or not _JAVA_CLASS_RE.fullmatch(entry_class):
        raise RequestError("shape", "/entryClass", f"Invalid Java entryClass {entry_class!r}.")

    unwind = raw["unwind"]
    if isinstance(unwind, bool) or not isinstance(unwind, int):
        raise RequestError("type", "/unwind", "Field 'unwind' must be an integer.")
    if unwind < NATIVE_UNWIND_MIN or unwind > NATIVE_UNWIND_MAX:
        raise RequestError(
            "domain",
            "/unwind",
            f"Field 'unwind' ({unwind}) must be between {NATIVE_UNWIND_MIN} and {NATIVE_UNWIND_MAX}.",
        )

    ob_raw = raw["obligation"]
    if not isinstance(ob_raw, dict) or set(ob_raw.keys()) != {"id", "assertionId", "domainNote"}:
        raise RequestError(
            "shape",
            "/obligation",
            "Field 'obligation' must contain only 'id', 'assertionId', and 'domainNote'.",
        )
    ob_id = ob_raw["id"]
    assertion_id = ob_raw["assertionId"]
    domain_note = ob_raw["domainNote"]
    if not isinstance(ob_id, str) or not _OBLIGATION_ID_RE.fullmatch(ob_id):
        raise RequestError("shape", "/obligation/id", f"Invalid obligation id {ob_id!r}.")
    if not isinstance(assertion_id, str) or not assertion_id.strip():
        raise RequestError("shape", "/obligation/assertionId", "Field 'assertionId' must be a nonempty string.")
    if not isinstance(domain_note, str):
        raise RequestError("type", "/obligation/domainNote", "Field 'domainNote' must be a string.")

    claim_sha = native_claim_sha256(harn_sha, entry_class, unwind, ob_raw)
    scope = {
        "semantics": NATIVE_SEMANTICS_VERSION,
        "entryClass": entry_class,
        "assertionId": assertion_id,
        "unwind": unwind,
        "harnessSha256": harn_sha,
        "domainNote": domain_note,
    }

    # Stage read-only copies of candidate & harness JARs inside evidence bundle and re-verify hashes (§7.1)
    cand_bytes = cand_path.read_bytes()
    harn_bytes = harn_path.read_bytes()
    if sha256_bytes(cand_bytes) != cand_sha or sha256_bytes(harn_bytes) != harn_sha:
        raise InternalIntegrityError("Input JAR changed during staging.")

    staged_cand_art = bundle.write_artifact("native/staged/candidate.jar", cand_bytes, index=True)
    staged_harn_art = bundle.write_artifact("native/staged/harness.jar", harn_bytes, index=True)
    staged_cand = bundle.root / "native/staged/candidate.jar"
    staged_harn = bundle.root / "native/staged/harness.jar"

    # Helper to construct final native response
    def _finish(
        *,
        status: str,
        method: str | None,
        basis: str,
        reason: str | None,
        details: dict[str, Any],
        result_artifacts: list[dict[str, str]],
        reachability: dict[str, Any] | None,
        toolchain: list[dict[str, Any]],
        model_libs_manifest: list[dict[str, str]],
    ) -> dict[str, Any]:
        manifest_obj = {
            "semantics": NATIVE_SEMANTICS_VERSION,
            "candidateSha256": cand_sha,
            "harnessSha256": harn_sha,
            "entryClass": entry_class,
            "assertionId": assertion_id,
            "unwind": unwind,
            "domainNote": domain_note,
            "modelLibraries": model_libs_manifest,
            "toolchain": toolchain,
        }
        manifest_bytes = (json.dumps(manifest_obj, sort_keys=True, indent=2) + "\n").encode("utf-8")
        manifest_art = bundle.write_artifact("native/manifest.json", manifest_bytes, index=True)

        result_entry: dict[str, Any] = {
            "id": ob_id,
            "claim": "always",
            "claimSha256": claim_sha,
            "status": status,
            "method": method,
            "basis": basis,
            "scope": scope,
            "details": details,
            "artifacts": result_artifacts,
        }
        if reason is not None:
            result_entry["reason"] = reason
        if reachability is not None:
            result_entry["reachability"] = reachability

        all_artifacts = bundle.verify_all()
        return {
            "version": WIRE_VERSION,
            "engine": ENGINE_NAME,
            "engineVersion": ENGINE_VERSION,
            "requestSha256": request_sha256,
            "subject": {
                "kind": "java-bytecode",
                "sha256": cand_sha,
            },
            "manifest": manifest_obj,
            "manifestArtifact": manifest_art,
            "toolchain": toolchain,
            "results": [result_entry],
            "artifacts": all_artifacts,
        }

    # Check JBMC availability
    if config.jbmc_path is None or not config.jbmc_path.is_file():
        return _finish(
            status="unknown",
            method=None,
            basis="none",
            reason="missing_tool",
            details={"tool": "jbmc"},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=[],
            model_libs_manifest=[],
        )

    model_jars = _discover_jbmc_models(config.jbmc_path, config.models_classpath)
    if not model_jars:
        return _finish(
            status="unknown",
            method=None,
            basis="none",
            reason="unresolved_dependency",
            details={"message": "Pinned JBMC model libraries (core-models.jar / cprover-api.jar) not found."},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=[],
            model_libs_manifest=[],
        )

    jbmc_version = _probe_jbmc_version(config.jbmc_path)
    toolchain = [{
        "name": "jbmc",
        "version": jbmc_version,
        "sha256": sha256_file(config.jbmc_path),
    }]
    model_libs_manifest = [{"name": p.name, "sha256": sha256_file(p)} for p in model_jars]

    # Archive & bytecode preflight (§7.1, §7.3)
    cand_classes, cand_exp, cand_err = _inspect_jar(staged_cand, check_capabilities=True)
    if cand_err is not None:
        return _finish(
            status="unsupported",
            method=None,
            basis="none",
            reason="unsupported_bytecode",
            details={"message": cand_err},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=toolchain,
            model_libs_manifest=model_libs_manifest,
        )

    harn_classes, harn_exp, harn_err = _inspect_jar(staged_harn, check_capabilities=True)
    if harn_err is not None:
        return _finish(
            status="unsupported",
            method=None,
            basis="none",
            reason="unsupported_bytecode",
            details={"message": harn_err},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=toolchain,
            model_libs_manifest=model_libs_manifest,
        )

    if cand_exp + harn_exp > MAX_NATIVE_JAR_EXPANDED_BYTES:
        raise RequestError(
            "limit",
            "",
            f"Combined expanded JAR size exceeds limit of {MAX_NATIVE_JAR_EXPANDED_BYTES} bytes.",
        )

    # Check class shadowing across candidate, harness, and model libraries (§7.1)
    overlap_ch = cand_classes & harn_classes
    if overlap_ch:
        return _finish(
            status="unsupported",
            method=None,
            basis="none",
            reason="unsupported_bytecode",
            details={"message": f"Candidate and harness shadow classes: {sorted(overlap_ch)[:5]}"},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=toolchain,
            model_libs_manifest=model_libs_manifest,
        )

    model_classes: set[str] = set()
    for mj in model_jars:
        mc, _, _ = _inspect_jar(mj, check_capabilities=False)
        model_classes.update(mc)
    shadow_models = (cand_classes | harn_classes) & model_classes
    if shadow_models:
        return _finish(
            status="unsupported",
            method=None,
            basis="none",
            reason="unsupported_bytecode",
            details={"message": f"JAR shadows pinned model library classes: {sorted(shadow_models)[:5]}"},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=toolchain,
            model_libs_manifest=model_libs_manifest,
        )

    entry_class_file = entry_class.replace(".", "/") + ".class"
    if entry_class_file not in harn_classes:
        return _finish(
            status="unknown",
            method=None,
            basis="none",
            reason="unresolved_dependency",
            details={"message": f"Entry class {entry_class!r} not found in harness JAR."},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=toolchain,
            model_libs_manifest=model_libs_manifest,
        )

    # Isolated working directory for JBMC invocations
    workdir = bundle.root / "native" / "workdir"
    workdir.mkdir(parents=True, exist_ok=True)
    cp_str = os.pathsep.join([str(staged_harn), str(staged_cand), *(str(p) for p in model_jars)])

    deadline = time.monotonic() + config.timeout_aggregate_s
    result_artifacts: list[dict[str, str]] = [staged_cand_art, staged_harn_art]

    def _remaining() -> float:
        return max(0.0, deadline - time.monotonic())

    # Step A: Property inventory
    rc_inv, out_inv, err_inv, to_inv, ex_inv = _run_bounded(
        [str(config.jbmc_path), "--classpath", cp_str, entry_class, "--show-properties", "--json-ui"],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_inv:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="timeout",
            details={"phase": "inventory"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )
    if ex_inv:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="resource_limit",
            details={"phase": "inventory"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    inv_art = bundle.write_artifact("native/properties.json", out_inv, index=True)
    result_artifacts.append(inv_art)

    inv_items = _parse_jbmc_json(out_inv)
    if rc_inv != 0 or inv_items is None:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="tool_error",
            details={"phase": "inventory", "exitCode": rc_inv, "stderr": err_inv.decode("utf-8", errors="replace")[:400]},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    discovered_props: list[dict[str, Any]] = []
    for item in inv_items:
        if isinstance(item.get("properties"), list):
            discovered_props.extend(p for p in item["properties"] if isinstance(p, dict))

    matching_props = [p for p in discovered_props if p.get("name") == assertion_id]
    if len(matching_props) != 1:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="property_missing",
            details={"assertionId": assertion_id, "matchCount": len(matching_props)},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    # Verify target assertion belongs to the harness entryClass
    harness_prefix = f"java::{entry_class}."
    if not assertion_id.startswith(harness_prefix):
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="property_missing",
            details={"message": f"Target assertion {assertion_id!r} does not belong to harness {entry_class!r}."},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    # Step B: Bounded verification with unwinding assertions and traces
    if _remaining() <= 0.0:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="timeout",
            details={"phase": "verify"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    rc_ver, out_ver, err_ver, to_ver, ex_ver = _run_bounded(
        [
            str(config.jbmc_path),
            "--classpath", cp_str,
            entry_class,
            "--unwind", str(unwind),
            "--unwinding-assertions",
            "--trace",
            "--json-ui",
        ],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_ver:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="timeout",
            details={"phase": "verify"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )
    if ex_ver:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="resource_limit",
            details={"phase": "verify"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    ver_art = bundle.write_artifact("native/verify.json", out_ver, index=True)
    result_artifacts.append(ver_art)

    ver_items = _parse_jbmc_json(out_ver)
    # JBMC exits 0 on SUCCESS, 10 on FAILURE (counterexample found)
    if ver_items is None or rc_ver not in (0, 10):
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="malformed_output",
            details={"phase": "verify", "exitCode": rc_ver, "stderr": err_ver.decode("utf-8", errors="replace")[:400]},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    prop_results: list[dict[str, Any]] = []
    cprover_status: str | None = None
    for item in ver_items:
        if isinstance(item.get("result"), list):
            prop_results.extend(r for r in item["result"] if isinstance(r, dict))
        if isinstance(item.get("cProverStatus"), str):
            cprover_status = item["cProverStatus"]

    by_prop = {r.get("property"): r for r in prop_results if isinstance(r.get("property"), str)}
    target_res = by_prop.get(assertion_id)
    if target_res is None:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="property_missing",
            details={"assertionId": assertion_id, "message": "Target assertion missing from verification output."},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    # Definitive target assertion failure with trace -> disproven (§7.3)
    if target_res.get("status") == "FAILURE":
        trace = target_res.get("trace")
        if isinstance(trace, list) and len(trace) > 0:
            trace_bytes = (json.dumps({"property": assertion_id, "trace": trace}, indent=2) + "\n").encode("utf-8")
            trace_art = bundle.write_artifact("native/trace.json", trace_bytes, index=True)
            result_artifacts.append(trace_art)
            return _finish(
                status="disproven",
                method="jbmc_bounded",
                basis="bounded_tool",
                reason=None,
                details={
                    "violatedProperty": assertion_id,
                    "cProverStatus": cprover_status,
                    "replayStatus": "not_run",
                    "traceArtifact": trace_art["path"],
                    "traceSteps": len(trace),
                },
                result_artifacts=result_artifacts,
                reachability={"status": "reachable_via_counterexample", "property": assertion_id},
                toolchain=toolchain,
                model_libs_manifest=model_libs_manifest,
            )
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="malformed_output",
            details={"message": "Target assertion reported FAILURE without a counterexample trace."},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    # Check unwinding assertions and safety prerequisites (§7.3)
    unwind_failures = [
        p for p, r in by_prop.items() if ".unwind." in p and r.get("status") != "SUCCESS"
    ]
    if unwind_failures:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="unwind_incomplete",
            details={"failedUnwindProperties": unwind_failures, "unwind": unwind},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    safety_failures = [
        p for p, r in by_prop.items() if p != assertion_id and r.get("status") == "FAILURE"
    ]
    if safety_failures:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="safety_failure",
            details={"failedSafetyProperties": safety_failures},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    non_success = [p for p, r in by_prop.items() if r.get("status") != "SUCCESS"]
    if non_success or cprover_status != "success":
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="tool_error",
            details={"nonSuccessProperties": non_success, "cProverStatus": cprover_status},
            result_artifacts=result_artifacts, reachability=None,
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    # Step C: Independent reachability check via symtab2gb + goto-instrument + jbmc --gb (§7.3)
    symtab2gb = _discover_sibling_tool(config.jbmc_path, "symtab2gb")
    goto_instrument = _discover_sibling_tool(config.jbmc_path, "goto-instrument")
    if symtab2gb is None or goto_instrument is None:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="reachability_unknown",
            details={"message": "symtab2gb or goto-instrument unavailable for reachability check."},
            result_artifacts=result_artifacts,
            reachability={"status": "unknown"},
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    if _remaining() <= 0.0:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="reachability_unknown",
            details={"phase": "reachability", "message": "Aggregate timeout exhausted."},
            result_artifacts=result_artifacts,
            reachability={"status": "unknown"},
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    rc_st, out_st, _, to_st, ex_st = _run_bounded(
        [str(config.jbmc_path), "--classpath", cp_str, entry_class, "--show-symbol-table", "--json-ui"],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    st_items = _parse_jbmc_json(out_st) if (not to_st and not ex_st and rc_st == 0) else None
    symtab_obj = next((x["symbolTable"] for x in (st_items or []) if "symbolTable" in x), None)
    if symtab_obj is None:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="reachability_unknown",
            details={"message": "Failed to export symbol table for reachability check."},
            result_artifacts=result_artifacts,
            reachability={"status": "unknown"},
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    sym_json_path = workdir / "symtab.json"
    gb_path = workdir / "program.gb"
    reach_gb_path = workdir / "reach.gb"
    sym_json_path.write_text(json.dumps({"symbolTable": symtab_obj}), encoding="utf-8")

    rc_gb, _, _, to_gb, _ = _run_bounded(
        [str(symtab2gb), str(sym_json_path), "--out", str(gb_path)],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_gb or rc_gb != 0:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="reachability_unknown",
            details={"message": "symtab2gb failed during reachability check."},
            result_artifacts=result_artifacts,
            reachability={"status": "unknown"},
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    main_fn = f"java::{entry_class}.main:([Ljava/lang/String;)V"
    rc_gi, _, _, to_gi, _ = _run_bounded(
        [str(goto_instrument), "--insert-final-assert-false", main_fn, str(gb_path), str(reach_gb_path)],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_gi or rc_gi != 0:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="reachability_unknown",
            details={"message": "goto-instrument failed during reachability check."},
            result_artifacts=result_artifacts,
            reachability={"status": "unknown"},
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    rc_rc, out_rc, _, to_rc, ex_rc = _run_bounded(
        [str(config.jbmc_path), "--gb", str(reach_gb_path), "--unwind", str(unwind), "--trace", "--json-ui"],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_rc or ex_rc:
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="reachability_unknown",
            details={"message": "Reachability check timed out or exceeded output limit."},
            result_artifacts=result_artifacts,
            reachability={"status": "unknown"},
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    reach_art = bundle.write_artifact("native/reachability.json", out_rc, index=True)
    result_artifacts.append(reach_art)

    rc_items = _parse_jbmc_json(out_rc)
    if rc_items is None or rc_rc not in (0, 10):
        return _finish(
            status="unknown", method="jbmc_bounded", basis="none", reason="reachability_unknown",
            details={"message": "Malformed reachability output from JBMC."},
            result_artifacts=result_artifacts,
            reachability={"status": "unknown"},
            toolchain=toolchain, model_libs_manifest=model_libs_manifest,
        )

    reach_props: list[dict[str, Any]] = []
    for item in rc_items:
        if isinstance(item.get("result"), list):
            reach_props.extend(r for r in item["result"] if isinstance(r, dict))

    # The inserted final assert(false) in harness main has property starting with main_fn
    # and distinct from the original assertionId and uncaught-exception (.1)
    reach_hit = next(
        (
            r for r in reach_props
            if isinstance(r.get("property"), str)
            and r["property"].startswith(main_fn)
            and r["property"] != assertion_id
            and r.get("status") == "FAILURE"
            and isinstance(r.get("trace"), list)
            and len(r["trace"]) > 0
        ),
        None,
    )

    if reach_hit is None:
        return _finish(
            status="unknown",
            method="jbmc_bounded",
            basis="none",
            reason="assertion_unreachable",
            details={"message": f"Target assertion {assertion_id!r} was not proven reachable under harness inputs."},
            result_artifacts=result_artifacts,
            reachability={"status": "unreachable", "artifact": reach_art["path"]},
            toolchain=toolchain,
            model_libs_manifest=model_libs_manifest,
        )

    return _finish(
        status="proven",
        method="jbmc_bounded",
        basis="bounded_tool",
        reason=None,
        details={
            "checkedProperties": len(by_prop),
            "cProverStatus": cprover_status,
            "unwind": unwind,
            "replayStatus": "not_applicable",
        },
        result_artifacts=result_artifacts,
        reachability={
            "status": "reachable",
            "goalProperty": reach_hit["property"],
            "witnessSteps": len(reach_hit["trace"]),
            "artifact": reach_art["path"],
        },
        toolchain=toolchain,
        model_libs_manifest=model_libs_manifest,
    )
