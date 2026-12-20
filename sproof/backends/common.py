"""Shared native backend helpers: safe staging, bounded execution, and normalized evidence responses."""

from __future__ import annotations

import json
import os
import re
import signal
import subprocess
from pathlib import Path
from typing import Any

from sproof import ENGINE_NAME, ENGINE_VERSION, WIRE_VERSION
from sproof.evidence import (
    MAX_ARTIFACT_BYTES,
    EvidenceBundle,
    RequestError,
    canonical_json_bytes,
    join_pointer,
    sha256_bytes,
    sha256_file,
)

SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$", re.ASCII)
OBLIGATION_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.:-]{0,127}$", re.ASCII)


def validate_safe_rel_file(
    raw_obj: Any,
    base_dir: Path,
    pointer: str,
    *,
    max_bytes: int,
    label: str = "Artifact",
) -> tuple[Path, str]:
    """Validate a {path, sha256} descriptor strictly inside base_dir without symlinks or traversal."""
    if not isinstance(raw_obj, dict) or set(raw_obj.keys()) != {"path", "sha256"}:
        raise RequestError("shape", pointer, f"{label} descriptor must contain only 'path' and 'sha256'.")
    rel_str = raw_obj["path"]
    sha_str = raw_obj["sha256"]
    if not isinstance(rel_str, str) or not rel_str or rel_str.startswith("/") or "\\" in rel_str:
        raise RequestError("path", join_pointer(pointer, "path"), f"Unsafe or invalid relative path {rel_str!r}.")
    parts = Path(rel_str).parts
    if any(p in ("", ".", "..") for p in parts):
        raise RequestError("path", join_pointer(pointer, "path"), f"Path traversal is not permitted: {rel_str!r}.")
    if not isinstance(sha_str, str) or not SHA256_HEX_RE.fullmatch(sha_str):
        raise RequestError("digest", join_pointer(pointer, "sha256"), "Expected 64-character lowercase hex SHA-256.")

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
        raise RequestError("io", join_pointer(pointer, "path"), f"{label} file does not exist: {rel_str!r}.")
    size = resolved.stat().st_size
    if size > max_bytes:
        raise RequestError(
            "limit",
            join_pointer(pointer, "path"),
            f"{label} size {size} exceeds limit of {max_bytes} bytes.",
        )
    actual_sha = sha256_file(resolved)
    if actual_sha != sha_str:
        raise RequestError(
            "digest",
            join_pointer(pointer, "sha256"),
            f"SHA-256 mismatch for {rel_str!r}: expected {sha_str}, got {actual_sha}.",
        )
    return resolved, actual_sha


def run_bounded_subprocess(
    argv: list[str],
    *,
    timeout_s: float,
    cwd: Path,
) -> tuple[int | None, bytes, bytes, bool, bool]:
    """Execute a subprocess in its own process group with monotonic timeout and bounded output."""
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


def probe_tool_version(binary: Path) -> str:
    try:
        proc = subprocess.run(
            [str(binary), "--version"],
            capture_output=True,
            timeout=5.0,
            start_new_session=True,
        )
        out = (proc.stdout or proc.stderr).decode("utf-8", errors="replace").strip()
        return out.splitlines()[0] if out else "unknown"
    except Exception:
        return "unknown"


def generic_native_claim_sha256(
    *,
    semantics: str,
    harness_sha256: str,
    entry_symbol: str,
    unwind: int,
    obligation_raw: dict[str, Any],
) -> str:
    """Compute canonical claimSha256 for any native language backend."""
    payload = {
        "semantics": semantics,
        "harnessSha256": harness_sha256,
        "entry": entry_symbol,
        "unwind": unwind,
        "obligation": {
            "assertionId": obligation_raw["assertionId"],
            "domainNote": obligation_raw["domainNote"],
        },
    }
    return sha256_bytes(canonical_json_bytes(payload))


def finalize_native_response(
    *,
    bundle: EvidenceBundle,
    request_sha256: str,
    subject_kind: str,
    candidate_sha256: str,
    manifest_obj: dict[str, Any],
    toolchain: list[dict[str, Any]],
    obligation_id: str,
    claim_sha256: str,
    status: str,
    method: str | None,
    basis: str,
    reason: str | None,
    scope: dict[str, Any],
    details: dict[str, Any],
    result_artifacts: list[dict[str, str]],
    reachability: dict[str, Any] | None,
) -> dict[str, Any]:
    """Write native/manifest.json, verify all artifact digests, and return normalized v2 response."""
    manifest_bytes = (json.dumps(manifest_obj, sort_keys=True, indent=2) + "\n").encode("utf-8")
    manifest_art = bundle.write_artifact("native/manifest.json", manifest_bytes, index=True)

    result_entry: dict[str, Any] = {
        "id": obligation_id,
        "claim": "always",
        "claimSha256": claim_sha256,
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
            "kind": subject_kind,
            "sha256": candidate_sha256,
        },
        "manifest": manifest_obj,
        "manifestArtifact": manifest_art,
        "toolchain": toolchain,
        "results": [result_entry],
        "artifacts": all_artifacts,
    }
