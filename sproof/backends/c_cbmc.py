"""Native C/C++ verification backend via pinned CBMC (kind: 'c-cbmc')."""

from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from sproof.backends.common import (
    OBLIGATION_ID_RE,
    finalize_native_response,
    generic_native_claim_sha256,
    probe_tool_version,
    run_bounded_subprocess,
    validate_safe_rel_file,
)
from sproof.evidence import (
    MAX_REQUEST_BYTES,
    NATIVE_TIMEOUT_AGGREGATE_S,
    NATIVE_UNWIND_MAX,
    NATIVE_UNWIND_MIN,
    EvidenceBundle,
    InternalIntegrityError,
    RequestError,
    join_pointer,
    sha256_bytes,
    sha256_file,
)

C_CBMC_SEMANTICS_VERSION = "c-cbmc-v1"
_C_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,127}$", re.ASCII)
_MAX_C_SOURCE_BYTES = 4 * MAX_REQUEST_BYTES  # 4 MiB per C/C++ translation unit

# Disallowed OS / concurrency / inline-asm patterns in narrow bounded C subset
_DISALLOWED_C_PATTERNS = (
    (re.compile(r"\b(?:system|popen|fork|vfork|execv|execl|execve|execvp)\s*\("), "process execution"),
    (re.compile(r"\bpthread_[a-z0-9_]+\s*\("), "POSIX threads"),
    (re.compile(r"#\s*include\s*[<\"](?:sys/socket\.h|netdb\.h|arpa/inet\.h|pthread\.h)[>\"]"), "networking/threading header"),
    (re.compile(r"\b(?:__asm__|__asm|asm)\b"), "inline assembly"),
)


@dataclass(frozen=True)
class CbmcConfig:
    """Trusted local configuration for pinned CBMC executable."""

    cbmc_path: Path | None = None
    timeout_aggregate_s: float = NATIVE_TIMEOUT_AGGREGATE_S


def _check_c_capabilities(source_text: str, label: str) -> str | None:
    for pattern, desc in _DISALLOWED_C_PATTERNS:
        if pattern.search(source_text):
            return f"Disallowed C/C++ feature ({desc}) in {label}"
    return None


def _parse_cbmc_json(raw_bytes: bytes) -> list[dict[str, Any]] | None:
    try:
        data = json.loads(raw_bytes.decode("utf-8"))
    except Exception:
        return None
    if not isinstance(data, list):
        return None
    return [x for x in data if isinstance(x, dict)]


def run_c_cbmc_request(
    raw: dict[str, Any],
    request_sha256: str,
    base_dir: Path,
    bundle: EvidenceBundle,
    config: CbmcConfig,
) -> dict[str, Any]:
    """Validate and execute a C/C++ bounded verification job via pinned CBMC."""
    allowed_top = {"version", "kind", "candidate", "harness", "entryFunction", "unwind", "obligation"}
    for key in raw:
        if key not in allowed_top:
            raise RequestError("shape", join_pointer("", key), f"Unknown top-level field {key!r}.")
    for req_key in ("candidate", "harness", "entryFunction", "unwind", "obligation"):
        if req_key not in raw:
            raise RequestError("shape", "", f"Missing required top-level field {req_key!r}.")

    cand_path, cand_sha = validate_safe_rel_file(
        raw["candidate"], base_dir, "/candidate", max_bytes=_MAX_C_SOURCE_BYTES, label="C candidate"
    )
    harn_path, harn_sha = validate_safe_rel_file(
        raw["harness"], base_dir, "/harness", max_bytes=_MAX_C_SOURCE_BYTES, label="C harness"
    )

    entry_fn = raw["entryFunction"]
    if not isinstance(entry_fn, str) or not _C_IDENT_RE.fullmatch(entry_fn):
        raise RequestError("shape", "/entryFunction", f"Invalid C entryFunction {entry_fn!r}.")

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
    if not isinstance(ob_id, str) or not OBLIGATION_ID_RE.fullmatch(ob_id):
        raise RequestError("shape", "/obligation/id", f"Invalid obligation id {ob_id!r}.")
    if not isinstance(assertion_id, str) or not assertion_id.strip():
        raise RequestError("shape", "/obligation/assertionId", "Field 'assertionId' must be a nonempty string.")
    if not isinstance(domain_note, str):
        raise RequestError("type", "/obligation/domainNote", "Field 'domainNote' must be a string.")

    claim_sha = generic_native_claim_sha256(
        semantics=C_CBMC_SEMANTICS_VERSION,
        harness_sha256=harn_sha,
        entry_symbol=entry_fn,
        unwind=unwind,
        obligation_raw=ob_raw,
    )
    scope = {
        "semantics": C_CBMC_SEMANTICS_VERSION,
        "entryFunction": entry_fn,
        "assertionId": assertion_id,
        "unwind": unwind,
        "harnessSha256": harn_sha,
        "domainNote": domain_note,
    }

    cand_bytes = cand_path.read_bytes()
    harn_bytes = harn_path.read_bytes()
    if sha256_bytes(cand_bytes) != cand_sha or sha256_bytes(harn_bytes) != harn_sha:
        raise InternalIntegrityError("Input C source changed during staging.")

    cand_ext = cand_path.suffix if cand_path.suffix in (".c", ".cc", ".cpp") else ".c"
    harn_ext = harn_path.suffix if harn_path.suffix in (".c", ".cc", ".cpp") else ".c"
    staged_cand_rel = f"native/staged/candidate{cand_ext}"
    staged_harn_rel = f"native/staged/harness{harn_ext}"
    staged_cand_art = bundle.write_artifact(staged_cand_rel, cand_bytes, index=True)
    staged_harn_art = bundle.write_artifact(staged_harn_rel, harn_bytes, index=True)
    staged_cand = bundle.root / staged_cand_rel
    staged_harn = bundle.root / staged_harn_rel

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
    ) -> dict[str, Any]:
        manifest_obj = {
            "semantics": C_CBMC_SEMANTICS_VERSION,
            "candidateSha256": cand_sha,
            "harnessSha256": harn_sha,
            "entryFunction": entry_fn,
            "assertionId": assertion_id,
            "unwind": unwind,
            "domainNote": domain_note,
            "toolchain": toolchain,
        }
        return finalize_native_response(
            bundle=bundle,
            request_sha256=request_sha256,
            subject_kind="c-cbmc",
            candidate_sha256=cand_sha,
            manifest_obj=manifest_obj,
            toolchain=toolchain,
            obligation_id=ob_id,
            claim_sha256=claim_sha,
            status=status,
            method=method,
            basis=basis,
            reason=reason,
            scope=scope,
            details=details,
            result_artifacts=result_artifacts,
            reachability=reachability,
        )

    if config.cbmc_path is None or not config.cbmc_path.is_file():
        return _finish(
            status="unknown",
            method=None,
            basis="none",
            reason="missing_tool",
            details={"tool": "cbmc"},
            result_artifacts=[staged_cand_art, staged_harn_art],
            reachability=None,
            toolchain=[],
        )

    toolchain = [{
        "name": "cbmc",
        "version": probe_tool_version(config.cbmc_path),
        "sha256": sha256_file(config.cbmc_path),
    }]

    # Capability preflight on C/C++ source
    cand_err = _check_c_capabilities(cand_bytes.decode("utf-8", errors="replace"), cand_path.name)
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
        )
    harn_err = _check_c_capabilities(harn_bytes.decode("utf-8", errors="replace"), harn_path.name)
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
        )

    workdir = bundle.root / "native" / "workdir"
    workdir.mkdir(parents=True, exist_ok=True)
    deadline = time.monotonic() + config.timeout_aggregate_s
    result_artifacts: list[dict[str, str]] = [staged_cand_art, staged_harn_art]

    def _remaining() -> float:
        return max(0.0, deadline - time.monotonic())

    safety_flags = [
        "--bounds-check",
        "--pointer-check",
        "--signed-overflow-check",
        "--div-by-zero-check",
    ]

    # Step A: Property inventory
    rc_inv, out_inv, err_inv, to_inv, ex_inv = run_bounded_subprocess(
        [
            str(config.cbmc_path),
            str(staged_harn),
            str(staged_cand),
            "--function", entry_fn,
            *safety_flags,
            "--show-properties",
            "--json-ui",
        ],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_inv:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="timeout",
            details={"phase": "inventory"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain,
        )
    if ex_inv:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="resource_limit",
            details={"phase": "inventory"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain,
        )

    inv_art = bundle.write_artifact("native/properties.json", out_inv, index=True)
    result_artifacts.append(inv_art)

    inv_items = _parse_cbmc_json(out_inv)
    if rc_inv != 0 or inv_items is None:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="tool_error",
            details={"phase": "inventory", "exitCode": rc_inv, "stderr": err_inv.decode("utf-8", errors="replace")[:400]},
            result_artifacts=result_artifacts, reachability=None, toolchain=toolchain,
        )

    discovered_props: list[dict[str, Any]] = []
    for item in inv_items:
        if isinstance(item.get("properties"), list):
            discovered_props.extend(p for p in item["properties"] if isinstance(p, dict))

    matching = [p for p in discovered_props if p.get("name") == assertion_id]
    if len(matching) != 1 or not assertion_id.startswith(f"{entry_fn}."):
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="property_missing",
            details={"assertionId": assertion_id, "matchCount": len(matching)},
            result_artifacts=result_artifacts, reachability=None, toolchain=toolchain,
        )
    target_prop_meta = matching[0]
    target_loc = target_prop_meta.get("sourceLocation") or {}
    target_line = str(target_loc.get("line", ""))

    # Step B: Bounded assertion & safety verification
    rc_ver, out_ver, err_ver, to_ver, ex_ver = run_bounded_subprocess(
        [
            str(config.cbmc_path),
            str(staged_harn),
            str(staged_cand),
            "--function", entry_fn,
            "--unwind", str(unwind),
            "--unwinding-assertions",
            *safety_flags,
            "--trace",
            "--json-ui",
        ],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_ver:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="timeout",
            details={"phase": "verify"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain,
        )
    if ex_ver:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="resource_limit",
            details={"phase": "verify"}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain,
        )

    ver_art = bundle.write_artifact("native/verify.json", out_ver, index=True)
    result_artifacts.append(ver_art)

    ver_items = _parse_cbmc_json(out_ver)
    if ver_items is None or rc_ver not in (0, 10):
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="malformed_output",
            details={"phase": "verify", "exitCode": rc_ver, "stderr": err_ver.decode("utf-8", errors="replace")[:400]},
            result_artifacts=result_artifacts, reachability=None, toolchain=toolchain,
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
            status="unknown", method="cbmc_bounded", basis="none", reason="property_missing",
            details={"assertionId": assertion_id}, result_artifacts=result_artifacts,
            reachability=None, toolchain=toolchain,
        )

    if target_res.get("status") == "FAILURE":
        trace = target_res.get("trace")
        if isinstance(trace, list) and len(trace) > 0:
            trace_bytes = (json.dumps({"property": assertion_id, "trace": trace}, indent=2) + "\n").encode("utf-8")
            trace_art = bundle.write_artifact("native/trace.json", trace_bytes, index=True)
            result_artifacts.append(trace_art)
            return _finish(
                status="disproven",
                method="cbmc_bounded",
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
            )
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="malformed_output",
            details={"message": "Target assertion reported FAILURE without a counterexample trace."},
            result_artifacts=result_artifacts, reachability=None, toolchain=toolchain,
        )

    unwind_failures = [p for p, r in by_prop.items() if ".unwind." in p and r.get("status") != "SUCCESS"]
    if unwind_failures:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="unwind_incomplete",
            details={"failedUnwindProperties": unwind_failures, "unwind": unwind},
            result_artifacts=result_artifacts, reachability=None, toolchain=toolchain,
        )

    safety_failures = [p for p, r in by_prop.items() if p != assertion_id and r.get("status") == "FAILURE"]
    if safety_failures:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="safety_failure",
            details={"failedSafetyProperties": safety_failures},
            result_artifacts=result_artifacts, reachability=None, toolchain=toolchain,
        )

    non_success = [p for p, r in by_prop.items() if r.get("status") != "SUCCESS"]
    if non_success or cprover_status != "success":
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="tool_error",
            details={"nonSuccessProperties": non_success, "cProverStatus": cprover_status},
            result_artifacts=result_artifacts, reachability=None, toolchain=toolchain,
        )

    # Step C: Independent assertion reachability via CBMC --cover assertion
    rc_cov, out_cov, _, to_cov, ex_cov = run_bounded_subprocess(
        [
            str(config.cbmc_path),
            str(staged_harn),
            str(staged_cand),
            "--function", entry_fn,
            "--unwind", str(unwind),
            "--cover", "assertion",
            "--json-ui",
        ],
        timeout_s=_remaining(),
        cwd=workdir,
    )
    if to_cov or ex_cov:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="reachability_unknown",
            details={"phase": "reachability"}, result_artifacts=result_artifacts,
            reachability={"status": "unknown"}, toolchain=toolchain,
        )

    cov_art = bundle.write_artifact("native/reachability.json", out_cov, index=True)
    result_artifacts.append(cov_art)

    cov_items = _parse_cbmc_json(out_cov)
    if cov_items is None or rc_cov != 0:
        return _finish(
            status="unknown", method="cbmc_bounded", basis="none", reason="reachability_unknown",
            details={"message": "Malformed CBMC coverage output."}, result_artifacts=result_artifacts,
            reachability={"status": "unknown"}, toolchain=toolchain,
        )

    goals: list[dict[str, Any]] = []
    for item in cov_items:
        if isinstance(item.get("goals"), list):
            goals.extend(g for g in item["goals"] if isinstance(g, dict))

    matched_goal = next(
        (
            g for g in goals
            if (g.get("sourceLocation") or {}).get("function") == entry_fn
            and (not target_line or str((g.get("sourceLocation") or {}).get("line", "")) == target_line)
        ),
        None,
    )
    if matched_goal is None or matched_goal.get("status") != "satisfied":
        return _finish(
            status="unknown",
            method="cbmc_bounded",
            basis="none",
            reason="assertion_unreachable",
            details={"assertionId": assertion_id, "goalStatus": (matched_goal or {}).get("status", "missing")},
            result_artifacts=result_artifacts,
            reachability={"status": "unreachable", "artifact": cov_art["path"]},
            toolchain=toolchain,
        )

    return _finish(
        status="proven",
        method="cbmc_bounded",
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
            "goalId": matched_goal.get("goal") or (matched_goal.get("sourceLocation") or {}).get("propertyId"),
            "artifact": cov_art["path"],
        },
        toolchain=toolchain,
    )
