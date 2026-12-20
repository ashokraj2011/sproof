"""SMT-LIB generation, cvc5 adapter, and Carcara Alethe certificate checking (§6.2, §6.3)."""

from __future__ import annotations

import os
import signal
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from sproof.evidence import (
    MAX_ARTIFACT_BYTES,
    SMT_TIMEOUT_AGGREGATE_S,
    SMT_TIMEOUT_PER_INVOCATION_S,
    EvidenceBundle,
    InternalIntegrityError,
    sha256_file,
)
from sproof.model import (
    BoolDomain,
    BoolLit,
    BoundedIntDomain,
    Domain,
    Expr,
    IntLit,
    OpExpr,
    UnboundedIntDomain,
    VarExpr,
    validate_assignment,
)


@dataclass(frozen=True)
class SmtConfig:
    """Trusted local configuration for cvc5 and Carcara executables."""

    cvc5_path: Path | None = None
    carcara_path: Path | None = None
    timeout_per_invocation_s: float = SMT_TIMEOUT_PER_INVOCATION_S
    timeout_aggregate_s: float = SMT_TIMEOUT_AGGREGATE_S


@dataclass
class SmtBudget:
    """Tracks cumulative monotonic external solver/checker time across a model request."""

    max_aggregate_s: float = SMT_TIMEOUT_AGGREGATE_S
    elapsed_s: float = 0.0

    @property
    def remaining_s(self) -> float:
        return max(0.0, self.max_aggregate_s - self.elapsed_s)


@dataclass(frozen=True)
class SmtOutcome:
    status: str  # "sat", "unsat", "unknown", "unsupported"
    basis: str  # "validated_witness", "trusted_solver", "checked_certificate", "none"
    reason: str | None
    witness: dict[str, bool | int] | None
    details: dict[str, Any]
    artifacts: list[dict[str, str]] = field(default_factory=list)


def _probe_tool_version(binary: Path) -> str:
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


def get_smt_toolchain_entries(
    config: SmtConfig,
    *,
    used_cvc5: bool,
    used_carcara: bool,
) -> list[dict[str, Any]]:
    """Return toolchain manifest entries (no absolute paths) for external SMT tools used."""
    entries: list[dict[str, Any]] = []
    if used_cvc5 and config.cvc5_path is not None and config.cvc5_path.is_file():
        entries.append({
            "name": "cvc5",
            "version": _probe_tool_version(config.cvc5_path),
            "sha256": sha256_file(config.cvc5_path),
        })
    if used_carcara and config.carcara_path is not None and config.carcara_path.is_file():
        entry: dict[str, Any] = {
            "name": "carcara",
            "version": _probe_tool_version(config.carcara_path),
            "sha256": sha256_file(config.carcara_path),
        }
        rare_file = Path(__file__).resolve().parent / "qf_lia.rare"
        if rare_file.is_file():
            entry["rareRulesSha256"] = sha256_file(rare_file)
        entries.append(entry)
    return entries


def _smt_int_literal(val: int) -> str:
    if val < 0:
        return f"(- {-val})"
    return str(val)


def _encode_expr(expr: Expr, var_map: dict[str, str]) -> str:
    if isinstance(expr, BoolLit):
        return "true" if expr.value else "false"
    if isinstance(expr, IntLit):
        return _smt_int_literal(expr.value)
    if isinstance(expr, VarExpr):
        return var_map[expr.name]
    if isinstance(expr, OpExpr):
        op = expr.op
        encoded_args = [_encode_expr(a, var_map) for a in expr.args]
        op_map = {
            "not": "not",
            "and": "and",
            "or": "or",
            "eq": "=",
            "lt": "<",
            "le": "<=",
            "gt": ">",
            "ge": ">=",
            "add": "+",
            "sub": "-",
            "mul": "*",
            "ite": "ite",
        }
        smt_op = op_map.get(op)
        if smt_op is None:
            raise InternalIntegrityError(f"Non-allowlisted operator {op!r} reached SMT encoder.")
        return f"({smt_op} {' '.join(encoded_args)})"
    raise InternalIntegrityError(f"Unexpected AST node {expr!r} in SMT encoder.")


def build_smtlib_query(
    variables: dict[str, Domain],
    assumptions: tuple[Expr, ...],
    condition: Expr | None,
) -> tuple[bytes, dict[str, str]]:
    """Generate a deterministic standalone QF_LIA SMT-LIB2 query (§6.2)."""
    sorted_names = sorted(variables.keys())
    var_map: dict[str, str] = {name: f"v{idx}" for idx, name in enumerate(sorted_names)}

    lines: list[str] = ["(set-logic QF_LIA)"]
    for name in sorted_names:
        dom = variables[name]
        sym = var_map[name]
        smt_sort = "Bool" if isinstance(dom, BoolDomain) else "Int"
        lines.append(f"(declare-const {sym} {smt_sort})")

    for name in sorted_names:
        dom = variables[name]
        if isinstance(dom, BoundedIntDomain):
            sym = var_map[name]
            lines.append(f"(assert (>= {sym} {_smt_int_literal(dom.lo)}))")
            lines.append(f"(assert (<= {sym} {_smt_int_literal(dom.hi)}))")

    for assumption in assumptions:
        lines.append(f"(assert {_encode_expr(assumption, var_map)})")

    if condition is not None:
        lines.append(f"(assert {_encode_expr(condition, var_map)})")

    lines.append("(check-sat)")
    return ("\n".join(lines) + "\n").encode("utf-8"), var_map


def _run_bounded_subprocess(
    argv: list[str],
    *,
    timeout_s: float,
    cwd: Path,
) -> tuple[int | None, bytes, bytes, bool, bool]:
    """Run subprocess in its own process group with monotonic timeout and bounded capture.

    Returns (returncode, stdout_bytes, stderr_bytes, timed_out, output_exceeded).
    """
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


def _tokenize_sexp(text: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in " \t\r\n":
            i += 1
        elif ch == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif ch in "()":
            tokens.append(ch)
            i += 1
        else:
            start = i
            while i < n and text[i] not in " \t\r\n()":
                i += 1
            tokens.append(text[start:i])
    return tokens


def _parse_sexp_tokens(tokens: list[str]) -> list[Any]:
    stack: list[list[Any]] = [[]]
    for tok in tokens:
        if tok == "(":
            new_list: list[Any] = []
            stack[-1].append(new_list)
            stack.append(new_list)
        elif tok == ")":
            if len(stack) == 1:
                raise ValueError("Unmatched ')' in S-expression.")
            stack.pop()
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise ValueError("Unterminated '(' in S-expression.")
    return stack[0]


def _decode_smt_value(val_sexp: Any, expected_sort: str) -> bool | int:
    if expected_sort == "bool":
        if val_sexp == "true":
            return True
        if val_sexp == "false":
            return False
        raise ValueError(f"Invalid Bool model value: {val_sexp!r}")
    if expected_sort == "int":
        if isinstance(val_sexp, str):
            if val_sexp.isdigit():
                return int(val_sexp)
            if val_sexp.startswith("-") and val_sexp[1:].isdigit():
                return int(val_sexp)
            raise ValueError(f"Invalid Int model value: {val_sexp!r}")
        if isinstance(val_sexp, list) and len(val_sexp) == 2 and val_sexp[0] == "-":
            inner = val_sexp[1]
            if isinstance(inner, str) and inner.isdigit():
                return -int(inner)
        raise ValueError(f"Invalid Int model expression: {val_sexp!r}")
    raise ValueError(f"Unknown sort {expected_sort!r}")


def parse_cvc5_model(
    model_text: str,
    variables: dict[str, Domain],
    var_map: dict[str, str],
) -> dict[str, bool | int]:
    """Parse cvc5's dumped model S-expression into a full typed assignment."""
    tokens = _tokenize_sexp(model_text)
    sexps = _parse_sexp_tokens(tokens)
    if not sexps:
        raise ValueError("Empty model S-expression.")

    # cvc5 prints either `((define-fun ...) ...)` or `(model (define-fun ...) ...)`
    root = sexps[0]
    if not isinstance(root, list):
        raise ValueError("Model root is not a list.")
    entries = root[1:] if (root and root[0] == "model") else root

    inv_map = {sym: name for name, sym in var_map.items()}
    parsed: dict[str, bool | int] = {}

    for item in entries:
        if not isinstance(item, list) or len(item) != 5 or item[0] != "define-fun":
            continue
        sym, params, smt_sort, val_expr = item[1], item[2], item[3], item[4]
        if not isinstance(sym, str) or params != []:
            continue
        var_name = inv_map.get(sym)
        if var_name is None:
            continue
        dom = variables[var_name]
        if dom.sort == "bool" and smt_sort != "Bool":
            raise ValueError(f"Sort mismatch for {sym}: expected Bool, got {smt_sort!r}")
        if dom.sort == "int" and smt_sort != "Int":
            raise ValueError(f"Sort mismatch for {sym}: expected Int, got {smt_sort!r}")
        parsed[var_name] = _decode_smt_value(val_expr, dom.sort)

    # Fill any declared variable omitted by solver (e.g. unconstrained) with canonical default
    # before strict replay validation
    for name, dom in variables.items():
        if name not in parsed:
            if isinstance(dom, BoolDomain):
                parsed[name] = False
            elif isinstance(dom, BoundedIntDomain):
                parsed[name] = dom.lo
            elif isinstance(dom, UnboundedIntDomain):
                parsed[name] = 0
    return parsed


def _extract_alethe_proof(rest_text: str) -> bytes | None:
    """Extract the Alethe proof body from cvc5's `--dump-proofs` output after `unsat`."""
    stripped = rest_text.strip()
    if not stripped:
        return None
    if stripped.startswith("(") and stripped.endswith(")"):
        inner = stripped[1:-1].strip()
        if not inner:
            return None
        return (inner + "\n").encode("utf-8")
    return None


def verify_alethe_certificate(
    *,
    carcara_path: Path,
    proof_path: Path,
    query_path: Path,
    expected_proof_sha256: str,
    expected_query_sha256: str,
    timeout_s: float,
    cwd: Path,
) -> tuple[bool, str, bytes]:
    """Invoke Carcara on the retained proof & query and validate strict hole-free acceptance (§6.3)."""
    if sha256_file(query_path) != expected_query_sha256:
        raise InternalIntegrityError("SMT query artifact digest mismatch before certificate check.")
    if sha256_file(proof_path) != expected_proof_sha256:
        raise InternalIntegrityError("Alethe proof artifact digest mismatch before certificate check.")

    rare_file = Path(__file__).resolve().parent / "qf_lia.rare"
    argv = [
        str(carcara_path),
        "check",
        "--allow-int-real-subtyping",
    ]
    if rare_file.is_file():
        argv.extend(["--rare-file", str(rare_file)])
    argv.extend([str(proof_path), str(query_path)])
    rc, stdout_b, stderr_b, timed_out, exceeded = _run_bounded_subprocess(
        argv,
        timeout_s=timeout_s,
        cwd=cwd,
    )
    combined = stdout_b + (b"\n--- stderr ---\n" + stderr_b if stderr_b else b"")
    if timed_out:
        return False, "timeout", combined
    if exceeded:
        return False, "resource_limit", combined

    # Re-verify digests after checker completes
    if sha256_file(query_path) != expected_query_sha256:
        raise InternalIntegrityError("SMT query artifact digest changed during certificate check.")
    if sha256_file(proof_path) != expected_proof_sha256:
        raise InternalIntegrityError("Alethe proof artifact digest changed during certificate check.")

    out_text = stdout_b.decode("utf-8", errors="replace").strip()
    if rc == 0 and out_text == "valid":
        return True, "valid", combined
    if out_text == "holey":
        return False, "holey", combined
    return False, f"checker_rejected:{out_text or f'rc={rc}'}", combined


def _sanitize_name(name: str) -> str:
    return "".join(ch if (ch.isalnum() or ch in "._-") else "_" for ch in name)


def run_smt_query(
    *,
    query_name: str,
    variables: dict[str, Domain],
    assumptions: tuple[Expr, ...],
    condition: Expr | None,
    certified: bool,
    config: SmtConfig,
    budget: SmtBudget,
    bundle: EvidenceBundle,
) -> SmtOutcome:
    """Run cvc5 (and Carcara when certified=True) on one QF_LIA satisfiability query."""
    if config.cvc5_path is None or not config.cvc5_path.is_file():
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="missing_tool",
            witness=None,
            details={"tool": "cvc5", "certified": certified},
            artifacts=[],
        )

    if budget.remaining_s <= 0.0:
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="not_run_budget",
            witness=None,
            details={"certified": certified},
            artifacts=[],
        )

    safe_name = _sanitize_name(query_name)
    query_bytes, var_map = build_smtlib_query(variables, assumptions, condition)
    query_rel = f"smt/{safe_name}.smt2"
    query_art = bundle.write_artifact(query_rel, query_bytes, index=True)
    query_disk_path = bundle.root / query_rel
    artifacts: list[dict[str, str]] = [query_art]

    argv = [
        str(config.cvc5_path),
        "--lang=smt2",
        "--produce-models",
        "--dump-models",
    ]
    if certified:
        argv.extend([
            "--produce-proofs",
            "--dump-proofs",
            "--proof-format-mode=alethe",
            "--proof-granularity=dsl-rewrite",
            "--proof-alethe-res-pivots",
        ])
    argv.append(str(query_disk_path))

    inv_timeout = min(config.timeout_per_invocation_s, budget.remaining_s)
    t0 = time.monotonic()
    rc, stdout_b, stderr_b, timed_out, exceeded = _run_bounded_subprocess(
        argv,
        timeout_s=inv_timeout,
        cwd=bundle.root,
    )
    elapsed = time.monotonic() - t0
    budget.elapsed_s += elapsed

    if timed_out:
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="timeout",
            witness=None,
            details={"solver": "cvc5", "certified": certified},
            artifacts=artifacts,
        )
    if exceeded:
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="resource_limit",
            witness=None,
            details={"solver": "cvc5", "certified": certified},
            artifacts=artifacts,
        )

    resp_art = bundle.write_artifact(f"smt/{safe_name}.cvc5.out", stdout_b, index=True)
    artifacts.append(resp_art)

    if rc != 0:
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="tool_error",
            witness=None,
            details={
                "solver": "cvc5",
                "exitCode": rc,
                "stderr": stderr_b.decode("utf-8", errors="replace").strip()[:500],
            },
            artifacts=artifacts,
        )

    stdout_text = stdout_b.decode("utf-8", errors="replace")
    lines = stdout_text.splitlines()
    first_idx = next((i for i, ln in enumerate(lines) if ln.strip()), None)
    if first_idx is None:
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="malformed_output",
            witness=None,
            details={"solver": "cvc5", "message": "Empty solver output."},
            artifacts=artifacts,
        )

    verdict = lines[first_idx].strip()
    rest_text = "\n".join(lines[first_idx + 1 :])

    if verdict == "sat":
        try:
            assignment = parse_cvc5_model(rest_text, variables, var_map)
        except ValueError as exc:
            return SmtOutcome(
                status="unknown",
                basis="none",
                reason="malformed_output",
                witness=None,
                details={"solver": "cvc5", "message": str(exc)},
                artifacts=artifacts,
            )
        # Replay through original typed evaluator; failure is an internal integrity error (exit 4)
        validate_assignment(variables, assumptions, condition, assignment)
        return SmtOutcome(
            status="sat",
            basis="validated_witness",
            reason=None,
            witness=assignment,
            details={"solver": "cvc5", "certified": certified},
            artifacts=artifacts,
        )

    if verdict == "unsat":
        if not certified:
            return SmtOutcome(
                status="unsat",
                basis="trusted_solver",
                reason=None,
                witness=None,
                details={"solver": "cvc5", "certified": False},
                artifacts=artifacts,
            )

        # Certified SMT: require hole-free Carcara verification (§6.3)
        proof_bytes = _extract_alethe_proof(rest_text)
        if proof_bytes is None:
            return SmtOutcome(
                status="unknown",
                basis="none",
                reason="certificate_unverified",
                witness=None,
                details={"solver": "cvc5", "checker": "carcara", "checkStatus": "missing_proof"},
                artifacts=artifacts,
            )

        proof_rel = f"smt/{safe_name}.alethe"
        proof_art = bundle.write_artifact(proof_rel, proof_bytes, index=True)
        artifacts.append(proof_art)
        proof_disk_path = bundle.root / proof_rel

        if config.carcara_path is None or not config.carcara_path.is_file():
            return SmtOutcome(
                status="unknown",
                basis="none",
                reason="certificate_unverified",
                witness=None,
                details={"solver": "cvc5", "checker": "carcara", "checkStatus": "missing_checker"},
                artifacts=artifacts,
            )

        if budget.remaining_s <= 0.0:
            return SmtOutcome(
                status="unknown",
                basis="none",
                reason="certificate_unverified",
                witness=None,
                details={"solver": "cvc5", "checker": "carcara", "checkStatus": "budget_exhausted"},
                artifacts=artifacts,
            )

        chk_timeout = min(config.timeout_per_invocation_s, budget.remaining_s)
        t1 = time.monotonic()
        ok, check_status, checker_out = verify_alethe_certificate(
            carcara_path=config.carcara_path,
            proof_path=proof_disk_path,
            query_path=query_disk_path,
            expected_proof_sha256=proof_art["sha256"],
            expected_query_sha256=query_art["sha256"],
            timeout_s=chk_timeout,
            cwd=bundle.root,
        )
        budget.elapsed_s += time.monotonic() - t1

        chk_art = bundle.write_artifact(f"smt/{safe_name}.carcara.out", checker_out, index=True)
        artifacts.append(chk_art)

        if ok:
            return SmtOutcome(
                status="unsat",
                basis="checked_certificate",
                reason=None,
                witness=None,
                details={"solver": "cvc5", "checker": "carcara", "checkStatus": "valid"},
                artifacts=artifacts,
            )
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="certificate_unverified",
            witness=None,
            details={"solver": "cvc5", "checker": "carcara", "checkStatus": check_status},
            artifacts=artifacts,
        )

    if verdict == "unknown":
        return SmtOutcome(
            status="unknown",
            basis="none",
            reason="solver_unknown",
            witness=None,
            details={"solver": "cvc5", "certified": certified},
            artifacts=artifacts,
        )

    return SmtOutcome(
        status="unknown",
        basis="none",
        reason="malformed_output",
        witness=None,
        details={"solver": "cvc5", "message": f"Unexpected verdict {verdict!r}"},
        artifacts=artifacts,
    )
