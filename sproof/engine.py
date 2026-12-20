"""Core verification orchestration: feasibility, method selection, budgets, and normalized results."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from sproof import ENGINE_NAME, ENGINE_VERSION, MODEL_SEMANTICS_VERSION, WIRE_VERSION
from sproof.evidence import (
    EvidenceBundle,
    InternalIntegrityError,
    format_witness,
    format_witness_value,
)
from sproof.exact import (
    ExactBudget,
    ExactOutcome,
    check_exact_fragment,
    plan_exact_query,
    run_exact_query,
)
from sproof.model import (
    Expr,
    ModelRequest,
    Obligation,
    eval_expr,
)
from sproof.smt import (
    SmtBudget,
    SmtConfig,
    SmtOutcome,
    get_smt_toolchain_entries,
    run_smt_query,
)


@dataclass(frozen=True)
class EngineConfig:
    smt: SmtConfig = field(default_factory=SmtConfig)
    exact_max_cells_per_query: int | None = None
    exact_max_work_per_query: int | None = None
    exact_max_aggregate_work: int | None = None


def _can_run_exact_in_auto(
    req: ModelRequest,
    condition: Expr | None,
    budget: ExactBudget,
) -> bool:
    if not check_exact_fragment(req.variables, req.assumptions, condition):
        return False
    plan = plan_exact_query(req.variables, req.assumptions, condition)
    if plan.planned_cells > budget.max_cells_per_query:
        return False
    if plan.estimated_work > budget.max_work_per_query:
        return False
    if plan.estimated_work > budget.remaining_work:
        return False
    return True


def _run_query(
    *,
    query_name: str,
    req: ModelRequest,
    condition: Expr | None,
    exact_budget: ExactBudget,
    smt_budget: SmtBudget,
    smt_config: SmtConfig,
    bundle: EvidenceBundle,
) -> tuple[str | None, ExactOutcome | SmtOutcome]:
    """Select and execute the appropriate backend for a single satisfiability query."""
    mode = req.mode
    if mode == "exact":
        outcome = run_exact_query(req.variables, req.assumptions, condition, exact_budget)
        method = None if outcome.reason in ("exact_fragment", "not_run_budget") else "exact_partition"
        return method, outcome

    if mode == "smt":
        smt_out = run_smt_query(
            query_name=query_name,
            variables=req.variables,
            assumptions=req.assumptions,
            condition=condition,
            certified=False,
            config=smt_config,
            budget=smt_budget,
            bundle=bundle,
        )
        method = None if smt_out.reason in ("missing_tool", "not_run_budget") else "smt_cvc5"
        return method, smt_out

    if mode == "certified-smt":
        smt_out = run_smt_query(
            query_name=query_name,
            variables=req.variables,
            assumptions=req.assumptions,
            condition=condition,
            certified=True,
            config=smt_config,
            budget=smt_budget,
            bundle=bundle,
        )
        method = None if smt_out.reason in ("missing_tool", "not_run_budget") else "certified_smt_cvc5_carcara"
        return method, smt_out

    # mode == "auto"
    if _can_run_exact_in_auto(req, condition, exact_budget):
        outcome = run_exact_query(req.variables, req.assumptions, condition, exact_budget)
        return "exact_partition", outcome

    smt_out = run_smt_query(
        query_name=query_name,
        variables=req.variables,
        assumptions=req.assumptions,
        condition=condition,
        certified=False,
        config=smt_config,
        budget=smt_budget,
        bundle=bundle,
    )
    method = None if smt_out.reason in ("missing_tool", "not_run_budget") else "smt_cvc5"
    return method, smt_out


def _basis_for_outcome(outcome: ExactOutcome | SmtOutcome) -> str:
    if isinstance(outcome, ExactOutcome):
        if outcome.status == "sat":
            return "validated_witness"
        if outcome.status == "unsat":
            return "exact_decision"
        return "none"
    return outcome.basis


def _artifacts_for_outcome(outcome: ExactOutcome | SmtOutcome) -> list[dict[str, str]]:
    if isinstance(outcome, SmtOutcome):
        return list(outcome.artifacts)
    return []


def _build_feasibility_entry(
    method: str | None,
    outcome: ExactOutcome | SmtOutcome,
) -> dict[str, Any]:
    entry: dict[str, Any] = {
        "status": outcome.status,
        "method": method,
        "basis": _basis_for_outcome(outcome),
        "details": outcome.details,
    }
    if outcome.status == "sat":
        if outcome.witness is None:
            raise InternalIntegrityError("SAT feasibility outcome missing witness.")
        entry["witness"] = format_witness(outcome.witness)
    if outcome.reason is not None:
        entry["reason"] = outcome.reason
    arts = _artifacts_for_outcome(outcome)
    if arts:
        entry["artifacts"] = arts
    return entry


def _build_skipped_result(
    ob: Obligation,
    status: str,
    reason: str,
) -> dict[str, Any]:
    return {
        "id": ob.id,
        "claim": ob.claim,
        "claimSha256": ob.claim_sha256,
        "status": status,
        "method": None,
        "basis": "none",
        "reason": reason,
        "scope": {"semantics": MODEL_SEMANTICS_VERSION},
        "details": {},
        "artifacts": [],
    }


def _build_obligation_result(
    ob: Obligation,
    method: str | None,
    outcome: ExactOutcome | SmtOutcome,
) -> dict[str, Any]:
    scope = {"semantics": MODEL_SEMANTICS_VERSION}
    arts = _artifacts_for_outcome(outcome)
    details = dict(outcome.details)

    if outcome.status in ("unknown", "unsupported"):
        if not outcome.reason:
            raise InternalIntegrityError(f"Outcome {outcome.status} missing stable reason.")
        return {
            "id": ob.id,
            "claim": ob.claim,
            "claimSha256": ob.claim_sha256,
            "status": outcome.status,
            "method": method,
            "basis": "none",
            "reason": outcome.reason,
            "scope": scope,
            "details": details,
            "artifacts": arts,
        }

    # Conclusive SAT / UNSAT mapped to claim semantics (§5.3)
    basis = _basis_for_outcome(outcome)
    if ob.claim == "always":
        if outcome.status == "sat":
            if outcome.witness is None:
                raise InternalIntegrityError("Disproven always claim missing witness.")
            return {
                "id": ob.id,
                "claim": ob.claim,
                "claimSha256": ob.claim_sha256,
                "status": "disproven",
                "method": method,
                "basis": "validated_witness",
                "scope": scope,
                "witness": format_witness(outcome.witness),
                "details": details,
                "artifacts": arts,
            }
        return {
            "id": ob.id,
            "claim": ob.claim,
            "claimSha256": ob.claim_sha256,
            "status": "proven",
            "method": method,
            "basis": basis,
            "scope": scope,
            "details": details,
            "artifacts": arts,
        }

    if ob.claim == "possible":
        if outcome.status == "sat":
            if outcome.witness is None:
                raise InternalIntegrityError("Proven possible claim missing witness.")
            return {
                "id": ob.id,
                "claim": ob.claim,
                "claimSha256": ob.claim_sha256,
                "status": "proven",
                "method": method,
                "basis": "validated_witness",
                "scope": scope,
                "witness": format_witness(outcome.witness),
                "details": details,
                "artifacts": arts,
            }
        return {
            "id": ob.id,
            "claim": ob.claim,
            "claimSha256": ob.claim_sha256,
            "status": "disproven",
            "method": method,
            "basis": basis,
            "scope": scope,
            "details": details,
            "artifacts": arts,
        }

    # ob.claim == "equivalent"
    assert ob.left is not None and ob.right is not None
    if outcome.status == "sat":
        if outcome.witness is None:
            raise InternalIntegrityError("Disproven equivalent claim missing witness.")
        lv = eval_expr(ob.left, outcome.witness)
        rv = eval_expr(ob.right, outcome.witness)
        if lv == rv and type(lv) is type(rv):
            raise InternalIntegrityError("Equivalence counterexample does not exhibit disagreement.")
        details["leftValue"] = format_witness_value(lv)
        details["rightValue"] = format_witness_value(rv)
        return {
            "id": ob.id,
            "claim": ob.claim,
            "claimSha256": ob.claim_sha256,
            "status": "disproven",
            "method": method,
            "basis": "validated_witness",
            "scope": scope,
            "witness": format_witness(outcome.witness),
            "details": details,
            "artifacts": arts,
        }
    return {
        "id": ob.id,
        "claim": ob.claim,
        "claimSha256": ob.claim_sha256,
        "status": "proven",
        "method": method,
        "basis": basis,
        "scope": scope,
        "details": details,
        "artifacts": arts,
    }


def run_model_request(
    req: ModelRequest,
    request_sha256: str,
    bundle: EvidenceBundle,
    config: EngineConfig | None = None,
) -> dict[str, Any]:
    """Execute a validated model request and return the normalized response object."""
    cfg = config or EngineConfig()
    exact_budget = ExactBudget()
    if cfg.exact_max_cells_per_query is not None:
        exact_budget.max_cells_per_query = cfg.exact_max_cells_per_query
    if cfg.exact_max_work_per_query is not None:
        exact_budget.max_work_per_query = cfg.exact_max_work_per_query
    if cfg.exact_max_aggregate_work is not None:
        exact_budget.max_aggregate_work = cfg.exact_max_aggregate_work

    smt_budget = SmtBudget(max_aggregate_s=cfg.smt.timeout_aggregate_s)
    used_cvc5 = False
    used_carcara = False

    # 1. Shared assumptions check (§5.3)
    if req.assumptions_has_nonlinear:
        feasibility = {
            "status": "unsupported",
            "method": None,
            "basis": "none",
            "reason": "nonlinear",
            "details": {},
        }
        results = [_build_skipped_result(ob, "unsupported", "nonlinear") for ob in req.obligations]
    else:
        f_method, f_outcome = _run_query(
            query_name="feasibility",
            req=req,
            condition=None,
            exact_budget=exact_budget,
            smt_budget=smt_budget,
            smt_config=cfg.smt,
            bundle=bundle,
        )
        if f_method in ("smt_cvc5", "certified_smt_cvc5_carcara"):
            used_cvc5 = True
        if f_method == "certified_smt_cvc5_carcara" and f_outcome.status == "unsat":
            used_carcara = True

        feasibility = _build_feasibility_entry(f_method, f_outcome)

        if f_outcome.status == "unsat":
            results = [_build_skipped_result(ob, "unknown", "empty_domain") for ob in req.obligations]
        elif f_outcome.status == "unknown":
            results = [_build_skipped_result(ob, "unknown", "assumptions_unknown") for ob in req.obligations]
        elif f_outcome.status == "unsupported":
            reason = f_outcome.reason or "exact_fragment"
            results = [_build_skipped_result(ob, "unsupported", reason) for ob in req.obligations]
        else:
            # Feasible: check each obligation in order
            results = []
            for idx, ob in enumerate(req.obligations):
                cond = ob.search_condition()
                if cond.has_nonlinear:
                    results.append(_build_skipped_result(ob, "unsupported", "nonlinear"))
                    continue
                ob_method, ob_outcome = _run_query(
                    query_name=f"obligation-{idx:03d}-{ob.id}",
                    req=req,
                    condition=cond,
                    exact_budget=exact_budget,
                    smt_budget=smt_budget,
                    smt_config=cfg.smt,
                    bundle=bundle,
                )
                if ob_method in ("smt_cvc5", "certified_smt_cvc5_carcara"):
                    used_cvc5 = True
                if ob_method == "certified_smt_cvc5_carcara" and ob_outcome.status == "unsat":
                    used_carcara = True
                results.append(_build_obligation_result(ob, ob_method, ob_outcome))

    toolchain = get_smt_toolchain_entries(cfg.smt, used_cvc5=used_cvc5, used_carcara=used_carcara)
    artifacts = bundle.verify_all()

    return {
        "version": WIRE_VERSION,
        "engine": ENGINE_NAME,
        "engineVersion": ENGINE_VERSION,
        "requestSha256": request_sha256,
        "subject": {
            "kind": "model",
            "sha256": request_sha256,
        },
        "toolchain": toolchain,
        "feasibility": feasibility,
        "results": results,
        "artifacts": artifacts,
    }


def compute_exit_code(results: list[dict[str, Any]]) -> int:
    """Compute batch summary exit code (§4)."""
    statuses = [r["status"] for r in results]
    if any(s == "disproven" for s in statuses):
        return 1
    if all(s == "proven" for s in statuses):
        return 0
    return 2
