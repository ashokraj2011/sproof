"""Exact finite partition planner, deterministic scan, and witness completion (§6.1)."""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Any

from sproof.evidence import (
    EXACT_MAX_AGGREGATE_WORK,
    EXACT_MAX_CELLS_PER_QUERY,
    EXACT_MAX_WORK_PER_QUERY,
    SAFE_INT_MAX,
    InternalIntegrityError,
)
from sproof.model import (
    COMPARISON_OPS,
    BoolDomain,
    BoundedIntDomain,
    Domain,
    Expr,
    IntLit,
    OpExpr,
    UnboundedIntDomain,
    VarExpr,
    conjoin_exprs,
    eval_expr,
    is_exact_fragment,
    referenced_variables,
    validate_assignment,
)


@dataclass
class ExactBudget:
    """Tracks aggregate exact cell-node work across a model request (§9)."""

    max_cells_per_query: int = EXACT_MAX_CELLS_PER_QUERY
    max_work_per_query: int = EXACT_MAX_WORK_PER_QUERY
    max_aggregate_work: int = EXACT_MAX_AGGREGATE_WORK
    reserved_work: int = 0

    @property
    def remaining_work(self) -> int:
        return max(0, self.max_aggregate_work - self.reserved_work)


@dataclass(frozen=True)
class ExactPlan:
    ref_vars: tuple[str, ...]
    representatives: tuple[tuple[bool | int, ...], ...]
    planned_cells: int
    estimated_work: int


@dataclass(frozen=True)
class ExactOutcome:
    status: str  # "sat", "unsat", "unknown", "unsupported"
    reason: str | None
    witness: dict[str, bool | int] | None
    details: dict[str, Any]


def _collect_comparison_constants(expr: Expr, out: dict[str, set[int]]) -> None:
    stack: list[Expr] = [expr]
    while stack:
        node = stack.pop()
        if isinstance(node, OpExpr):
            if node.op in COMPARISON_OPS and node.args[0].sort == "int":
                left, right = node.args
                if isinstance(left, VarExpr) and isinstance(right, IntLit):
                    out.setdefault(left.name, set()).add(right.value)
                elif isinstance(left, IntLit) and isinstance(right, VarExpr):
                    out.setdefault(right.name, set()).add(left.value)
            else:
                stack.extend(node.args)


def _complete_witness(
    variables: dict[str, Domain],
    partial: dict[str, bool | int],
) -> dict[str, bool | int]:
    """Fill in unused variables deterministically (§6.1)."""
    full = dict(partial)
    for name, dom in variables.items():
        if name not in full:
            if isinstance(dom, BoolDomain):
                full[name] = False
            elif isinstance(dom, BoundedIntDomain):
                full[name] = dom.lo
            elif isinstance(dom, UnboundedIntDomain):
                full[name] = 0
            else:
                raise InternalIntegrityError(f"Unsupported domain type for {name!r}.")
    return full


def check_exact_fragment(
    variables: dict[str, Domain],
    assumptions: tuple[Expr, ...],
    condition: Expr | None,
) -> bool:
    """Return True if all assumptions and optional condition are in the exact fragment."""
    for a in assumptions:
        if not is_exact_fragment(a, variables):
            return False
    if condition is not None and not is_exact_fragment(condition, variables):
        return False
    return True


def plan_exact_query(
    variables: dict[str, Domain],
    assumptions: tuple[Expr, ...],
    condition: Expr | None,
) -> ExactPlan:
    """Build exact partition representatives and compute planned cells & work estimate."""
    exprs = list(assumptions)
    if condition is not None:
        exprs.append(condition)

    ref_set: set[str] = set()
    constants: dict[str, set[int]] = {}
    total_nodes = 0
    for e in exprs:
        ref_set.update(referenced_variables(e))
        _collect_comparison_constants(e, constants)
        total_nodes += e.node_count

    sorted_vars = tuple(sorted(ref_set))
    reps_list: list[tuple[bool | int, ...]] = []
    planned_cells = 1

    for name in sorted_vars:
        dom = variables[name]
        if isinstance(dom, BoolDomain):
            reps: tuple[bool | int, ...] = (False, True)
        elif isinstance(dom, BoundedIntDomain):
            lo = dom.lo
            hi_plus_1 = dom.hi + 1
            cuts: set[int] = {lo, hi_plus_1}
            for k in constants.get(name, ()):
                if lo < k < hi_plus_1:
                    cuts.add(k)
                if lo < k + 1 < hi_plus_1:
                    cuts.add(k + 1)
            sorted_cuts = sorted(cuts)
            # Lower endpoints of each interval [c_i, c_{i+1} - 1]
            reps = tuple(sorted_cuts[:-1])
        else:
            raise InternalIntegrityError(
                f"Unbounded variable {name!r} reached exact partition planner."
            )
        reps_list.append(reps)
        planned_cells *= len(reps)

    # Conservative node-count estimate including domains and witness completion
    nodes_per_cell = max(1, total_nodes + len(variables) * 2)
    estimated_work = planned_cells * nodes_per_cell

    return ExactPlan(
        ref_vars=sorted_vars,
        representatives=tuple(reps_list),
        planned_cells=planned_cells,
        estimated_work=estimated_work,
    )


def _format_planned_cells(planned_cells: int) -> int | None:
    return None if planned_cells > SAFE_INT_MAX else planned_cells


def run_exact_query(
    variables: dict[str, Domain],
    assumptions: tuple[Expr, ...],
    condition: Expr | None,
    budget: ExactBudget,
) -> ExactOutcome:
    """Execute an exact partition satisfiability check under the shared request budget."""
    if not check_exact_fragment(variables, assumptions, condition):
        return ExactOutcome(
            status="unsupported",
            reason="exact_fragment",
            witness=None,
            details={
                "plannedCells": 0,
                "visitedCells": 0,
                "satisfyingCells": 0,
                "completion": "skipped",
            },
        )

    plan = plan_exact_query(variables, assumptions, condition)

    if plan.planned_cells > budget.max_cells_per_query:
        return ExactOutcome(
            status="unknown",
            reason="cell_limit",
            witness=None,
            details={
                "plannedCells": _format_planned_cells(plan.planned_cells),
                "visitedCells": 0,
                "satisfyingCells": 0,
                "completion": "skipped",
            },
        )

    if plan.estimated_work > budget.max_work_per_query:
        return ExactOutcome(
            status="unknown",
            reason="work_limit",
            witness=None,
            details={
                "plannedCells": _format_planned_cells(plan.planned_cells),
                "visitedCells": 0,
                "satisfyingCells": 0,
                "completion": "skipped",
            },
        )

    if plan.estimated_work > budget.remaining_work:
        return ExactOutcome(
            status="unknown",
            reason="not_run_budget",
            witness=None,
            details={
                "plannedCells": _format_planned_cells(plan.planned_cells),
                "visitedCells": 0,
                "satisfyingCells": 0,
                "completion": "skipped",
            },
        )

    # Reserve planned cost once per query (§9)
    budget.reserved_work += plan.estimated_work

    exprs = list(assumptions)
    if condition is not None:
        exprs.append(condition)
    combined = conjoin_exprs(exprs)

    ref_vars = plan.ref_vars
    visited = 0

    for combo in itertools.product(*plan.representatives):
        visited += 1
        partial: dict[str, bool | int] = dict(zip(ref_vars, combo))
        if eval_expr(combined, partial) is True:
            full = _complete_witness(variables, partial)
            # Re-evaluate full query including domains (§6.1)
            validate_assignment(variables, assumptions, condition, full)
            return ExactOutcome(
                status="sat",
                reason=None,
                witness=full,
                details={
                    "plannedCells": plan.planned_cells,
                    "visitedCells": visited,
                    "satisfyingCells": 1,
                    "completion": "witness",
                },
            )

    return ExactOutcome(
        status="unsat",
        reason=None,
        witness=None,
        details={
            "plannedCells": plan.planned_cells,
            "visitedCells": visited,
            "satisfyingCells": 0,
            "completion": "exhausted",
        },
    )
