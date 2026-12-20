"""Model request validation, typed AST, direct evaluator, and query construction."""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any, Literal

from sproof.evidence import (
    MAX_ASSUMPTIONS,
    MAX_EXPR_DEPTH,
    MAX_EXPR_TOTAL_NODES,
    MAX_OBLIGATIONS,
    MAX_VARIABLES,
    SAFE_INT_MAX,
    SAFE_INT_MIN,
    InternalIntegrityError,
    JsonFloatToken,
    RequestError,
    join_pointer,
    model_claim_sha256,
)

Sort = Literal["bool", "int"]
Mode = Literal["auto", "exact", "smt", "certified-smt"]

_VAR_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}$", re.ASCII)
_OBLIGATION_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.:-]{0,127}$", re.ASCII)

VALID_MODES = frozenset({"auto", "exact", "smt", "certified-smt"})
VALID_CLAIMS = frozenset({"always", "possible", "equivalent"})
VALID_OPERATORS = frozenset({
    "not",
    "and",
    "or",
    "eq",
    "lt",
    "le",
    "gt",
    "ge",
    "add",
    "sub",
    "mul",
    "ite",
})
COMPARISON_OPS = frozenset({"eq", "lt", "le", "gt", "ge"})


@dataclass(frozen=True)
class BoolDomain:
    sort: Sort = "bool"


@dataclass(frozen=True)
class BoundedIntDomain:
    lo: int
    hi: int
    sort: Sort = "int"


@dataclass(frozen=True)
class UnboundedIntDomain:
    sort: Sort = "int"


Domain = BoolDomain | BoundedIntDomain | UnboundedIntDomain


@dataclass(frozen=True)
class VarExpr:
    name: str
    sort: Sort
    node_count: int = 1
    has_nonlinear: bool = False


@dataclass(frozen=True)
class BoolLit:
    value: bool
    sort: Sort = "bool"
    node_count: int = 1
    has_nonlinear: bool = False


@dataclass(frozen=True)
class IntLit:
    value: int
    sort: Sort = "int"
    node_count: int = 1
    has_nonlinear: bool = False


@dataclass(frozen=True)
class OpExpr:
    op: str
    args: tuple[Expr, ...]
    sort: Sort
    node_count: int
    has_nonlinear: bool


Expr = VarExpr | BoolLit | IntLit | OpExpr


@dataclass(frozen=True)
class Obligation:
    id: str
    claim: Literal["always", "possible", "equivalent"]
    claim_sha256: str
    expr: Expr | None = None
    left: Expr | None = None
    right: Expr | None = None

    def search_condition(self) -> Expr:
        """Build the satisfiability search condition for this claim (§5.3)."""
        if self.claim == "always":
            assert self.expr is not None
            return OpExpr(
                op="not",
                args=(self.expr,),
                sort="bool",
                node_count=self.expr.node_count + 1,
                has_nonlinear=self.expr.has_nonlinear,
            )
        if self.claim == "possible":
            assert self.expr is not None
            return self.expr
        assert self.left is not None and self.right is not None
        eq_expr = OpExpr(
            op="eq",
            args=(self.left, self.right),
            sort="bool",
            node_count=self.left.node_count + self.right.node_count + 1,
            has_nonlinear=self.left.has_nonlinear or self.right.has_nonlinear,
        )
        return OpExpr(
            op="not",
            args=(eq_expr,),
            sort="bool",
            node_count=eq_expr.node_count + 1,
            has_nonlinear=eq_expr.has_nonlinear,
        )


@dataclass(frozen=True)
class ModelRequest:
    mode: Mode
    variables: dict[str, Domain]
    assumptions: tuple[Expr, ...]
    obligations: tuple[Obligation, ...]
    raw_variables: dict[str, Any]
    raw_assumptions: list[Any]

    @property
    def assumptions_has_nonlinear(self) -> bool:
        return any(a.has_nonlinear for a in self.assumptions)


def _is_exact_int_token(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _check_safe_int(val: Any, pointer: str) -> int:
    if isinstance(val, JsonFloatToken):
        raise RequestError("domain", pointer, f"Integer token required, got non-integer number {val.raw!r}.")
    if not _is_exact_int_token(val):
        raise RequestError("type", pointer, "Expected decimal integer token.")
    if val < SAFE_INT_MIN or val > SAFE_INT_MAX:
        raise RequestError(
            "domain",
            pointer,
            f"Integer {val} is outside interoperable range [{SAFE_INT_MIN}, {SAFE_INT_MAX}].",
        )
    return val


def _parse_domain(raw: Any, pointer: str) -> Domain:
    if raw == "bool":
        return BoolDomain()
    if raw == "int":
        return UnboundedIntDomain()
    if isinstance(raw, dict):
        if set(raw.keys()) != {"int"}:
            raise RequestError("domain", pointer, 'Bounded domain object must contain only key "int".')
        bounds = raw["int"]
        bounds_ptr = join_pointer(pointer, "int")
        if not isinstance(bounds, list) or len(bounds) != 2:
            raise RequestError("domain", bounds_ptr, "Bounded integer domain must be a 2-element array [lo, hi].")
        lo = _check_safe_int(bounds[0], join_pointer(bounds_ptr, 0))
        hi = _check_safe_int(bounds[1], join_pointer(bounds_ptr, 1))
        if lo > hi:
            raise RequestError("domain", bounds_ptr, f"Bounded integer domain has lo ({lo}) > hi ({hi}).")
        return BoundedIntDomain(lo=lo, hi=hi)
    raise RequestError("domain", pointer, 'Domain must be "bool", "int", or {"int": [lo, hi]}.')


class _ExprParser:
    def __init__(self, variables: dict[str, Domain]) -> None:
        self.variables = variables
        self.total_nodes = 0

    def _bump_nodes(self, pointer: str) -> None:
        self.total_nodes += 1
        if self.total_nodes > MAX_EXPR_TOTAL_NODES:
            raise RequestError(
                "limit",
                pointer,
                f"Total expression nodes exceed limit of {MAX_EXPR_TOTAL_NODES}.",
            )

    def parse(self, raw: Any, pointer: str, depth: int = 1) -> Expr:
        if depth > MAX_EXPR_DEPTH:
            raise RequestError(
                "limit",
                pointer,
                f"Expression depth exceeds limit of {MAX_EXPR_DEPTH}.",
            )
        self._bump_nodes(pointer)

        if isinstance(raw, bool):
            return BoolLit(value=raw)
        if _is_exact_int_token(raw):
            val = _check_safe_int(raw, pointer)
            return IntLit(value=val)
        if isinstance(raw, JsonFloatToken):
            raise RequestError(
                "domain",
                pointer,
                f"Non-integer numeric literal {raw.raw!r} is not permitted.",
            )
        if isinstance(raw, str):
            dom = self.variables.get(raw)
            if dom is None:
                raise RequestError("unbound", pointer, f"Variable {raw} is not declared.")
            return VarExpr(name=raw, sort=dom.sort)
        if isinstance(raw, list):
            if not raw:
                raise RequestError("shape", pointer, "Expression array must not be empty.")
            op = raw[0]
            op_ptr = join_pointer(pointer, 0)
            if not isinstance(op, str):
                raise RequestError("operator", op_ptr, "Expression operator must be a string.")
            if op not in VALID_OPERATORS:
                raise RequestError("operator", op_ptr, f"Unknown operator {op!r}.")
            operands_raw = raw[1:]
            self._check_arity(op, len(operands_raw), pointer)
            args = tuple(
                self.parse(arg, join_pointer(pointer, idx + 1), depth + 1)
                for idx, arg in enumerate(operands_raw)
            )
            return self._build_op(op, args, pointer)
        raise RequestError("type", pointer, "Expression must be a variable name, Boolean, integer, or operator array.")

    @staticmethod
    def _check_arity(op: str, argc: int, pointer: str) -> None:
        if op == "not":
            if argc != 1:
                raise RequestError("arity", pointer, f"Operator 'not' expects 1 operand, got {argc}.")
        elif op in ("and", "or", "add"):
            if argc < 2:
                raise RequestError("arity", pointer, f"Operator {op!r} expects at least 2 operands, got {argc}.")
        elif op in ("eq", "lt", "le", "gt", "ge", "sub", "mul"):
            if argc != 2:
                raise RequestError("arity", pointer, f"Operator {op!r} expects 2 operands, got {argc}.")
        elif op == "ite":
            if argc != 3:
                raise RequestError("arity", pointer, f"Operator 'ite' expects 3 operands, got {argc}.")

    @staticmethod
    def _build_op(op: str, args: tuple[Expr, ...], pointer: str) -> OpExpr:
        node_count = 1 + sum(a.node_count for a in args)
        child_nonlinear = any(a.has_nonlinear for a in args)

        if op == "not":
            if args[0].sort != "bool":
                raise RequestError("type", join_pointer(pointer, 1), "Operator 'not' requires a Boolean operand.")
            return OpExpr(op=op, args=args, sort="bool", node_count=node_count, has_nonlinear=child_nonlinear)

        if op in ("and", "or"):
            for idx, a in enumerate(args):
                if a.sort != "bool":
                    raise RequestError("type", join_pointer(pointer, idx + 1), f"Operator {op!r} requires Boolean operands.")
            return OpExpr(op=op, args=args, sort="bool", node_count=node_count, has_nonlinear=child_nonlinear)

        if op == "eq":
            if args[0].sort != args[1].sort:
                raise RequestError(
                    "type",
                    pointer,
                    f"Operator 'eq' requires operands of the same sort, got {args[0].sort} and {args[1].sort}.",
                )
            return OpExpr(op=op, args=args, sort="bool", node_count=node_count, has_nonlinear=child_nonlinear)

        if op in ("lt", "le", "gt", "ge"):
            for idx, a in enumerate(args):
                if a.sort != "int":
                    raise RequestError("type", join_pointer(pointer, idx + 1), f"Operator {op!r} requires integer operands.")
            return OpExpr(op=op, args=args, sort="bool", node_count=node_count, has_nonlinear=child_nonlinear)

        if op in ("add", "sub", "mul"):
            for idx, a in enumerate(args):
                if a.sort != "int":
                    raise RequestError("type", join_pointer(pointer, idx + 1), f"Operator {op!r} requires integer operands.")
            nonlinear = child_nonlinear
            if op == "mul" and not (isinstance(args[0], IntLit) or isinstance(args[1], IntLit)):
                nonlinear = True
            return OpExpr(op=op, args=args, sort="int", node_count=node_count, has_nonlinear=nonlinear)

        if op == "ite":
            if args[0].sort != "bool":
                raise RequestError("type", join_pointer(pointer, 1), "Operator 'ite' condition must be Boolean.")
            if args[1].sort != args[2].sort:
                raise RequestError(
                    "type",
                    pointer,
                    f"Operator 'ite' branches must have the same sort, got {args[1].sort} and {args[2].sort}.",
                )
            return OpExpr(
                op=op,
                args=args,
                sort=args[1].sort,
                node_count=node_count,
                has_nonlinear=child_nonlinear,
            )

        raise InternalIntegrityError(f"Unhandled operator {op!r}")


def parse_model_request(raw: dict[str, Any]) -> ModelRequest:
    """Validate and parse a version-2 model request object (§5)."""
    allowed_top = {"version", "kind", "mode", "variables", "assumptions", "obligations"}
    for key in raw:
        if key not in allowed_top:
            raise RequestError("shape", join_pointer("", key), f"Unknown top-level field {key!r}.")

    for req_key in ("variables", "assumptions", "obligations"):
        if req_key not in raw:
            raise RequestError("shape", "", f"Missing required top-level field {req_key!r}.")

    mode_raw = raw.get("mode", "auto")
    if not isinstance(mode_raw, str) or mode_raw not in VALID_MODES:
        raise RequestError("shape", "/mode", f"Invalid mode {mode_raw!r}; expected one of {sorted(VALID_MODES)}.")
    mode: Mode = mode_raw  # type: ignore[assignment]

    vars_raw = raw["variables"]
    if not isinstance(vars_raw, dict):
        raise RequestError("shape", "/variables", "Field 'variables' must be an object.")
    if len(vars_raw) > MAX_VARIABLES:
        raise RequestError("limit", "/variables", f"Number of variables exceeds limit of {MAX_VARIABLES}.")

    variables: dict[str, Domain] = {}
    for var_name, dom_raw in vars_raw.items():
        var_ptr = join_pointer("/variables", var_name)
        if not _VAR_NAME_RE.fullmatch(var_name):
            raise RequestError("shape", var_ptr, f"Invalid variable name {var_name!r}.")
        variables[var_name] = _parse_domain(dom_raw, var_ptr)

    assumptions_raw = raw["assumptions"]
    if not isinstance(assumptions_raw, list):
        raise RequestError("shape", "/assumptions", "Field 'assumptions' must be an array.")
    if len(assumptions_raw) > MAX_ASSUMPTIONS:
        raise RequestError("limit", "/assumptions", f"Number of assumptions exceeds limit of {MAX_ASSUMPTIONS}.")

    obligations_raw = raw["obligations"]
    if not isinstance(obligations_raw, list):
        raise RequestError("shape", "/obligations", "Field 'obligations' must be an array.")
    if len(obligations_raw) == 0:
        raise RequestError("shape", "/obligations", "Field 'obligations' must be nonempty.")
    if len(obligations_raw) > MAX_OBLIGATIONS:
        raise RequestError("limit", "/obligations", f"Number of obligations exceeds limit of {MAX_OBLIGATIONS}.")

    parser = _ExprParser(variables)
    assumptions: list[Expr] = []
    for idx, a_raw in enumerate(assumptions_raw):
        a_ptr = join_pointer("/assumptions", idx)
        expr = parser.parse(a_raw, a_ptr)
        if expr.sort != "bool":
            raise RequestError("type", a_ptr, "Assumption expression must have Boolean sort.")
        assumptions.append(expr)

    obligations: list[Obligation] = []
    seen_ids: set[str] = set()
    for idx, ob_raw in enumerate(obligations_raw):
        ob_ptr = join_pointer("/obligations", idx)
        if not isinstance(ob_raw, dict):
            raise RequestError("shape", ob_ptr, "Obligation entry must be an object.")
        ob_id = ob_raw.get("id")
        if not isinstance(ob_id, str) or not _OBLIGATION_ID_RE.fullmatch(ob_id):
            raise RequestError("shape", join_pointer(ob_ptr, "id"), f"Invalid obligation id {ob_id!r}.")
        if ob_id in seen_ids:
            raise RequestError("duplicate_id", join_pointer(ob_ptr, "id"), f"Duplicate obligation id {ob_id!r}.")
        seen_ids.add(ob_id)

        claim = ob_raw.get("claim")
        if not isinstance(claim, str) or claim not in VALID_CLAIMS:
            raise RequestError("shape", join_pointer(ob_ptr, "claim"), f"Invalid claim {claim!r}.")

        if claim in ("always", "possible"):
            expected_keys = {"id", "claim", "expr"}
            for k in ob_raw:
                if k not in expected_keys:
                    raise RequestError("shape", join_pointer(ob_ptr, k), f"Unknown field {k!r} for {claim!r} claim.")
            if "expr" not in ob_raw:
                raise RequestError("shape", ob_ptr, f"Missing required field 'expr' for {claim!r} claim.")
            expr_ptr = join_pointer(ob_ptr, "expr")
            expr = parser.parse(ob_raw["expr"], expr_ptr)
            if expr.sort != "bool":
                raise RequestError("type", expr_ptr, f"Claim {claim!r} requires a Boolean expression.")
            c_sha = model_claim_sha256(vars_raw, assumptions_raw, ob_raw)
            obligations.append(Obligation(id=ob_id, claim=claim, claim_sha256=c_sha, expr=expr))  # type: ignore[arg-type]
        else:
            expected_keys = {"id", "claim", "left", "right"}
            for k in ob_raw:
                if k not in expected_keys:
                    raise RequestError("shape", join_pointer(ob_ptr, k), f"Unknown field {k!r} for 'equivalent' claim.")
            if "left" not in ob_raw or "right" not in ob_raw:
                raise RequestError("shape", ob_ptr, "Claim 'equivalent' requires 'left' and 'right' fields.")
            left_expr = parser.parse(ob_raw["left"], join_pointer(ob_ptr, "left"))
            right_expr = parser.parse(ob_raw["right"], join_pointer(ob_ptr, "right"))
            if left_expr.sort != right_expr.sort:
                raise RequestError(
                    "type",
                    ob_ptr,
                    f"Claim 'equivalent' requires same-sort operands, got {left_expr.sort} and {right_expr.sort}.",
                )
            c_sha = model_claim_sha256(vars_raw, assumptions_raw, ob_raw)
            obligations.append(
                Obligation(
                    id=ob_id,
                    claim="equivalent",
                    claim_sha256=c_sha,
                    left=left_expr,
                    right=right_expr,
                )
            )

    return ModelRequest(
        mode=mode,
        variables=variables,
        assumptions=tuple(assumptions),
        obligations=tuple(obligations),
        raw_variables=vars_raw,
        raw_assumptions=assumptions_raw,
    )


def referenced_variables(expr: Expr) -> set[str]:
    """Collect all variable names referenced anywhere in expr."""
    found: set[str] = set()
    stack: list[Expr] = [expr]
    while stack:
        node = stack.pop()
        if isinstance(node, VarExpr):
            found.add(node.name)
        elif isinstance(node, OpExpr):
            stack.extend(node.args)
    return found


def is_exact_fragment(expr: Expr, variables: dict[str, Domain]) -> bool:
    """Return True iff expr belongs to the exact partition fragment (§6.1).

    Accepted:
    - Boolean expressions (bool literals, bool vars, not, and, or, ite over bool)
    - Boolean equality (eq of two exact-fragment bool expressions)
    - Comparisons (eq, lt, le, gt, ge) of a bounded integer variable with an integer literal
      (in either order), or comparison of two integer literals.
    """
    if isinstance(expr, BoolLit):
        return True
    if isinstance(expr, VarExpr):
        return expr.sort == "bool"
    if isinstance(expr, IntLit):
        return False
    if isinstance(expr, OpExpr):
        if expr.op in ("not", "and", "or"):
            return all(is_exact_fragment(a, variables) for a in expr.args)
        if expr.op == "ite":
            return expr.sort == "bool" and all(is_exact_fragment(a, variables) for a in expr.args)
        if expr.op == "eq" and expr.args[0].sort == "bool":
            return is_exact_fragment(expr.args[0], variables) and is_exact_fragment(expr.args[1], variables)
        if expr.op in COMPARISON_OPS and expr.args[0].sort == "int":
            left, right = expr.args
            if isinstance(left, VarExpr) and isinstance(right, IntLit):
                return isinstance(variables[left.name], BoundedIntDomain)
            if isinstance(left, IntLit) and isinstance(right, VarExpr):
                return isinstance(variables[right.name], BoundedIntDomain)
            if isinstance(left, IntLit) and isinstance(right, IntLit):
                return True
            return False
    return False


def eval_expr(expr: Expr, assignment: dict[str, bool | int]) -> bool | int:
    """Evaluate a typed expression with exact arbitrary-precision integer arithmetic."""
    if isinstance(expr, BoolLit):
        return expr.value
    if isinstance(expr, IntLit):
        return expr.value
    if isinstance(expr, VarExpr):
        if expr.name not in assignment:
            raise InternalIntegrityError(f"Assignment missing variable {expr.name!r} during evaluation.")
        return assignment[expr.name]
    if isinstance(expr, OpExpr):
        op = expr.op
        if op == "not":
            return not bool(eval_expr(expr.args[0], assignment))
        if op == "and":
            for a in expr.args:
                if not bool(eval_expr(a, assignment)):
                    return False
            return True
        if op == "or":
            for a in expr.args:
                if bool(eval_expr(a, assignment)):
                    return True
            return False
        if op == "eq":
            lv = eval_expr(expr.args[0], assignment)
            rv = eval_expr(expr.args[1], assignment)
            return lv == rv and type(lv) is type(rv)
        if op == "lt":
            return int(eval_expr(expr.args[0], assignment)) < int(eval_expr(expr.args[1], assignment))
        if op == "le":
            return int(eval_expr(expr.args[0], assignment)) <= int(eval_expr(expr.args[1], assignment))
        if op == "gt":
            return int(eval_expr(expr.args[0], assignment)) > int(eval_expr(expr.args[1], assignment))
        if op == "ge":
            return int(eval_expr(expr.args[0], assignment)) >= int(eval_expr(expr.args[1], assignment))
        if op == "add":
            total = 0
            for a in expr.args:
                total += int(eval_expr(a, assignment))
            return total
        if op == "sub":
            return int(eval_expr(expr.args[0], assignment)) - int(eval_expr(expr.args[1], assignment))
        if op == "mul":
            return int(eval_expr(expr.args[0], assignment)) * int(eval_expr(expr.args[1], assignment))
        if op == "ite":
            cond = bool(eval_expr(expr.args[0], assignment))
            return eval_expr(expr.args[1] if cond else expr.args[2], assignment)
    raise InternalIntegrityError(f"Cannot evaluate expression node {expr!r}.")


def validate_assignment(
    variables: dict[str, Domain],
    assumptions: tuple[Expr, ...],
    condition: Expr | None,
    assignment: dict[str, bool | int],
) -> None:
    """Independently verify that assignment covers all variables, respects domains, assumptions, and condition.

    Raises InternalIntegrityError on any mismatch (§6.1, §6.2).
    """
    if set(assignment.keys()) != set(variables.keys()):
        raise InternalIntegrityError("Witness assignment variable set does not match declared variables.")
    for name, dom in variables.items():
        val = assignment[name]
        if isinstance(dom, BoolDomain):
            if not isinstance(val, bool):
                raise InternalIntegrityError(f"Witness for Boolean variable {name!r} is not bool.")
        elif isinstance(dom, BoundedIntDomain):
            if isinstance(val, bool) or not isinstance(val, int):
                raise InternalIntegrityError(f"Witness for bounded integer variable {name!r} is not int.")
            if val < dom.lo or val > dom.hi:
                raise InternalIntegrityError(
                    f"Witness value {val} for {name!r} violates domain [{dom.lo}, {dom.hi}]."
                )
        elif isinstance(dom, UnboundedIntDomain):
            if isinstance(val, bool) or not isinstance(val, int):
                raise InternalIntegrityError(f"Witness for unbounded integer variable {name!r} is not int.")
    for idx, assumption in enumerate(assumptions):
        res = eval_expr(assumption, assignment)
        if res is not True:
            raise InternalIntegrityError(f"Witness failed replay on assumption {idx}.")
    if condition is not None:
        res = eval_expr(condition, assignment)
        if res is not True:
            raise InternalIntegrityError("Witness failed replay on query search condition.")


def conjoin_exprs(exprs: list[Expr]) -> Expr:
    """Return a single Boolean expression representing the conjunction of exprs."""
    if not exprs:
        return BoolLit(value=True)
    if len(exprs) == 1:
        return exprs[0]
    return OpExpr(
        op="and",
        args=tuple(exprs),
        sort="bool",
        node_count=1 + sum(e.node_count for e in exprs),
        has_nonlinear=any(e.has_nonlinear for e in exprs),
    )
