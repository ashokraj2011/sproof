"""Auto-prover companion module (outside sproof core): paste a Python, C, or Java program + property
and automatically generate a formal SProof verification job & proof certificate.

Trust boundary:
- SProof's core engine is NEVER modified.
- Python pure functions are parsed with `ast.parse` (never executed) and translated to SProof
  wire-format-2 QF_LIA models (verified by cvc5 + Carcara certified-smt or exact partition).
- C functions get an auto-generated CBMC harness verified by pinned CBMC 6.11.0 (with overflow,
  bounds, pointer, div-by-zero, unwinding, and reachability checks).
- Java static methods get an auto-generated CProver harness compiled to real JARs and verified
  by pinned JBMC 6.11.0 (with runtime safety, unwinding, and reachability checks).
- Every generated formal statement / harness / SMT query / Alethe proof is returned transparently.
"""

from __future__ import annotations

import ast
import json
import os
import re
import subprocess
from pathlib import Path
from typing import Any

from sproof import WIRE_VERSION
from sproof.backends import NativeConfigs
from sproof.cli import run_check
from sproof.engine import EngineConfig
from sproof.evidence import sha256_bytes, sha256_file
from sproof.java import _discover_jbmc_models


# ---------------------------------------------------------------------------
# 1. Pure Python -> SProof v2 Model Translator (AST-based, never execs code)
# ---------------------------------------------------------------------------

def _ast_expr_to_sproof(node: ast.AST, env: dict[str, Any], var_types: dict[str, str]) -> Any:
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool):
            return node.value
        if isinstance(node.value, int):
            return node.value
        raise ValueError(f"Unsupported constant {node.value!r}; only bool and int are supported.")

    if isinstance(node, ast.Name):
        if node.id in env:
            return env[node.id]
        if node.id in var_types:
            return node.id
        raise ValueError(f"Unbound variable {node.id!r}.")

    if isinstance(node, ast.UnaryOp):
        if isinstance(node.op, ast.Not):
            return ["not", _ast_expr_to_sproof(node.operand, env, var_types)]
        if isinstance(node.op, ast.USub):
            if isinstance(node.operand, ast.Constant) and isinstance(node.operand.value, int) and not isinstance(node.operand.value, bool):
                return -node.operand.value
            return ["sub", 0, _ast_expr_to_sproof(node.operand, env, var_types)]
        if isinstance(node.op, ast.UAdd):
            return _ast_expr_to_sproof(node.operand, env, var_types)
        raise ValueError(f"Unsupported unary operator {type(node.op).__name__}.")

    if isinstance(node, ast.BoolOp):
        op = "and" if isinstance(node.op, ast.And) else "or"
        return [op, *(_ast_expr_to_sproof(v, env, var_types) for v in node.values)]

    if isinstance(node, ast.BinOp):
        left = _ast_expr_to_sproof(node.left, env, var_types)
        right = _ast_expr_to_sproof(node.right, env, var_types)
        if isinstance(node.op, ast.Add):
            return ["add", left, right]
        if isinstance(node.op, ast.Sub):
            return ["sub", left, right]
        if isinstance(node.op, ast.Mult):
            return ["mul", left, right]
        raise ValueError(f"Unsupported binary operator {type(node.op).__name__} (only +, -, * supported in QF_LIA).")

    if isinstance(node, ast.Compare):
        parts: list[Any] = []
        lhs = _ast_expr_to_sproof(node.left, env, var_types)
        for op_node, comp in zip(node.ops, node.comparators):
            rhs = _ast_expr_to_sproof(comp, env, var_types)
            if isinstance(op_node, ast.Eq):
                parts.append(["eq", lhs, rhs])
            elif isinstance(op_node, ast.NotEq):
                parts.append(["not", ["eq", lhs, rhs]])
            elif isinstance(op_node, ast.Lt):
                parts.append(["lt", lhs, rhs])
            elif isinstance(op_node, ast.LtE):
                parts.append(["le", lhs, rhs])
            elif isinstance(op_node, ast.Gt):
                parts.append(["gt", lhs, rhs])
            elif isinstance(op_node, ast.GtE):
                parts.append(["ge", lhs, rhs])
            else:
                raise ValueError(f"Unsupported comparison {type(op_node).__name__}.")
            lhs = rhs
        return parts[0] if len(parts) == 1 else ["and", *parts]

    if isinstance(node, ast.IfExp):
        return [
            "ite",
            _ast_expr_to_sproof(node.test, env, var_types),
            _ast_expr_to_sproof(node.body, env, var_types),
            _ast_expr_to_sproof(node.orelse, env, var_types),
        ]

    raise ValueError(f"Unsupported Python expression node {type(node).__name__}.")


def _translate_stmts(stmts: list[ast.stmt], env: dict[str, Any], var_types: dict[str, str]) -> Any:
    """Symbolically execute straight-line / branching pure Python statements into a single return expression."""
    cur_env = dict(env)
    for idx, st in enumerate(stmts):
        if isinstance(st, ast.Return):
            if st.value is None:
                raise ValueError("Function must return a value.")
            return _ast_expr_to_sproof(st.value, cur_env, var_types)
        if isinstance(st, ast.Assign):
            if len(st.targets) != 1 or not isinstance(st.targets[0], ast.Name):
                raise ValueError("Only simple variable assignments `x = expr` are supported.")
            cur_env[st.targets[0].id] = _ast_expr_to_sproof(st.value, cur_env, var_types)
            continue
        if isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name) and st.value is not None:
            cur_env[st.target.id] = _ast_expr_to_sproof(st.value, cur_env, var_types)
            continue
        if isinstance(st, ast.If):
            cond = _ast_expr_to_sproof(st.test, cur_env, var_types)
            rest = stmts[idx + 1 :]
            then_expr = _translate_stmts(list(st.body) + rest, cur_env, var_types)
            else_expr = _translate_stmts(list(st.orelse) + rest, cur_env, var_types)
            return ["ite", cond, then_expr, else_expr]
        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
            # Docstring
            continue
        raise ValueError(f"Unsupported Python statement {type(st).__name__} (loops/side effects require bounded/inductive prover).")
    raise ValueError("All paths in Python function must end with a `return` statement.")


def _infer_py_sort(ann: ast.expr | None) -> str:
    if isinstance(ann, ast.Name):
        if ann.id == "bool":
            return "bool"
        if ann.id == "int":
            return "int"
    return "int"


def prove_python_program(
    *,
    source: str,
    precondition: str,
    postcondition: str,
    mode: str,
    evidence_dir: Path,
    engine_config: EngineConfig,
) -> dict[str, Any]:
    """Translate a pure Python function + precondition/postcondition into an SProof v2 model and prove it."""
    tree = ast.parse(source)
    funcs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if len(funcs) != 1:
        raise ValueError(f"Expected exactly 1 top-level Python function (`def ...`), found {len(funcs)}.")
    fn = funcs[0]

    variables: dict[str, Any] = {}
    var_types: dict[str, str] = {}
    for arg in fn.args.args:
        sort = _infer_py_sort(arg.annotation)
        variables[arg.arg] = sort
        var_types[arg.arg] = sort

    result_expr = _translate_stmts(fn.body, {}, var_types)

    assumptions: list[Any] = []
    if precondition.strip():
        pre_ast = ast.parse(precondition.strip(), mode="eval").body
        assumptions.append(_ast_expr_to_sproof(pre_ast, {}, var_types))

    if not postcondition.strip():
        raise ValueError("Please provide a postcondition property to prove (using `result` for the return value).")
    post_ast = ast.parse(postcondition.strip(), mode="eval").body
    post_expr = _ast_expr_to_sproof(post_ast, {"result": result_expr}, var_types)

    eff_mode = mode if mode in ("auto", "exact", "smt", "certified-smt") else "certified-smt"
    sproof_req = {
        "version": WIRE_VERSION,
        "kind": "model",
        "mode": eff_mode,
        "variables": variables,
        "assumptions": assumptions,
        "obligations": [
            {
                "id": f"{fn.name}-postcondition",
                "claim": "always",
                "expr": post_expr,
            }
        ],
    }
    raw_bytes = (json.dumps(sproof_req, indent=2) + "\n").encode("utf-8")
    exit_code, response = run_check(raw_bytes, evidence_dir, engine_config=engine_config)

    # If certified-smt returned certificate_unverified because cvc5 used a Real Farkas rule outside
    # Carcara's narrow RARE subset, surface that transparently without silently downgrading.
    return {
        "language": "python",
        "functionName": fn.name,
        "generatedArtifact": {
            "kind": "sproof-model-json",
            "content": raw_bytes.decode("utf-8"),
        },
        "exitCode": exit_code,
        "result": response,
    }


# ---------------------------------------------------------------------------
# 2. C Function -> Auto-Generated CBMC Harness -> SProof `c-cbmc`
# ---------------------------------------------------------------------------

_C_FN_RE = re.compile(
    r"^\s*(?:static\s+)?(?:inline\s+)?((?:unsigned\s+|signed\s+|const\s+)?(?:_Bool|bool|int|long|short|char|void))\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{",
    re.MULTILINE,
)


def _c_nondet_for_type(ctype: str) -> str:
    t = ctype.strip()
    if t in ("_Bool", "bool"):
        return "nondet_bool()"
    if "unsigned" in t:
        return "nondet_uint()"
    if "long" in t:
        return "nondet_long()"
    return "nondet_int()"


def prove_c_program(
    *,
    source: str,
    precondition: str,
    postcondition: str,
    unwind: int,
    stage_dir: Path,
    evidence_dir: Path,
    engine_config: EngineConfig,
    native_configs: NativeConfigs,
) -> dict[str, Any]:
    """Auto-generate a CBMC harness for a pasted C function and verify it with SProof `c-cbmc`."""
    m = _C_FN_RE.search(source)
    if not m:
        raise ValueError("Could not find a C function signature (e.g. `int clamp(int v, int lo, int hi) { ... }`).")
    ret_type, fn_name, raw_params = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()

    params: list[tuple[str, str]] = []
    if raw_params and raw_params != "void":
        for p in raw_params.split(","):
            toks = p.strip().rsplit(" ", 1)
            if len(toks) != 2:
                raise ValueError(f"Unsupported C parameter declaration: {p!r}")
            params.append((toks[0].strip(), toks[1].strip().lstrip("*")))

    harness_fn = f"{fn_name}_auto_harness"
    lines = [
        "#include <assert.h>",
        "#include <stdbool.h>",
        f"{ret_type} {fn_name}({raw_params});",
        "int nondet_int(void);",
        "unsigned int nondet_uint(void);",
        "long nondet_long(void);",
        "_Bool nondet_bool(void);",
        "void __CPROVER_assume(_Bool);",
        "",
        f"void {harness_fn}(void) {{",
    ]
    for ptype, pname in params:
        lines.append(f"    {ptype} {pname} = {_c_nondet_for_type(ptype)};")
    if precondition.strip():
        lines.append(f"    __CPROVER_assume({precondition.strip()});")
    arg_names = ", ".join(pname for _, pname in params)
    if ret_type == "void":
        lines.append(f"    {fn_name}({arg_names});")
        prop = postcondition.strip() or "1"
        lines.append(f"    assert({prop});")
    else:
        lines.append(f"    {ret_type} result = {fn_name}({arg_names});")
        prop = postcondition.strip() or "1"
        lines.append(f"    assert({prop});")
    lines.append("}")
    harness_src = "\n".join(lines) + "\n"

    stage_dir.mkdir(parents=True, exist_ok=True)
    cand_file = stage_dir / "candidate.c"
    harn_file = stage_dir / "harness.c"
    cand_bytes = source.encode("utf-8")
    harn_bytes = harness_src.encode("utf-8")
    cand_file.write_bytes(cand_bytes)
    harn_file.write_bytes(harn_bytes)

    sproof_req = {
        "version": WIRE_VERSION,
        "kind": "c-cbmc",
        "candidate": {"path": "candidate.c", "sha256": sha256_bytes(cand_bytes)},
        "harness": {"path": "harness.c", "sha256": sha256_bytes(harn_bytes)},
        "entryFunction": harness_fn,
        "unwind": max(1, min(128, unwind)),
        "obligation": {
            "id": f"{fn_name}-postcondition",
            "assertionId": f"{harness_fn}.assertion.1",
            "domainNote": f"Auto-generated C harness: assume({precondition.strip() or 'true'}) => assert({postcondition.strip() or '1'})",
        },
    }
    req_bytes = (json.dumps(sproof_req, indent=2) + "\n").encode("utf-8")
    req_file = stage_dir / "request.json"
    req_file.write_bytes(req_bytes)

    exit_code, response = run_check(
        req_bytes,
        evidence_dir,
        input_path=req_file,
        engine_config=engine_config,
        native_configs=native_configs,
    )
    return {
        "language": "c",
        "functionName": fn_name,
        "generatedArtifact": {
            "kind": "c-cbmc-harness",
            "content": harness_src,
        },
        "exitCode": exit_code,
        "result": response,
    }


# ---------------------------------------------------------------------------
# 3. Java Static Method -> Auto-Generated CProver Harness -> SProof `java-bytecode`
# ---------------------------------------------------------------------------

_JAVA_METHOD_RE = re.compile(
    r"public\s+static\s+(int|boolean|long)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{",
)


def prove_java_program(
    *,
    source: str,
    precondition: str,
    postcondition: str,
    unwind: int,
    stage_dir: Path,
    evidence_dir: Path,
    engine_config: EngineConfig,
    native_configs: NativeConfigs,
) -> dict[str, Any]:
    """Compile a pasted Java class/method, auto-generate a CProver harness, and verify via JBMC."""
    m = _JAVA_METHOD_RE.search(source)
    if not m:
        raise ValueError(
            "Could not find a `public static (int|boolean|long) method(...)` in the Java snippet."
        )
    ret_type, method_name, raw_params = m.group(1), m.group(2), m.group(3).strip()

    # Wrap bare method in a class if the user didn't paste a full class declaration
    if "class " not in source:
        class_name = "Candidate"
        cand_java = f"package autoprove;\npublic final class {class_name} {{\n{source}\n}}\n"
    else:
        cm = re.search(r"class\s+([A-Za-z_][A-Za-z0-9_]*)", source)
        class_name = cm.group(1) if cm else "Candidate"
        if "package " not in source:
            cand_java = f"package autoprove;\n{source}\n"
        else:
            cand_java = re.sub(r"package\s+[^;]+;", "package autoprove;", source, count=1)

    params: list[tuple[str, str]] = []
    if raw_params:
        for p in raw_params.split(","):
            toks = p.strip().split()
            if len(toks) != 2:
                raise ValueError(f"Unsupported Java parameter: {p!r}")
            params.append((toks[0], toks[1]))

    harness_cls = f"{class_name}_{method_name}_Harness"
    h_lines = [
        "package autoprove;",
        "import org.cprover.CProver;",
        f"public final class {harness_cls} {{",
        "    public static void main(String[] args) {",
    ]
    for ptype, pname in params:
        if ptype == "int":
            h_lines.append(f"        int {pname} = CProver.nondetInt();")
        elif ptype == "boolean":
            h_lines.append(f"        boolean {pname} = CProver.nondetBoolean();")
        elif ptype == "long":
            h_lines.append(f"        long {pname} = CProver.nondetLong();")
        else:
            raise ValueError(f"Auto-harness currently supports primitive int/boolean/long parameters, got {ptype!r}.")
    if precondition.strip():
        h_lines.append(f"        CProver.assume({precondition.strip()});")
    arg_list = ", ".join(pname for _, pname in params)
    h_lines.append(f"        {ret_type} result = {class_name}.{method_name}({arg_list});")
    prop = postcondition.strip() or "true"
    h_lines.append(f"        assert {prop};")
    h_lines.extend(["    }", "}", ""])
    harness_java = "\n".join(h_lines)

    jbmc_path = native_configs.java.jbmc_path
    if jbmc_path is None or not jbmc_path.is_file():
        raise ValueError("JBMC is not configured on this server.")
    model_jars = _discover_jbmc_models(jbmc_path, native_configs.java.models_classpath)
    if not model_jars:
        raise ValueError("JBMC model libraries (core-models.jar / cprover-api.jar) not found.")

    stage_dir.mkdir(parents=True, exist_ok=True)
    src_dir = stage_dir / "src" / "autoprove"
    src_dir.mkdir(parents=True, exist_ok=True)
    cand_src_file = src_dir / f"{class_name}.java"
    harn_src_file = src_dir / f"{harness_cls}.java"
    cand_src_file.write_text(cand_java, encoding="utf-8")
    harn_src_file.write_text(harness_java, encoding="utf-8")

    c_cls = stage_dir / "c_cls"; c_cls.mkdir()
    h_cls = stage_dir / "h_cls"; h_cls.mkdir()
    cand_jar = stage_dir / "candidate.jar"
    harn_jar = stage_dir / "harness.jar"

    p_c = subprocess.run(["javac", "--release", "8", "-d", str(c_cls), str(cand_src_file)], capture_output=True, text=True)
    if p_c.returncode != 0:
        raise ValueError(f"Java candidate compile error:\n{p_c.stderr.strip()}")
    subprocess.run(["jar", "cf", str(cand_jar), "-C", str(c_cls), "."], check=True, capture_output=True)

    cp = os.pathsep.join([str(cand_jar), *(str(p) for p in model_jars)])
    p_h = subprocess.run(["javac", "--release", "8", "-cp", cp, "-d", str(h_cls), str(harn_src_file)], capture_output=True, text=True)
    if p_h.returncode != 0:
        raise ValueError(f"Java harness compile error (check precondition/postcondition syntax):\n{p_h.stderr.strip()}")
    subprocess.run(["jar", "cf", str(harn_jar), "-C", str(h_cls), "."], check=True, capture_output=True)

    entry_fqn = f"autoprove.{harness_cls}"
    sproof_req = {
        "version": WIRE_VERSION,
        "kind": "java-bytecode",
        "candidate": {"path": "candidate.jar", "sha256": sha256_file(cand_jar)},
        "harness": {"path": "harness.jar", "sha256": sha256_file(harn_jar)},
        "entryClass": entry_fqn,
        "unwind": max(8, min(128, unwind)),
        "obligation": {
            "id": f"{method_name}-postcondition",
            "assertionId": f"java::{entry_fqn}.main:([Ljava/lang/String;)V.assertion.1",
            "domainNote": f"Auto-generated Java harness: assume({precondition.strip() or 'true'}) => assert({prop})",
        },
    }
    req_bytes = (json.dumps(sproof_req, indent=2) + "\n").encode("utf-8")
    req_file = stage_dir / "request.json"
    req_file.write_bytes(req_bytes)

    exit_code, response = run_check(
        req_bytes,
        evidence_dir,
        input_path=req_file,
        engine_config=engine_config,
        native_configs=native_configs,
    )
    return {
        "language": "java",
        "functionName": f"{class_name}.{method_name}",
        "generatedArtifact": {
            "kind": "java-cprover-harness",
            "content": harness_java,
        },
        "exitCode": exit_code,
        "result": response,
    }
