#!/usr/bin/env python3
"""Standalone companion tool (outside sproof core) to inspect a Java method and scaffold a CProver harness.

This tool NEVER modifies sproof's verification core or claims proof credit. It extracts a
structured, human- and LLM-readable explanation of a compiled Java method (signature,
bytecode capabilities, control-flow/overflow/array risks) and optionally scaffolds a starter
CProver harness and SProof v1.1 request template for independent review.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

# Allow running directly as `python3 tools/inspect_java.py` from repo root
REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from sproof.evidence import sha256_file
from sproof.java import _inspect_jar

_SIG_RE = re.compile(
    r"^\s*(?:public|private|protected)?\s*(static\s+)?([\w\[\].$]+)\s+([A-Za-z_][A-Za-z0-9_]*)\(([^)]*)\)"
)
_OFFSET_RE = re.compile(r"^\s*(\d+):\s+([a-z0-9_]+)(?:\s+(.*))?$")


def _parse_javap_method(javap_text: str, method_name: str) -> dict[str, Any]:
    """Extract method signature, bytecode lines, and structural risk indicators from `javap -p -c`."""
    lines = javap_text.splitlines()
    found_sig: str | None = None
    is_static = False
    return_type = ""
    params: list[tuple[str, str]] = []
    bytecode: list[tuple[int, str, str]] = []

    i = 0
    while i < len(lines):
        m = _SIG_RE.match(lines[i])
        if m and m.group(3) == method_name:
            found_sig = lines[i].strip().rstrip(";")
            is_static = bool(m.group(1))
            return_type = m.group(2)
            raw_params = m.group(4).strip()
            if raw_params:
                for idx, ptype in enumerate(raw_params.split(",")):
                    params.append((ptype.strip(), f"arg{idx}"))
            i += 1
            # Advance to Code:
            while i < len(lines) and lines[i].strip() != "Code:":
                if lines[i].strip() == "}" or _SIG_RE.match(lines[i]):
                    break
                i += 1
            if i < len(lines) and lines[i].strip() == "Code:":
                i += 1
                while i < len(lines):
                    ln = lines[i]
                    if not ln.strip():
                        break
                    om = _OFFSET_RE.match(ln)
                    if om:
                        bytecode.append((int(om.group(1)), om.group(2), (om.group(3) or "").strip()))
                    i += 1
            break
        i += 1

    if found_sig is None:
        raise ValueError(f"Method {method_name!r} not found in javap output.")

    # Analyze bytecode for structural properties & risks
    has_loop = False
    overflow_ops: list[str] = []
    array_ops: list[str] = []
    return_count = 0
    branches = 0

    for offset, op, operand in bytecode:
        if op.startswith("if") or op == "goto":
            branches += 1
            m_target = re.search(r"\b(\d+)\b", operand)
            if m_target and int(m_target.group(1)) <= offset:
                has_loop = True
        if op in ("iadd", "isub", "imul", "ineg", "ladd", "lsub", "lmul", "lneg"):
            overflow_ops.append(f"{offset}:{op}")
        if op in ("arraylength", "baload", "iaload", "laload", "bastore", "iastore", "lastore", "newarray"):
            array_ops.append(f"{offset}:{op}")
        if op.endswith("return"):
            return_count += 1

    risks: list[str] = []
    if has_loop:
        risks.append("Contains backward jump (loop): harness must bound loop iterations and set sufficient `unwind`.")
    if overflow_ops:
        risks.append(
            f"Contains signed integer arithmetic ({', '.join(overflow_ops[:6])}): Java wraps on 32/64-bit overflow unlike mathematical integers."
        )
    if array_ops:
        risks.append(
            f"Contains array operations ({', '.join(array_ops[:6])}): harness must establish non-null arrays and length/index bounds."
        )
    if return_count > 1:
        risks.append(f"Has {return_count} return paths (early returns): reference contract should cover all paths independently.")

    return {
        "signature": found_sig,
        "isStatic": is_static,
        "returnType": return_type,
        "parameters": [{"type": t, "name": n} for t, n in params],
        "instructionCount": len(bytecode),
        "branchCount": branches,
        "hasLoop": has_loop,
        "returnCount": return_count,
        "overflowOps": overflow_ops,
        "arrayOps": array_ops,
        "risks": risks,
        "bytecodePreview": [f"{off}: {op} {arg}".rstrip() for off, op, arg in bytecode[:40]],
    }


def inspect_java_method(
    jar_path: Path,
    class_name: str,
    method_name: str,
    *,
    source_path: Path | None = None,
) -> dict[str, Any]:
    """Inspect a compiled Java method in a JAR and return a structured explanation."""
    if not jar_path.is_file():
        raise FileNotFoundError(f"JAR not found: {jar_path}")

    classes, expanded_bytes, cap_err = _inspect_jar(jar_path, check_capabilities=True)
    class_file = class_name.replace(".", "/") + ".class"
    if class_file not in classes:
        raise ValueError(f"Class {class_name!r} not found in {jar_path.name}.")

    proc = subprocess.run(
        ["javap", "-cp", str(jar_path), "-p", "-c", class_name],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"javap failed: {proc.stderr.strip()}")

    method_info = _parse_javap_method(proc.stdout, method_name)
    source_text = source_path.read_text("utf-8") if (source_path and source_path.is_file()) else None

    return {
        "jarPath": jar_path.name,
        "jarSha256": sha256_file(jar_path),
        "jarExpandedBytes": expanded_bytes,
        "sproofBytecodeSubsetOk": cap_err is None,
        "sproofBytecodeSubsetIssue": cap_err,
        "className": class_name,
        "methodName": method_name,
        "method": method_info,
        "sourceExcerpt": source_text,
    }


def _nondet_init_lines(params: list[dict[str, str]]) -> list[str]:
    lines: list[str] = []
    has_array = any(p["type"].endswith("[]") for p in params)
    if has_array:
        lines.append("        int len = CProver.nondetInt();")
        lines.append("        CProver.assume(len >= 0 && len <= 8); // TODO: review array length bound")
    for p in params:
        t, n = p["type"], p["name"]
        if t == "int":
            lines.append(f"        int {n} = CProver.nondetInt();")
        elif t == "boolean":
            lines.append(f"        boolean {n} = CProver.nondetBoolean();")
        elif t == "long":
            lines.append(f"        long {n} = CProver.nondetLong();")
        elif t == "boolean[]":
            lines.append(f"        boolean[] {n} = new boolean[len];")
            lines.append(f"        for (int i = 0; i < len; i++) {{ {n}[i] = CProver.nondetBoolean(); }}")
        elif t == "int[]":
            lines.append(f"        int[] {n} = new int[len];")
            lines.append(f"        for (int i = 0; i < len; i++) {{ {n}[i] = CProver.nondetInt(); }}")
        else:
            lines.append(f"        // TODO: initialize unsupported/custom type {t} {n}")
    return lines


def generate_harness_java(info: dict[str, Any]) -> tuple[str, str]:
    """Generate a starter CProver harness Java file for independent review."""
    class_name = info["className"]
    pkg = class_name.rsplit(".", 1)[0] if "." in class_name else ""
    simple_cls = class_name.rsplit(".", 1)[-1]
    method_name = info["methodName"]
    harness_simple = f"{simple_cls}_{method_name}_Harness"
    harness_fqn = f"{pkg}.{harness_simple}" if pkg else harness_simple

    m = info["method"]
    params = m["parameters"]
    ret_type = m["returnType"]
    arg_list = ", ".join(p["name"] for p in params)

    lines: list[str] = []
    if pkg:
        lines.append(f"package {pkg};")
        lines.append("")
    lines.extend([
        "import org.cprover.CProver;",
        "",
        "/**",
        f" * Starter SProof/JBMC verification harness for {class_name}.{method_name}.",
        " * IMPORTANT: Replace the TODO expected computation with an INDEPENDENT specification",
        " * derived from reviewed requirements (never copied from the candidate implementation).",
        " */",
        f"public final class {harness_simple} {{",
        "    public static void main(String[] args) {",
    ])
    lines.extend(_nondet_init_lines(params))
    lines.append("")
    lines.append("        // TODO: add justified precondition assumptions via CProver.assume(...)")
    lines.append("")
    if m["isStatic"]:
        if ret_type == "void":
            lines.append(f"        {simple_cls}.{method_name}({arg_list});")
            lines.append("        // TODO: assert expected observable postcondition")
            lines.append("        assert true;")
        else:
            lines.append(f"        {ret_type} actual = {simple_cls}.{method_name}({arg_list});")
            lines.append(f"        // TODO: compute independent expected {ret_type} value from inputs")
            default_val = "false" if ret_type == "boolean" else "0"
            lines.append(f"        {ret_type} expected = {default_val};")
            lines.append("        assert actual == expected;")
    else:
        lines.append(f"        // TODO: construct {simple_cls} instance and invoke {method_name}({arg_list})")
        lines.append("        assert true;")
    lines.extend(["    }", "}", ""])
    return harness_fqn, "\n".join(lines)


def render_markdown(info: dict[str, Any]) -> str:
    m = info["method"]
    lines = [
        f"# Method Inspection: `{info['className']}.{info['methodName']}`",
        "",
        f"- **Candidate JAR:** `{info['jarPath']}` (`sha256: {info['jarSha256']}`)",
        f"- **Signature:** `{m['signature']}`",
        f"- **SProof v1.1 bytecode subset:** `{'OK' if info['sproofBytecodeSubsetOk'] else 'UNSUPPORTED: ' + str(info['sproofBytecodeSubsetIssue'])}`",
        f"- **Metrics:** {m['instructionCount']} bytecode instructions, {m['branchCount']} branches, {m['returnCount']} return(s), loop={'yes' if m['hasLoop'] else 'no'}",
        "",
        "## Detected Verification Considerations",
    ]
    if m["risks"]:
        for r in m["risks"]:
            lines.append(f"- {r}")
    else:
        lines.append("- Straight-line primitive logic (no loops, arrays, or signed overflow ops detected).")

    lines.extend(["", "## Bytecode Summary", "```text", *m["bytecodePreview"], "```"])

    if info.get("sourceExcerpt"):
        lines.extend(["", "## Source Code", "```java", info["sourceExcerpt"].rstrip(), "```"])

    lines.extend([
        "",
        "## Next Step (Human / LLM Contract Proposal)",
        "1. Compare what the bytecode above actually computes against your intended business requirement.",
        "2. State explicit preconditions, input bounds, and expected output (including edge cases like overflow or empty arrays).",
        "3. Encode the independent expected behavior in the `CProver` harness and challenge it with SProof adequacy queries before running `sproof check`.",
        "",
    ])
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Inspect a Java method and scaffold a CProver harness for SProof.")
    ap.add_argument("jar", type=Path, help="Path to compiled candidate JAR")
    ap.add_argument("class_name", help="Fully qualified Java class name (e.g. pilot.GroupEvaluator)")
    ap.add_argument("method_name", help="Method name to inspect (e.g. groupMatch)")
    ap.add_argument("--source", type=Path, default=None, help="Optional path to .java source file")
    ap.add_argument("--format", choices=("markdown", "json"), default="markdown")
    ap.add_argument("--scaffold-dir", type=Path, default=None, help="Optional directory to write starter harness & request template")
    ap.add_argument("--unwind", type=int, default=12, help="Suggested unwind bound for template request (default: 12)")
    args = ap.parse_args(argv)

    info = inspect_java_method(args.jar, args.class_name, args.method_name, source_path=args.source)
    md = render_markdown(info)

    if args.scaffold_dir is not None:
        args.scaffold_dir.mkdir(parents=True, exist_ok=True)
        harness_fqn, harness_src = generate_harness_java(info)
        harness_rel = Path(harness_fqn.replace(".", "/") + ".java")
        harness_out = args.scaffold_dir / harness_rel
        harness_out.parent.mkdir(parents=True, exist_ok=True)
        harness_out.write_text(harness_src, encoding="utf-8")

        (args.scaffold_dir / "review-summary.md").write_text(md, encoding="utf-8")
        req_template = {
            "version": 2,
            "kind": "java-bytecode",
            "candidate": {"path": info["jarPath"], "sha256": info["jarSha256"]},
            "harness": {"path": "harness.jar", "sha256": "REPLACE_WITH_HARNESS_JAR_SHA256"},
            "entryClass": harness_fqn,
            "unwind": args.unwind,
            "obligation": {
                "id": f"{args.method_name}-contract",
                "assertionId": f"java::{harness_fqn}.main:([Ljava/lang/String;)V.assertion.1",
                "domainNote": "REPLACE_WITH_REVIEWED_DOMAIN_SCOPE",
            },
        }
        (args.scaffold_dir / "request.template.json").write_text(
            json.dumps(req_template, indent=2) + "\n", encoding="utf-8"
        )

    if args.format == "json":
        print(json.dumps(info, indent=2))
    else:
        print(md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
