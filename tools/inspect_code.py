#!/usr/bin/env python3
"""Multi-language code inspector and SProof verification scaffolder (outside sproof core).

Supports Java, C/C++, Python, TypeScript/JavaScript, and Rust source code.
Extracts function signatures, language-specific semantic risks (overflow, nullability,
loops, side effects), recommends the appropriate SProof backend, and generates starter
harnesses or SProof v1.1 model skeletons for human or LLM review.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

EXT_TO_LANG = {
    ".c": "c",
    ".h": "c",
    ".cc": "cpp",
    ".cpp": "cpp",
    ".hpp": "cpp",
    ".java": "java",
    ".py": "python",
    ".ts": "typescript",
    ".tsx": "typescript",
    ".js": "javascript",
    ".mjs": "javascript",
    ".rs": "rust",
}

_FUNC_PATTERNS: dict[str, re.Pattern[str]] = {
    "python": re.compile(r"^\s*def\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*(?:->\s*([^:]+))?:", re.MULTILINE),
    "java": re.compile(
        r"^\s*(?:public|private|protected)?\s*(?:static\s+)?(?:final\s+)?([\w\[\]<>]+)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{",
        re.MULTILINE,
    ),
    "c": re.compile(
        r"^\s*(?:static\s+)?(?:inline\s+)?((?:unsigned\s+|signed\s+|const\s+)?[A-Za-z_][A-Za-z0-9_\s\*]*?)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{",
        re.MULTILINE,
    ),
    "cpp": re.compile(
        r"^\s*(?:static\s+)?(?:inline\s+)?((?:unsigned\s+|signed\s+|const\s+)?[A-Za-z_][A-Za-z0-9_:\s\*&<>]*?)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{",
        re.MULTILINE,
    ),
    "typescript": re.compile(
        r"^\s*(?:export\s+)?(?:async\s+)?function\s+([A-Za-z_$][A-Za-z0-9_$]*)\s*\(([^)]*)\)\s*(?::\s*([^{]+))?\{",
        re.MULTILINE,
    ),
    "javascript": re.compile(
        r"^\s*(?:export\s+)?(?:async\s+)?function\s+([A-Za-z_$][A-Za-z0-9_$]*)\s*\(([^)]*)\)\s*\{",
        re.MULTILINE,
    ),
    "rust": re.compile(
        r"^\s*(?:pub\s+)?(?:async\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>]*>)?\s*\(([^)]*)\)\s*(?:->\s*([^{]+))?\{",
        re.MULTILINE,
    ),
}

_KEYWORDS_NOT_FUNCS = frozenset({"if", "for", "while", "switch", "catch", "else", "return"})


def detect_language(path: Path | None, explicit_lang: str | None) -> str:
    if explicit_lang:
        return explicit_lang.lower()
    if path is not None:
        ext = path.suffix.lower()
        if ext in EXT_TO_LANG:
            return EXT_TO_LANG[ext]
    return "unknown"


def _extract_functions(source: str, lang: str) -> list[dict[str, str]]:
    pat = _FUNC_PATTERNS.get(lang)
    if pat is None:
        return []
    funcs: list[dict[str, str]] = []
    for m in pat.finditer(source):
        if lang in ("java", "c", "cpp"):
            ret_type, name, params = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()
        elif lang in ("python", "typescript", "rust"):
            name, params, ret_type = m.group(1).strip(), m.group(2).strip(), (m.group(3) or "unknown").strip()
        else:
            name, params, ret_type = m.group(1).strip(), m.group(2).strip(), "unknown"
        if name in _KEYWORDS_NOT_FUNCS:
            continue
        funcs.append({"name": name, "params": params, "returnType": ret_type})
    return funcs


def inspect_source(source: str, lang: str, *, filename: str = "<snippet>") -> dict[str, Any]:
    """Analyze source code in any supported language and return structured verification guidance."""
    funcs = _extract_functions(source, lang)
    has_loop = bool(re.search(r"\b(?:for|while|loop)\b", source))
    has_arith = bool(re.search(r"(?<![=!<>])[+\-*](?![=])", source))
    has_div = bool(re.search(r"(?<!/)/(?![/*])|%", source))
    has_index = bool(re.search(r"\[[^\]]+\]", source))
    has_branch = bool(re.search(r"\b(?:if|match|switch|\?)\b", source))

    side_effects: list[str] = []
    if re.search(r"\b(?:Thread|pthread_|tokio::spawn|threading|setTimeout)\b", source):
        side_effects.append("concurrency/threads")
    if re.search(r"\b(?:fetch|http|socket|Socket|urllib|requests\.|net::)\b", source):
        side_effects.append("networking")
    if re.search(r"\b(?:open\(|File|fs\.|std::fs|fopen|system\(|exec|eval\()\b", source):
        side_effects.append("file/process/eval I/O")

    risks: list[str] = []
    if has_loop:
        risks.append("Loops detected: bounded verifiers (CBMC/JBMC) require explicit `unwind` bounds; unbounded loops need induction.")
    if has_arith:
        if lang in ("c", "cpp"):
            risks.append("C/C++ signed integer overflow is undefined behavior (CBMC `--signed-overflow-check` catches this).")
        elif lang == "java":
            risks.append("Java 32/64-bit integer arithmetic wraps silently on overflow (unlike mathematical integers in SProof models).")
        elif lang in ("javascript", "typescript"):
            risks.append("JS/TS `number` uses IEEE-754 float64 (exact only up to ±2^53 - 1); integer models must bound values or use BigInt.")
        elif lang == "rust":
            risks.append("Rust panics on overflow in debug builds and wraps in release builds unless checked/saturating ops are used.")
        elif lang == "python":
            risks.append("Python `int` has arbitrary precision (matches SProof mathematical `int`), but floats are IEEE-754.")
    if has_div:
        risks.append("Division/modulo detected: ensure divisor != 0 precondition or explicit zero-handling.")
    if has_index:
        risks.append("Array/slice indexing detected: check non-null/non-empty bounds and index range.")
    if side_effects:
        risks.append(f"External/impure effects detected ({', '.join(side_effects)}): isolate pure decision kernel before formal verification.")

    backend_map = {
        "java": {"recommendedKind": "java-bytecode", "tool": "JBMC", "supportedNatively": True},
        "c": {"recommendedKind": "c-cbmc", "tool": "CBMC", "supportedNatively": True},
        "cpp": {"recommendedKind": "c-cbmc", "tool": "CBMC", "supportedNatively": True},
        "python": {"recommendedKind": "model", "tool": "exact / cvc5 / Carcara (model contract)", "supportedNatively": False},
        "typescript": {"recommendedKind": "model", "tool": "exact / cvc5 / Carcara (model contract)", "supportedNatively": False},
        "javascript": {"recommendedKind": "model", "tool": "exact / cvc5 / Carcara (model contract)", "supportedNatively": False},
        "rust": {"recommendedKind": "model", "tool": "exact / cvc5 / Carcara (model contract; Kani planned)", "supportedNatively": False},
    }
    rec = backend_map.get(lang, {"recommendedKind": "model", "tool": "exact / cvc5", "supportedNatively": False})

    # Generate a starter SProof v2 model template or native harness hint
    starter_model = {
        "version": 2,
        "kind": "model",
        "mode": "auto",
        "variables": {"x": {"int": [-100, 100]}, "y": {"int": [-100, 100]}},
        "assumptions": [],
        "obligations": [
            {
                "id": f"{(funcs[0]['name'] if funcs else 'spec')}-invariant",
                "claim": "always",
                "expr": ["ge", ["add", "x", "y"], -200],
            }
        ],
    }

    starter_harness: str | None = None
    if lang in ("c", "cpp") and funcs:
        fn = funcs[0]
        starter_harness = (
            "#include <assert.h>\n"
            f"{fn['returnType']} {fn['name']}({fn['params']});\n"
            "int nondet_int(void);\n"
            "void __CPROVER_assume(_Bool);\n\n"
            f"void {fn['name']}_harness(void) {{\n"
            "    // TODO: initialize nondet inputs and __CPROVER_assume(...) preconditions\n"
            "    // TODO: call candidate and assert independent expected postcondition\n"
            "    assert(1);\n"
            "}\n"
        )

    return {
        "filename": filename,
        "language": lang,
        "lineCount": len(source.splitlines()),
        "functions": funcs,
        "features": {
            "hasLoop": has_loop,
            "hasArithmetic": has_arith,
            "hasDivision": has_div,
            "hasIndexing": has_index,
            "hasBranching": has_branch,
            "sideEffects": side_effects,
        },
        "risks": risks,
        "recommendation": rec,
        "starterModel": starter_model,
        "starterHarness": starter_harness,
    }


def render_markdown(info: dict[str, Any]) -> str:
    rec = info["recommendation"]
    lines = [
        f"# Code Inspection: `{info['filename']}` ({info['language']})",
        "",
        f"- **Recommended SProof kind:** `{rec['recommendedKind']}` via **{rec['tool']}**",
        f"- **Native backend ready:** `{'yes' if rec['supportedNatively'] else 'no (use model verification + adequacy checks)'}`",
        f"- **Functions detected ({len(info['functions'])}):** "
        + (", ".join(f"`{f['name']}({f['params']}) -> {f['returnType']}`" for f in info["functions"]) or "none"),
        "",
        "## Verification Risks & Semantic Notes",
    ]
    if info["risks"]:
        for r in info["risks"]:
            lines.append(f"- {r}")
    else:
        lines.append("- No loops, overflow ops, or impure side effects detected.")
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Inspect source code in any language for SProof verification.")
    ap.add_argument("file", type=Path, help="Source file to inspect")
    ap.add_argument("--lang", default=None, help="Explicit language override (c, cpp, java, python, typescript, javascript, rust)")
    ap.add_argument("--format", choices=("markdown", "json"), default="markdown")
    args = ap.parse_args(argv)

    source = args.file.read_text("utf-8")
    lang = detect_language(args.file, args.lang)
    info = inspect_source(source, lang, filename=args.file.name)
    if args.format == "json":
        print(json.dumps(info, indent=2))
    else:
        print(render_markdown(info))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
