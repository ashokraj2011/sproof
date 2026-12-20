"""Step 1 acceptance tests: SP-01, SP-02 (exact), SP-04, SP-09, SP-10."""

from __future__ import annotations

import hashlib
import itertools
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

from sproof.cli import run_check
from sproof.engine import EngineConfig
from sproof.evidence import SAFE_INT_MAX, sha256_bytes, sha256_file
from sproof.model import eval_expr, parse_model_request
from sproof.smt import SmtConfig

REPO_ROOT = Path(__file__).resolve().parent.parent
CONFORMANCE_PATH = REPO_ROOT / "SProof-v1.1-conformance.json"


def _independent_eval(expr: Any, env: dict[str, bool | int]) -> bool | int:
    """Completely independent evaluator for SP-01 / SP-02 verification."""
    if isinstance(expr, bool):
        return expr
    if isinstance(expr, int):
        return expr
    if isinstance(expr, str):
        return env[expr]
    op = expr[0]
    args = [_independent_eval(a, env) for a in expr[1:]]
    if op == "not":
        return not args[0]
    if op == "and":
        return all(args)
    if op == "or":
        return any(args)
    if op == "eq":
        return args[0] == args[1] and type(args[0]) is type(args[1])
    if op == "lt":
        return args[0] < args[1]
    if op == "le":
        return args[0] <= args[1]
    if op == "gt":
        return args[0] > args[1]
    if op == "ge":
        return args[0] >= args[1]
    if op == "add":
        return sum(args)
    if op == "sub":
        return args[0] - args[1]
    if op == "mul":
        return args[0] * args[1]
    if op == "ite":
        return args[1] if args[0] else args[2]
    raise ValueError(f"Unexpected op {op}")


def _decode_witness(raw_witness: dict[str, Any], variables: dict[str, Any]) -> dict[str, bool | int]:
    decoded: dict[str, bool | int] = {}
    for k, dom in variables.items():
        val = raw_witness[k]
        if dom == "bool":
            assert isinstance(val, bool)
            decoded[k] = val
        else:
            assert isinstance(val, str)
            decoded[k] = int(val)
    return decoded


def _independent_exhaustive_oracle(req: dict[str, Any]) -> tuple[str, list[str]]:
    """Brute-force enumerates every concrete assignment over small finite domains."""
    variables = req["variables"]
    var_names = sorted(variables.keys())
    domains: list[list[bool | int]] = []
    for name in var_names:
        dom = variables[name]
        if dom == "bool":
            domains.append([False, True])
        else:
            lo, hi = dom["int"]
            domains.append(list(range(lo, hi + 1)))

    admissible: list[dict[str, bool | int]] = []
    for combo in itertools.product(*domains):
        env = dict(zip(var_names, combo))
        if all(_independent_eval(a, env) is True for a in req["assumptions"]):
            admissible.append(env)

    if not admissible:
        return "unsat", ["unknown"] * len(req["obligations"])

    statuses: list[str] = []
    for ob in req["obligations"]:
        claim = ob["claim"]
        if claim == "always":
            ok = all(_independent_eval(ob["expr"], env) is True for env in admissible)
            statuses.append("proven" if ok else "disproven")
        elif claim == "possible":
            ok = any(_independent_eval(ob["expr"], env) is True for env in admissible)
            statuses.append("proven" if ok else "disproven")
        elif claim == "equivalent":
            ok = all(
                _independent_eval(ob["left"], env) == _independent_eval(ob["right"], env)
                for env in admissible
            )
            statuses.append("proven" if ok else "disproven")
    return "sat", statuses


class TestSP01Conformance(unittest.TestCase):
    """SP-01: Conformance suite runner (exact/invalid cases + SMT cases when tools present)."""

    def test_conformance_cases(self) -> None:
        suite = json.loads(CONFORMANCE_PATH.read_text("utf-8"))
        self.assertEqual(len(suite["cases"]), 33)

        available_tools: set[str] = set()
        if shutil.which("cvc5") or os.environ.get("SPROOF_CVC5_BIN"):
            available_tools.add("cvc5")
        if shutil.which("carcara") or os.environ.get("SPROOF_CARCARA_BIN"):
            available_tools.add("carcara")

        for case in suite["cases"]:
            req_tools = set(case.get("requiresTools", []))
            if not req_tools.issubset(available_tools):
                continue
            with self.subTest(case=case["id"]):
                if "rawRequest" in case:
                    raw_bytes = case["rawRequest"].encode("utf-8")
                else:
                    raw_bytes = json.dumps(case["request"]).encode("utf-8")

                with tempfile.TemporaryDirectory() as td:
                    ev_dir = Path(td) / "ev"
                    proc = subprocess.run(
                        [sys.executable, "-m", "sproof", "check", "-", "--evidence-dir", str(ev_dir)],
                        input=raw_bytes,
                        capture_output=True,
                        cwd=REPO_ROOT,
                    )
                    expect = case["expect"]
                    self.assertEqual(
                        proc.returncode,
                        expect["exitCode"],
                        f"Case {case['id']} stdout={proc.stdout.decode()} stderr={proc.stderr.decode()}",
                    )
                    self.assertTrue(proc.stdout.endswith(b"\n"))
                    resp = json.loads(proc.stdout.decode("utf-8"))
                    self.assertEqual(resp["version"], 2)

                    if expect["exitCode"] == 3:
                        self.assertEqual(resp["error"]["code"], expect["errorCode"])
                        self.assertIn("path", resp["error"])
                        self.assertIn("message", resp["error"])
                        continue

                    # Verify response shape & evidence bundle integrity
                    self.assertEqual(resp["engine"], "sproof")
                    self.assertEqual(resp["requestSha256"], sha256_bytes(raw_bytes))
                    self.assertTrue((ev_dir / "request.json").is_file())
                    self.assertTrue((ev_dir / "result.json").is_file())
                    self.assertEqual(sha256_file(ev_dir / "request.json"), resp["requestSha256"])
                    for art in resp["artifacts"]:
                        self.assertEqual(sha256_file(ev_dir / art["path"]), art["sha256"])

                    if "feasibility" in expect:
                        for k, v in expect["feasibility"].items():
                            self.assertEqual(resp["feasibility"][k], v)

                    self.assertEqual(len(resp["results"]), len(expect["results"]))
                    req_obj = case["request"]
                    for actual_r, exp_r, ob_raw in zip(
                        resp["results"], expect["results"], req_obj["obligations"]
                    ):
                        for k, v in exp_r.items():
                            self.assertEqual(actual_r[k], v)
                        # Independently validate any returned witness
                        if "witness" in actual_r:
                            env = _decode_witness(actual_r["witness"], req_obj["variables"])
                            for a in req_obj["assumptions"]:
                                self.assertIs(_independent_eval(a, env), True)
                            if ob_raw["claim"] == "always":
                                self.assertIs(_independent_eval(ob_raw["expr"], env), False)
                            elif ob_raw["claim"] == "possible":
                                self.assertIs(_independent_eval(ob_raw["expr"], env), True)
                            elif ob_raw["claim"] == "equivalent":
                                self.assertNotEqual(
                                    _independent_eval(ob_raw["left"], env),
                                    _independent_eval(ob_raw["right"], env),
                                )


class TestSP02ExactOracle(unittest.TestCase):
    """SP-02 (exact): Compare exact partition against independent exhaustive enumeration."""

    def test_randomized_small_domains(self) -> None:
        rng = random.Random(20261220)
        ops_cmp = ["eq", "lt", "le", "gt", "ge"]

        def gen_atom(int_vars: list[str], bool_vars: list[str]) -> Any:
            choice = rng.randrange(4)
            if choice == 0 and bool_vars:
                return rng.choice(bool_vars)
            if choice == 1:
                return rng.choice([True, False])
            v = rng.choice(int_vars)
            k = rng.randint(-5, 6)
            op = rng.choice(ops_cmp)
            return [op, v, k] if rng.random() < 0.7 else [op, k, v]

        def gen_expr(int_vars: list[str], bool_vars: list[str], depth: int) -> Any:
            if depth == 0:
                return gen_atom(int_vars, bool_vars)
            kind = rng.choice(["not", "and", "or", "eq", "ite", "atom"])
            if kind == "atom":
                return gen_atom(int_vars, bool_vars)
            if kind == "not":
                return ["not", gen_expr(int_vars, bool_vars, depth - 1)]
            if kind in ("and", "or"):
                return [kind, gen_expr(int_vars, bool_vars, depth - 1), gen_expr(int_vars, bool_vars, depth - 1)]
            if kind == "eq":
                return ["eq", gen_expr(int_vars, bool_vars, depth - 1), gen_expr(int_vars, bool_vars, depth - 1)]
            return [
                "ite",
                gen_expr(int_vars, bool_vars, depth - 1),
                gen_expr(int_vars, bool_vars, depth - 1),
                gen_expr(int_vars, bool_vars, depth - 1),
            ]

        for trial in range(40):
            variables = {
                "b0": "bool",
                "b1": "bool",
                "x": {"int": [-3, 3]},
                "y": {"int": [-2, 4]},
            }
            assumptions = [gen_expr(["x", "y"], ["b0", "b1"], 1) for _ in range(rng.randint(0, 2))]
            obligations = [
                {"id": "ob-always", "claim": "always", "expr": gen_expr(["x", "y"], ["b0", "b1"], 2)},
                {"id": "ob-possible", "claim": "possible", "expr": gen_expr(["x", "y"], ["b0", "b1"], 2)},
                {
                    "id": "ob-equiv",
                    "claim": "equivalent",
                    "left": gen_expr(["x", "y"], ["b0", "b1"], 1),
                    "right": gen_expr(["x", "y"], ["b0", "b1"], 1),
                },
            ]
            req = {
                "version": 2,
                "kind": "model",
                "mode": "exact",
                "variables": variables,
                "assumptions": assumptions,
                "obligations": obligations,
            }
            exp_feas, exp_statuses = _independent_exhaustive_oracle(req)
            raw = json.dumps(req).encode("utf-8")
            with tempfile.TemporaryDirectory() as td:
                _, resp = run_check(raw, Path(td) / "ev")
                self.assertEqual(resp["feasibility"]["status"], exp_feas, f"trial={trial}")
                actual_statuses = [r["status"] for r in resp["results"]]
                self.assertEqual(actual_statuses, exp_statuses, f"trial={trial}")


class TestSP04AdequacyAndVacuity(unittest.TestCase):
    """SP-04: Infeasible assumptions, impossible guard exposed by possible, over-constrained pre / weak post."""

    def test_impossible_guard_exposed_by_companion_possible(self) -> None:
        req = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {"x": {"int": [0, 10]}},
            "assumptions": [],
            "obligations": [
                # Guard: x < 3 and x > 5 (impossible) -> implication holds vacuously
                {
                    "id": "vacuous-implication",
                    "claim": "always",
                    "expr": ["or", ["not", ["and", ["lt", "x", 3], ["gt", "x", 5]]], ["eq", "x", 99]],
                },
                # Companion reachability exposes that guard is impossible
                {
                    "id": "guard-reachable",
                    "claim": "possible",
                    "expr": ["and", ["lt", "x", 3], ["gt", "x", 5]],
                },
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            exit_code, resp = run_check(json.dumps(req).encode("utf-8"), Path(td) / "ev")
            self.assertEqual(exit_code, 1)
            self.assertEqual(resp["results"][0]["status"], "proven")
            self.assertEqual(resp["results"][1]["status"], "disproven")

    def test_over_constrained_precondition_and_weak_postcondition(self) -> None:
        # Intended input: age in [18, 65]. Proposed precondition: age >= 21 (excludes 18..20).
        req = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {"age": {"int": [0, 130]}},
            "assumptions": [],
            "obligations": [
                {
                    "id": "overconstrained-pre",
                    "claim": "possible",
                    "expr": ["and", ["and", ["ge", "age", 18], ["le", "age", 65]], ["not", ["ge", "age", 21]]],
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            exit_code, resp = run_check(json.dumps(req).encode("utf-8"), Path(td) / "ev")
            self.assertEqual(exit_code, 0)
            self.assertEqual(resp["results"][0]["status"], "proven")
            self.assertEqual(resp["results"][0]["witness"], {"age": "18"})


class TestSP09ResourceAndSecurity(unittest.TestCase):
    """SP-09: Resource limits, JSON safety, cell/work budgets, evidence directory isolation."""

    def _run_raw(self, raw: bytes) -> tuple[int, dict[str, Any]]:
        with tempfile.TemporaryDirectory() as td:
            ev = Path(td) / "ev"
            proc = subprocess.run(
                [sys.executable, "-m", "sproof", "check", "-", "--evidence-dir", str(ev)],
                input=raw,
                capture_output=True,
                cwd=REPO_ROOT,
            )
            return proc.returncode, json.loads(proc.stdout.decode("utf-8"))

    def test_oversized_request_rejected(self) -> None:
        raw = b" " * (1024 * 1024 + 10)
        code, resp = self._run_raw(raw)
        self.assertEqual(code, 3)
        self.assertEqual(resp["error"]["code"], "limit")

    def test_deep_json_rejected(self) -> None:
        raw = (b"[" * 130) + (b"]" * 130)
        code, resp = self._run_raw(raw)
        self.assertEqual(code, 3)
        self.assertEqual(resp["error"]["code"], "limit")

    def test_deep_expression_rejected(self) -> None:
        expr: Any = "a"
        for _ in range(50):
            expr = ["not", expr]
        req = {
            "version": 2,
            "kind": "model",
            "variables": {"a": "bool"},
            "assumptions": [],
            "obligations": [{"id": "deep", "claim": "always", "expr": expr}],
        }
        code, resp = self._run_raw(json.dumps(req).encode("utf-8"))
        self.assertEqual(code, 3)
        self.assertEqual(resp["error"]["code"], "limit")

    def test_trailing_bytes_and_invalid_utf8(self) -> None:
        base = json.dumps({
            "version": 2,
            "kind": "model",
            "variables": {},
            "assumptions": [],
            "obligations": [{"id": "a", "claim": "always", "expr": True}],
        }).encode("utf-8")
        code, resp = self._run_raw(base + b" trailing")
        self.assertEqual(code, 3)
        self.assertEqual(resp["error"]["code"], "json")

        code2, resp2 = self._run_raw(b"\xff\xfe{}")
        self.assertEqual(code2, 3)
        self.assertEqual(resp2["error"]["code"], "json")

    def test_huge_integer_rejected(self) -> None:
        raw = json.dumps({
            "version": 2,
            "kind": "model",
            "variables": {"x": {"int": [0, SAFE_INT_MAX + 1]}},
            "assumptions": [],
            "obligations": [{"id": "a", "claim": "always", "expr": True}],
        }).encode("utf-8")
        code, resp = self._run_raw(raw)
        self.assertEqual(code, 3)
        self.assertEqual(resp["error"]["code"], "domain")

    def test_cell_limit_and_shared_work_budget(self) -> None:
        # 17 booleans -> 2^17 = 131,072 > 65,536 planned cells
        vars_dict = {f"b{i:02d}": "bool" for i in range(17)}
        expr = ["and", *[f"b{i:02d}" for i in range(17)]]
        req = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": vars_dict,
            "assumptions": [],
            "obligations": [{"id": "too-many-cells", "claim": "possible", "expr": expr}],
        }
        with tempfile.TemporaryDirectory() as td:
            code, resp = run_check(json.dumps(req).encode("utf-8"), Path(td) / "ev")
            self.assertEqual(code, 2)
            r0 = resp["results"][0]
            self.assertEqual(r0["status"], "unknown")
            self.assertEqual(r0["reason"], "cell_limit")
            self.assertEqual(r0["details"]["completion"], "skipped")
            self.assertEqual(r0["details"]["visitedCells"], 0)

        # Shared aggregate work budget across multiple obligations
        req2 = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {"a": "bool", "b": "bool", "c": "bool"},
            "assumptions": [],
            "obligations": [
                {"id": "ob1", "claim": "always", "expr": ["or", "a", ["not", "a"]]},
                {"id": "ob2", "claim": "always", "expr": ["or", "b", ["not", "b"]]},
                {"id": "ob3", "claim": "always", "expr": ["or", "c", ["not", "c"]]},
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            cfg = EngineConfig(exact_max_aggregate_work=40)
            code, resp = run_check(json.dumps(req2).encode("utf-8"), Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            reasons = [r.get("reason") for r in resp["results"]]
            self.assertIn("not_run_budget", reasons)

    def test_non_empty_evidence_dir_rejected(self) -> None:
        raw = json.dumps({
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {},
            "assumptions": [],
            "obligations": [{"id": "a", "claim": "always", "expr": True}],
        }).encode("utf-8")
        with tempfile.TemporaryDirectory() as td:
            ev = Path(td) / "ev"
            ev.mkdir()
            (ev / "existing.txt").write_text("occupied")
            proc = subprocess.run(
                [sys.executable, "-m", "sproof", "check", "-", "--evidence-dir", str(ev)],
                input=raw,
                capture_output=True,
                cwd=REPO_ROOT,
            )
            self.assertEqual(proc.returncode, 3)
            resp = json.loads(proc.stdout.decode("utf-8"))
            self.assertEqual(resp["error"]["code"], "path")


class TestSP10OfflineAndDeterminism(unittest.TestCase):
    """SP-10: Exact mode offline in empty dir without tool binaries, deterministic semantic output."""

    def test_offline_empty_path_and_determinism(self) -> None:
        req = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {"age": {"int": [0, 130]}, "allowed": "bool"},
            "assumptions": [["ge", "age", 0]],
            "obligations": [
                {"id": "adult", "claim": "always", "expr": ["or", ["not", ["lt", "age", 18]], ["not", "allowed"]]},
                {"id": "minor-exists", "claim": "possible", "expr": ["lt", "age", 18]},
            ],
        }
        raw = json.dumps(req).encode("utf-8")
        env = {"PATH": "", "PYTHONPATH": str(REPO_ROOT)}

        outputs: list[bytes] = []
        with tempfile.TemporaryDirectory() as td:
            work_empty = Path(td) / "empty_cwd"
            work_empty.mkdir()
            for i in range(2):
                ev = Path(td) / f"ev-{i}"
                proc = subprocess.run(
                    [sys.executable, "-m", "sproof", "check", "-", "--evidence-dir", str(ev)],
                    input=raw,
                    capture_output=True,
                    cwd=work_empty,
                    env=env,
                )
                self.assertEqual(proc.returncode, 1)
                outputs.append(proc.stdout)
                resp = json.loads(proc.stdout.decode("utf-8"))
                self.assertEqual(resp["toolchain"], [])

        # Repeated exact checks produce byte-identical output
        self.assertEqual(outputs[0], outputs[1])


if __name__ == "__main__":
    unittest.main()
