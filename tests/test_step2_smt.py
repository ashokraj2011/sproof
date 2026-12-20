"""Step 2 acceptance tests: SP-02 (symbolic), SP-03, SP-05, SP-06."""

from __future__ import annotations

import json
import os
import shutil
import stat
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

from sproof.cli import run_check
from sproof.engine import EngineConfig
from sproof.evidence import SAFE_INT_MAX, InternalIntegrityError
from sproof.smt import SmtConfig, verify_alethe_certificate

REPO_ROOT = Path(__file__).resolve().parent.parent


def _find_cvc5() -> Path | None:
    env = os.environ.get("SPROOF_CVC5_BIN")
    if env and Path(env).is_file():
        return Path(env)
    local = REPO_ROOT / ".toolchain/cvc5/cvc5-macOS-arm64-static/bin/cvc5"
    if local.is_file():
        return local
    found = shutil.which("cvc5")
    return Path(found) if found else None


def _find_carcara() -> Path | None:
    env = os.environ.get("SPROOF_CARCARA_BIN")
    if env and Path(env).is_file():
        return Path(env)
    cargo_bin = Path.home() / ".cargo/bin/carcara"
    if cargo_bin.is_file():
        return cargo_bin
    found = shutil.which("carcara")
    return Path(found) if found else None


def _write_fake_script(directory: Path, name: str, body: str) -> Path:
    script = directory / name
    script.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
    script.chmod(script.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return script


class TestSP02SymbolicAgreement(unittest.TestCase):
    """SP-02 (symbolic): Exact and SMT modes must agree on mathematical results."""

    def test_exact_vs_smt_agreement(self) -> None:
        cvc5 = _find_cvc5()
        if cvc5 is None:
            self.skipTest("cvc5 not installed")
        cfg = EngineConfig(smt=SmtConfig(cvc5_path=cvc5))

        cases = [
            {
                "variables": {"a": "bool", "x": {"int": [-5, 5]}},
                "assumptions": [["ge", "x", -2]],
                "obligations": [
                    {"id": "ob1", "claim": "always", "expr": ["or", ["not", "a"], ["ge", "x", -2]]},
                    {"id": "ob2", "claim": "possible", "expr": ["and", "a", ["eq", "x", 5]]},
                    {"id": "ob3", "claim": "possible", "expr": ["lt", "x", -3]},
                    {"id": "ob4", "claim": "equivalent", "left": ["lt", "x", 0], "right": ["le", "x", -1]},
                ],
            },
            {
                "variables": {"p": "bool", "q": "bool", "r": {"int": [0, 3]}},
                "assumptions": [["lt", "r", 1], ["gt", "r", 2]],  # infeasible
                "obligations": [
                    {"id": "vac1", "claim": "always", "expr": False},
                    {"id": "vac2", "claim": "possible", "expr": True},
                ],
            },
        ]
        for idx, base in enumerate(cases):
            req_exact = {"version": 2, "kind": "model", "mode": "exact", **base}
            req_smt = {"version": 2, "kind": "model", "mode": "smt", **base}
            with tempfile.TemporaryDirectory() as td:
                code_e, resp_e = run_check(json.dumps(req_exact).encode(), Path(td) / "ev-e", engine_config=cfg)
                code_s, resp_s = run_check(json.dumps(req_smt).encode(), Path(td) / "ev-s", engine_config=cfg)
                self.assertEqual(code_e, code_s, f"case={idx}")
                self.assertEqual(resp_e["feasibility"]["status"], resp_s["feasibility"]["status"])
                self.assertEqual(
                    [r["status"] for r in resp_e["results"]],
                    [r["status"] for r in resp_s["results"]],
                )


class TestSP03LinearArithmeticAndWitnesses(unittest.TestCase):
    """SP-03: Relational arithmetic, int equivalence, ite, huge witnesses, nonlinear isolation."""

    def test_huge_witness_beyond_safe_int(self) -> None:
        cvc5 = _find_cvc5()
        if cvc5 is None:
            self.skipTest("cvc5 not installed")
        cfg = EngineConfig(smt=SmtConfig(cvc5_path=cvc5))
        req = {
            "version": 2,
            "kind": "model",
            "mode": "smt",
            "variables": {"x": "int", "y": "int"},
            "assumptions": [["eq", "y", ["add", "x", 1]]],
            "obligations": [
                {
                    "id": "beyond-safe",
                    "claim": "possible",
                    "expr": ["gt", "y", ["mul", 1000, SAFE_INT_MAX]],
                },
                {
                    "id": "rel-law",
                    "claim": "equivalent",
                    "left": ["gt", "y", "x"],
                    "right": True,
                },
                {
                    "id": "nl-unsupported",
                    "claim": "possible",
                    "expr": ["eq", ["mul", "x", "y"], 42],
                },
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            code, resp = run_check(json.dumps(req).encode(), Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            r0, r1, r2 = resp["results"]
            self.assertEqual(r0["status"], "proven")
            self.assertEqual(r0["basis"], "validated_witness")
            self.assertIsInstance(r0["witness"]["y"], str)
            self.assertGreater(int(r0["witness"]["y"]), 1000 * SAFE_INT_MAX)
            self.assertEqual(r1["status"], "proven")
            self.assertEqual(r2["status"], "unsupported")
            self.assertEqual(r2["reason"], "nonlinear")
            self.assertTrue(any(t["name"] == "cvc5" for t in resp["toolchain"]))


class TestSP05CertificateChecking(unittest.TestCase):
    """SP-05: Certified SMT UNSAT + negative controls (corrupt proof/query, missing, holey, timeout)."""

    def test_valid_certificate_and_corrupted_proof_or_query(self) -> None:
        cvc5 = _find_cvc5()
        carcara = _find_carcara()
        if cvc5 is None or carcara is None:
            self.skipTest("cvc5 and carcara required")
        cfg = EngineConfig(smt=SmtConfig(cvc5_path=cvc5, carcara_path=carcara))

        # Nontrivial linear arithmetic UNSAT goal
        req = {
            "version": 2,
            "kind": "model",
            "mode": "certified-smt",
            "variables": {"x": "int", "y": "int"},
            "assumptions": [["ge", "x", 10], ["ge", "y", 5]],
            "obligations": [
                {
                    "id": "linear-sum-bound",
                    "claim": "always",
                    "expr": ["ge", ["add", "x", "y"], 15],
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            ev = Path(td) / "ev"
            code, resp = run_check(json.dumps(req).encode(), ev, engine_config=cfg)
            self.assertEqual(code, 0, resp)
            r0 = resp["results"][0]
            self.assertEqual(r0["status"], "proven")
            self.assertEqual(r0["basis"], "checked_certificate")
            self.assertTrue(any(t["name"] == "carcara" for t in resp["toolchain"]))

            # Extract retained query and proof, then deliberately alter each and confirm rejection
            query_art = next(a for a in r0["artifacts"] if a["path"].endswith(".smt2"))
            proof_art = next(a for a in r0["artifacts"] if a["path"].endswith(".alethe"))
            q_orig = (ev / query_art["path"]).read_bytes()
            p_orig = (ev / proof_art["path"]).read_bytes()

            tamper_dir = Path(td) / "tamper"
            tamper_dir.mkdir()
            # 1. Altered proof
            bad_proof = tamper_dir / "bad.alethe"
            good_query = tamper_dir / "good.smt2"
            bad_proof.write_bytes(p_orig + b"(step bad (cl) :rule false)\n")
            good_query.write_bytes(q_orig)
            from sproof.evidence import sha256_bytes
            ok1, status1, _ = verify_alethe_certificate(
                carcara_path=carcara,
                proof_path=bad_proof,
                query_path=good_query,
                expected_proof_sha256=sha256_bytes(bad_proof.read_bytes()),
                expected_query_sha256=sha256_bytes(q_orig),
                timeout_s=5.0,
                cwd=tamper_dir,
            )
            self.assertFalse(ok1, f"Corrupted proof unexpectedly accepted: {status1}")

            # 2. Altered query
            good_proof = tamper_dir / "good.alethe"
            bad_query = tamper_dir / "bad.smt2"
            good_proof.write_bytes(p_orig)
            bad_query.write_bytes(q_orig.replace(b"(>= v0 10)", b"(>= v0 9)"))
            ok2, status2, _ = verify_alethe_certificate(
                carcara_path=carcara,
                proof_path=good_proof,
                query_path=bad_query,
                expected_proof_sha256=sha256_bytes(p_orig),
                expected_query_sha256=sha256_bytes(bad_query.read_bytes()),
                timeout_s=5.0,
                cwd=tamper_dir,
            )
            self.assertFalse(ok2, f"Altered query unexpectedly accepted: {status2}")

    def test_missing_checker_holey_and_timeout_never_earn_credit(self) -> None:
        cvc5 = _find_cvc5()
        if cvc5 is None:
            self.skipTest("cvc5 not installed")
        req = {
            "version": 2,
            "kind": "model",
            "mode": "certified-smt",
            "variables": {"a": "int", "b": "int"},
            "assumptions": [],
            "obligations": [
                {
                    "id": "rewrite",
                    "claim": "equivalent",
                    "left": ["gt", "a", "b"],
                    "right": ["gt", ["sub", "a", "b"], 0],
                }
            ],
        }
        raw = json.dumps(req).encode()

        # 1. Missing checker -> unknown/certificate_unverified
        with tempfile.TemporaryDirectory() as td:
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=cvc5, carcara_path=None))
            code, resp = run_check(raw, Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            self.assertEqual(resp["results"][0]["status"], "unknown")
            self.assertEqual(resp["results"][0]["reason"], "certificate_unverified")

        # 2. Holey output from checker -> unknown/certificate_unverified
        with tempfile.TemporaryDirectory() as td:
            fake_holey = _write_fake_script(Path(td), "carcara-holey", 'echo "holey"\nexit 0')
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=cvc5, carcara_path=fake_holey))
            code, resp = run_check(raw, Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            self.assertEqual(resp["results"][0]["status"], "unknown")
            self.assertEqual(resp["results"][0]["reason"], "certificate_unverified")
            self.assertEqual(resp["results"][0]["details"]["checkStatus"], "holey")

        # 3. Checker timeout -> unknown/certificate_unverified
        with tempfile.TemporaryDirectory() as td:
            fake_slow = _write_fake_script(Path(td), "carcara-slow", "sleep 5\necho valid")
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=cvc5, carcara_path=fake_slow, timeout_per_invocation_s=0.3))
            code, resp = run_check(raw, Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            self.assertEqual(resp["results"][0]["status"], "unknown")
            self.assertEqual(resp["results"][0]["reason"], "certificate_unverified")
            self.assertEqual(resp["results"][0]["details"]["checkStatus"], "timeout")


class TestSP06SolverFailureControls(unittest.TestCase):
    """SP-06: Model corruption -> exit 4; unknown/malformed/truncated/missing/budget -> unknown."""

    def _base_req(self) -> bytes:
        return json.dumps({
            "version": 2,
            "kind": "model",
            "mode": "smt",
            "variables": {"x": {"int": [0, 10]}},
            "assumptions": [],
            "obligations": [
                {"id": "ob1", "claim": "possible", "expr": ["eq", "x", 5]},
            ],
        }).encode()

    def test_corrupted_model_replay_raises_integrity_error(self) -> None:
        # Solver lies and says x = 999 (violating [0, 10] and x == 5)
        with tempfile.TemporaryDirectory() as td:
            fake_liar = _write_fake_script(
                Path(td),
                "cvc5-liar",
                'printf "sat\\n((define-fun v0 () Int 999))\\n"',
            )
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=fake_liar))
            with self.assertRaises(InternalIntegrityError):
                run_check(self._base_req(), Path(td) / "ev", engine_config=cfg)

    def test_solver_unknown_malformed_truncated_missing(self) -> None:
        raw = self._base_req()

        # 1. Missing solver
        with tempfile.TemporaryDirectory() as td:
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=None))
            code, resp = run_check(raw, Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            self.assertEqual(resp["feasibility"]["reason"], "missing_tool")
            self.assertEqual(resp["results"][0]["reason"], "assumptions_unknown")

        # 2. Solver returns unknown on obligation (feasibility succeeds via exact or fake)
        with tempfile.TemporaryDirectory() as td:
            # First invocation (feasibility) returns valid sat, second returns unknown
            counter = Path(td) / "cnt"
            fake_unk = _write_fake_script(
                Path(td),
                "cvc5-unk",
                f'if [ ! -f "{counter}" ]; then touch "{counter}"; printf "sat\\n((define-fun v0 () Int 0))\\n"; else echo "unknown"; fi',
            )
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=fake_unk))
            code, resp = run_check(raw, Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            self.assertEqual(resp["feasibility"]["status"], "sat")
            self.assertEqual(resp["results"][0]["status"], "unknown")
            self.assertEqual(resp["results"][0]["reason"], "solver_unknown")

        # 3. Malformed / truncated output
        with tempfile.TemporaryDirectory() as td:
            counter = Path(td) / "cnt"
            fake_trunc = _write_fake_script(
                Path(td),
                "cvc5-trunc",
                f'if [ ! -f "{counter}" ]; then touch "{counter}"; printf "sat\\n((define-fun v0 () Int 0))\\n"; else printf "sat\\n((define-fun v0 () Int"; fi',
            )
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=fake_trunc))
            code, resp = run_check(raw, Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            self.assertEqual(resp["results"][0]["status"], "unknown")
            self.assertEqual(resp["results"][0]["reason"], "malformed_output")

    def test_sibling_cannot_upgrade_unknown_and_budget_skipped(self) -> None:
        req = json.dumps({
            "version": 2,
            "kind": "model",
            "mode": "smt",
            "variables": {"x": {"int": [0, 10]}},
            "assumptions": [],
            "obligations": [
                {"id": "ob-timeout", "claim": "possible", "expr": ["eq", "x", 5]},
                {"id": "ob-after-budget", "claim": "possible", "expr": ["eq", "x", 6]},
            ],
        }).encode()
        with tempfile.TemporaryDirectory() as td:
            counter = Path(td) / "cnt"
            fake_budget = _write_fake_script(
                Path(td),
                "cvc5-budget",
                f'if [ ! -f "{counter}" ]; then touch "{counter}"; printf "sat\\n((define-fun v0 () Int 0))\\n"; else sleep 2; fi',
            )
            cfg = EngineConfig(smt=SmtConfig(cvc5_path=fake_budget, timeout_per_invocation_s=0.5, timeout_aggregate_s=0.45))
            code, resp = run_check(req, Path(td) / "ev", engine_config=cfg)
            self.assertEqual(code, 2)
            self.assertEqual(resp["results"][0]["status"], "unknown")
            self.assertEqual(resp["results"][0]["reason"], "timeout")
            self.assertEqual(resp["results"][1]["status"], "unknown")
            self.assertEqual(resp["results"][1]["reason"], "not_run_budget")


if __name__ == "__main__":
    unittest.main()
