"""Step 4 acceptance tests: SP-11 (specification adequacy & mutants) and SP-12 (consumer mock)."""

from __future__ import annotations

import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path
from typing import Any

from examples.consumer_mock import ConsumerPolicy, EvidenceRejectedError, validate_evidence_bundle
from sproof.cli import run_check
from sproof.engine import EngineConfig
from sproof.smt import SmtConfig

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


class TestSP11AdequacyAndMutants(unittest.TestCase):
    """SP-11: Valid/invalid observations + mutant categorization preserving the denominator."""

    def test_eligibility_adequacy_and_mutant_accounting(self) -> None:
        # Approved reference R(age, eligible): eligible <=> (age >= 18)
        ref_expr = ["eq", "eligible", ["ge", "age", 18]]

        # Curated mutants of the proposed contract C(age, eligible)
        mutants: list[tuple[str, str, Any]] = [
            ("weak-under18-only", "in_scope_defective", ["or", ["ge", "age", 18], ["not", "eligible"]]),
            ("off-by-one-19", "in_scope_defective", ["eq", "eligible", ["ge", "age", 19]]),
            ("always-true", "in_scope_defective", True),
            ("equivalent-rewrite", "equivalent", ["eq", "eligible", ["not", ["lt", "age", 18]]]),
            ("nonlinear-out-of-scope", "out_of_scope", ["eq", "eligible", ["ge", ["mul", "age", "age"], 324]]),
        ]

        counts = {"killed": 0, "equivalent": 0, "out_of_scope": 0, "inconclusive": 0, "missed": 0}

        for name, category, cand_expr in mutants:
            req = {
                "version": 2,
                "kind": "model",
                "mode": "exact",
                "variables": {"age": {"int": [0, 130]}, "eligible": "bool"},
                "assumptions": [],
                "obligations": [
                    {"id": "admits-invalid", "claim": "possible", "expr": ["and", cand_expr, ["not", ref_expr]]},
                    {"id": "excludes-valid", "claim": "possible", "expr": ["and", ref_expr, ["not", cand_expr]]},
                ],
            }
            with tempfile.TemporaryDirectory() as td:
                _, resp = run_check(json.dumps(req).encode(), Path(td) / "ev")
                statuses = [r["status"] for r in resp["results"]]
                if any(s == "proven" for s in statuses):
                    counts["killed"] += 1
                elif all(s == "unsupported" for s in statuses):
                    counts["out_of_scope"] += 1
                elif any(s == "unknown" for s in statuses):
                    counts["inconclusive"] += 1
                elif category == "equivalent" and all(s == "disproven" for s in statuses):
                    counts["equivalent"] += 1
                else:
                    counts["missed"] += 1

        # Preserve denominator: sum of all categories equals total mutants
        self.assertEqual(sum(counts.values()), len(mutants))
        self.assertEqual(counts["killed"], 3)
        self.assertEqual(counts["equivalent"], 1)
        self.assertEqual(counts["out_of_scope"], 1)
        self.assertEqual(counts["missed"], 0)

    def test_independent_observations_expose_weak_contract(self) -> None:
        # Known-good observation: (age=18, eligible=true) must satisfy contract
        # Known-bad observation: (age=18, eligible=false) must be rejected by contract
        weak_contract = ["or", ["ge", "age", 18], ["not", "eligible"]]
        req = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {"age": {"int": [0, 130]}, "eligible": "bool"},
            "assumptions": [],
            "obligations": [
                {
                    "id": "known-bad-admitted",
                    "claim": "possible",
                    "expr": ["and", ["eq", "age", 18], ["eq", "eligible", False], weak_contract],
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            code, resp = run_check(json.dumps(req).encode(), Path(td) / "ev")
            self.assertEqual(code, 0)
            self.assertEqual(resp["results"][0]["status"], "proven")
            self.assertEqual(resp["results"][0]["witness"], {"age": "18", "eligible": False})


class TestSP12ConsumerMock(unittest.TestCase):
    """SP-12: Consumer mock refuses wrong subject kind, stale code, changed contract, wrong basis, bad IDs, truncated output."""

    def test_consumer_accepts_valid_and_refuses_all_invalid_bundles(self) -> None:
        req = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {"a": "bool", "b": "bool"},
            "assumptions": [],
            "obligations": [
                {"id": "and-commutes", "claim": "equivalent", "left": ["and", "a", "b"], "right": ["and", "b", "a"]}
            ],
        }
        raw = json.dumps(req).encode("utf-8")

        with tempfile.TemporaryDirectory() as td:
            ev = Path(td) / "ev"
            code, resp = run_check(raw, ev)
            self.assertEqual(code, 0)

            req_sha = resp["requestSha256"]
            claim_sha = resp["results"][0]["claimSha256"]

            # 0. Valid policy accepted
            good_policy = ConsumerPolicy(
                required_subject_kind="model",
                expected_subject_sha256=req_sha,
                expected_obligation_ids=("and-commutes",),
                expected_claim_sha256s={"and-commutes": claim_sha},
                allowed_bases=frozenset({"exact_decision"}),
            )
            accepted = validate_evidence_bundle(ev, good_policy)
            self.assertEqual(accepted["requestSha256"], req_sha)

            # 1. Refuse model proof as implementation (java-bytecode) evidence
            impl_policy = ConsumerPolicy(
                required_subject_kind="java-bytecode",
                expected_subject_sha256=req_sha,
                expected_obligation_ids=("and-commutes",),
                expected_claim_sha256s={"and-commutes": claim_sha},
                allowed_bases=frozenset({"bounded_tool", "exact_decision"}),
            )
            with self.assertRaises(EvidenceRejectedError) as ctx:
                validate_evidence_bundle(ev, impl_policy)
            self.assertIn("wrong_subject_kind", ctx.exception.reason)

            # 2. Refuse stale code / subject SHA-256
            stale_policy = ConsumerPolicy(
                required_subject_kind="model",
                expected_subject_sha256="f" * 64,
                expected_obligation_ids=("and-commutes",),
                expected_claim_sha256s={"and-commutes": claim_sha},
                allowed_bases=frozenset({"exact_decision"}),
            )
            with self.assertRaises(EvidenceRejectedError) as ctx:
                validate_evidence_bundle(ev, stale_policy)
            self.assertEqual(ctx.exception.reason, "stale_subject_sha256")

            # 3. Refuse changed contract (claimSha256 mismatch)
            changed_contract_policy = ConsumerPolicy(
                required_subject_kind="model",
                expected_subject_sha256=req_sha,
                expected_obligation_ids=("and-commutes",),
                expected_claim_sha256s={"and-commutes": "0" * 64},
                allowed_bases=frozenset({"exact_decision"}),
            )
            with self.assertRaises(EvidenceRejectedError) as ctx:
                validate_evidence_bundle(ev, changed_contract_policy)
            self.assertIn("changed_claim_digest", ctx.exception.reason)

            # 4. Refuse insufficient certificate scope (requires checked_certificate)
            cert_only_policy = ConsumerPolicy(
                required_subject_kind="model",
                expected_subject_sha256=req_sha,
                expected_obligation_ids=("and-commutes",),
                expected_claim_sha256s={"and-commutes": claim_sha},
                allowed_bases=frozenset({"checked_certificate"}),
            )
            with self.assertRaises(EvidenceRejectedError) as ctx:
                validate_evidence_bundle(ev, cert_only_policy)
            self.assertIn("insufficient_basis", ctx.exception.reason)

            # 5. Refuse mismatched obligation identity
            bad_id_policy = ConsumerPolicy(
                required_subject_kind="model",
                expected_subject_sha256=req_sha,
                expected_obligation_ids=("different-id",),
                expected_claim_sha256s={"different-id": claim_sha},
                allowed_bases=frozenset({"exact_decision"}),
            )
            with self.assertRaises(EvidenceRejectedError) as ctx:
                validate_evidence_bundle(ev, bad_id_policy)
            self.assertEqual(ctx.exception.reason, "mismatched_obligation_ids")

            # 6. Refuse truncated result.json
            ev_trunc = Path(td) / "ev_trunc"
            shutil.copytree(ev, ev_trunc)
            res_p = ev_trunc / "result.json"
            os.chmod(res_p, 0o644)
            res_p.write_bytes(res_p.read_bytes()[:-5])
            with self.assertRaises(EvidenceRejectedError) as ctx:
                validate_evidence_bundle(ev_trunc, good_policy)
            self.assertIn("truncated_result_json", ctx.exception.reason)


if __name__ == "__main__":
    unittest.main()
