"""Example SFlow / CI consumer evidence validator implementing §14 validation rules (SP-12)."""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from sproof.evidence import sha256_file


@dataclass(frozen=True)
class ConsumerPolicy:
    required_subject_kind: str  # "model" or "java-bytecode"
    expected_subject_sha256: str
    expected_obligation_ids: tuple[str, ...]
    expected_claim_sha256s: dict[str, str]
    allowed_bases: frozenset[str]
    expected_harness_sha256: str | None = None


class EvidenceRejectedError(Exception):
    """Raised when a consumer refuses SProof evidence."""

    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


def validate_evidence_bundle(evidence_dir: Path, policy: ConsumerPolicy) -> dict[str, Any]:
    """Strictly validate an SProof evidence bundle against caller policy (§14)."""
    result_path = evidence_dir / "result.json"
    if not result_path.is_file():
        raise EvidenceRejectedError("missing_result_json")

    try:
        raw_text = result_path.read_text("utf-8")
        if not raw_text.endswith("\n"):
            raise EvidenceRejectedError("truncated_result_json")
        report = json.loads(raw_text)
    except EvidenceRejectedError:
        raise
    except Exception as exc:
        raise EvidenceRejectedError(f"malformed_result_json:{exc}") from exc

    if report.get("version") != 2 or report.get("engine") != "sproof":
        raise EvidenceRejectedError("invalid_engine_or_version")

    # Verify all indexed artifacts exist and match recorded SHA-256 digests
    artifacts = report.get("artifacts")
    if not isinstance(artifacts, list) or not artifacts:
        raise EvidenceRejectedError("missing_artifacts")
    req_seen = False
    for art in artifacts:
        p = evidence_dir / art["path"]
        if not p.is_file():
            raise EvidenceRejectedError(f"missing_artifact:{art['path']}")
        if sha256_file(p) != art["sha256"]:
            raise EvidenceRejectedError(f"artifact_digest_mismatch:{art['path']}")
        if art["path"] == "request.json":
            req_seen = True
            if art["sha256"] != report.get("requestSha256"):
                raise EvidenceRejectedError("request_digest_mismatch")
    if not req_seen:
        raise EvidenceRejectedError("missing_request_artifact")

    # Subject kind & candidate identity binding
    subject = report.get("subject", {})
    if subject.get("kind") != policy.required_subject_kind:
        raise EvidenceRejectedError(
            f"wrong_subject_kind:expected={policy.required_subject_kind},got={subject.get('kind')}"
        )
    if subject.get("sha256") != policy.expected_subject_sha256:
        raise EvidenceRejectedError("stale_subject_sha256")

    # Harness binding for native verification
    if policy.expected_harness_sha256 is not None:
        manifest = report.get("manifest", {})
        if manifest.get("harnessSha256") != policy.expected_harness_sha256:
            raise EvidenceRejectedError("changed_harness_contract")

    # Obligation order, identity, claimSha256, status, and basis
    results = report.get("results")
    if not isinstance(results, list):
        raise EvidenceRejectedError("missing_results")
    actual_ids = tuple(r.get("id") for r in results)
    if actual_ids != policy.expected_obligation_ids:
        raise EvidenceRejectedError("mismatched_obligation_ids")

    for r in results:
        ob_id = r["id"]
        if r.get("claimSha256") != policy.expected_claim_sha256s.get(ob_id):
            raise EvidenceRejectedError(f"changed_claim_digest:{ob_id}")
        if r.get("status") != "proven":
            raise EvidenceRejectedError(f"obligation_not_proven:{ob_id}:{r.get('status')}")
        if r.get("basis") not in policy.allowed_bases:
            raise EvidenceRejectedError(f"insufficient_basis:{ob_id}:{r.get('basis')}")

    return report
