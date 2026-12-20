"""Tests for the standalone companion Java inspector & harness scaffolder (tools/inspect_java.py)."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
JAVA_EXAMPLES = REPO_ROOT / "examples" / "java"


class TestInspectJavaTool(unittest.TestCase):
    def test_inspect_and_scaffold_group_evaluator_and_overflow(self) -> None:
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            cls = td / "cls"
            cls.mkdir()
            jar = td / "candidate.jar"
            subprocess.run(
                [
                    "javac",
                    "--release",
                    "8",
                    "-d",
                    str(cls),
                    str(JAVA_EXAMPLES / "ccre_good/pilot/GroupEvaluator.java"),
                    str(JAVA_EXAMPLES / "index_kernel/pilot/BoundedIndex.java"),
                ],
                check=True,
                capture_output=True,
            )
            subprocess.run(["jar", "cf", str(jar), "-C", str(cls), "."], check=True, capture_output=True)

            # 1. Inspect GroupEvaluator.groupMatch (detects loop, array ops, early returns) + scaffold
            scaf = td / "scaffold"
            p1 = subprocess.run(
                [
                    sys.executable,
                    str(REPO_ROOT / "tools/inspect_java.py"),
                    str(jar),
                    "pilot.GroupEvaluator",
                    "groupMatch",
                    "--source",
                    str(JAVA_EXAMPLES / "ccre_good/pilot/GroupEvaluator.java"),
                    "--format",
                    "json",
                    "--scaffold-dir",
                    str(scaf),
                ],
                capture_output=True,
                text=True,
                check=True,
            )
            data1 = json.loads(p1.stdout)
            self.assertTrue(data1["sproofBytecodeSubsetOk"])
            self.assertTrue(data1["method"]["hasLoop"])
            self.assertGreater(len(data1["method"]["arrayOps"]), 0)
            self.assertGreaterEqual(data1["method"]["returnCount"], 2)
            self.assertTrue((scaf / "pilot/GroupEvaluator_groupMatch_Harness.java").is_file())
            self.assertTrue((scaf / "review-summary.md").is_file())
            self.assertTrue((scaf / "request.template.json").is_file())

            # 2. Inspect BoundedIndex.faultyGreaterThan (detects signed integer subtraction overflow op)
            p2 = subprocess.run(
                [
                    sys.executable,
                    str(REPO_ROOT / "tools/inspect_java.py"),
                    str(jar),
                    "pilot.BoundedIndex",
                    "faultyGreaterThan",
                    "--format",
                    "json",
                ],
                capture_output=True,
                text=True,
                check=True,
            )
            data2 = json.loads(p2.stdout)
            self.assertTrue(any("isub" in op for op in data2["method"]["overflowOps"]))


if __name__ == "__main__":
    unittest.main()
