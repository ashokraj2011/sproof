"""Step 3 acceptance tests: SP-07 (CCRE Java pilot) and SP-08 (unrelated kernel + security controls)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import unittest
import zipfile
from pathlib import Path
from typing import Any

from sproof.cli import run_check
from sproof.evidence import RequestError, sha256_file
from sproof.java import JavaConfig

REPO_ROOT = Path(__file__).resolve().parent.parent
JAVA_EXAMPLES = REPO_ROOT / "examples" / "java"


def _find_jbmc() -> Path | None:
    env = os.environ.get("SPROOF_JBMC_BIN")
    if env and Path(env).is_file():
        return Path(env)
    found = shutil.which("jbmc")
    return Path(found) if found else None


def _find_models(jbmc: Path) -> list[Path]:
    resolved = jbmc.resolve()
    cands = [
        resolved.parent.parent / "libexec" / "lib" / "core-models.jar",
        resolved.parent.parent / "libexec" / "lib" / "cprover-api.jar",
    ]
    return [p for p in cands if p.is_file()]


def _compile_jar(sources: list[Path], out_jar: Path, classpath: list[Path] | None = None) -> None:
    with tempfile.TemporaryDirectory() as cls_td:
        cmd = ["javac", "--release", "8", "-d", cls_td]
        if classpath:
            cmd.extend(["-cp", os.pathsep.join(str(p) for p in classpath)])
        cmd.extend(str(s) for s in sources)
        subprocess.run(cmd, check=True, capture_output=True)
        subprocess.run(["jar", "cf", str(out_jar), "-C", cls_td, "."], check=True, capture_output=True)


class TestSP07CCREJavaPilot(unittest.TestCase):
    """SP-07: Correct, defective, unreachable, insufficient-unwind CCRE Java controls + JVM replay."""

    def setUp(self) -> None:
        self.jbmc = _find_jbmc()
        if self.jbmc is None:
            self.skipTest("jbmc not installed")
        self.models = _find_models(self.jbmc)
        if not self.models:
            self.skipTest("jbmc model libraries not found")
        self.java_cfg = JavaConfig(jbmc_path=self.jbmc, models_classpath=tuple(self.models))

    def _build_ccre_jars(self, td: Path) -> dict[str, Path]:
        good_jar = td / "candidate_good.jar"
        bad_jar = td / "candidate_bad.jar"
        harness_jar = td / "harness.jar"
        unreach_jar = td / "harness_unreach.jar"

        _compile_jar([JAVA_EXAMPLES / "ccre_good/pilot/GroupEvaluator.java"], good_jar)
        _compile_jar([JAVA_EXAMPLES / "ccre_bad/pilot/GroupEvaluator.java"], bad_jar)
        _compile_jar(
            [JAVA_EXAMPLES / "ccre_harness/pilot/GroupHarness.java"],
            harness_jar,
            classpath=[good_jar, *self.models],
        )
        _compile_jar(
            [JAVA_EXAMPLES / "ccre_unreachable_harness/pilot/GroupHarness.java"],
            unreach_jar,
            classpath=[good_jar, *self.models],
        )
        return {
            "good": good_jar,
            "bad": bad_jar,
            "harness": harness_jar,
            "unreach": unreach_jar,
        }

    def _make_req(self, cand: Path, harn: Path, unwind: int = 12) -> bytes:
        return json.dumps({
            "version": 2,
            "kind": "java-bytecode",
            "candidate": {"path": cand.name, "sha256": sha256_file(cand)},
            "harness": {"path": harn.name, "sha256": sha256_file(harn)},
            "entryClass": "pilot.GroupHarness",
            "unwind": unwind,
            "obligation": {
                "id": "group-match",
                "assertionId": "java::pilot.GroupHarness.main:([Ljava/lang/String;)V.assertion.1",
                "domainNote": "Equal non-null Boolean arrays of lengths zero through eight",
            },
        }).encode("utf-8")

    def test_ccre_correct_defective_unreachable_unwind_and_jvm_replay(self) -> None:
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            jars = self._build_ccre_jars(td)

            # 1. Correct candidate -> proven with reachability
            req_good = td / "req_good.json"
            req_good.write_bytes(self._make_req(jars["good"], jars["harness"], unwind=12))
            code, resp = run_check(
                req_good.read_bytes(),
                td / "ev_good",
                input_path=req_good,
                java_config=self.java_cfg,
            )
            self.assertEqual(code, 0, resp)
            r0 = resp["results"][0]
            self.assertEqual(r0["status"], "proven")
            self.assertEqual(r0["basis"], "bounded_tool")
            self.assertEqual(r0["reachability"]["status"], "reachable")
            self.assertEqual(resp["subject"]["kind"], "java-bytecode")
            self.assertEqual(resp["subject"]["sha256"], sha256_file(jars["good"]))

            # 2. Defective candidate (two independent scans) -> disproven with trace
            req_bad = td / "req_bad.json"
            req_bad.write_bytes(self._make_req(jars["bad"], jars["harness"], unwind=12))
            code_b, resp_b = run_check(
                req_bad.read_bytes(),
                td / "ev_bad",
                input_path=req_bad,
                java_config=self.java_cfg,
            )
            self.assertEqual(code_b, 1, resp_b)
            rb = resp_b["results"][0]
            self.assertEqual(rb["status"], "disproven")
            self.assertEqual(rb["basis"], "bounded_tool")
            self.assertEqual(rb["details"]["replayStatus"], "not_run")
            self.assertTrue((td / "ev_bad" / rb["details"]["traceArtifact"]).is_file())

            # 3. Ordinary JVM replay reproduces the counterexample on bad candidate and passes on good
            replay_jar = td / "replay.jar"
            _compile_jar(
                [JAVA_EXAMPLES / "ccre_replay/pilot/GroupReplayTest.java"],
                replay_jar,
                classpath=[jars["good"]],
            )
            p_good = subprocess.run(
                ["java", "-cp", f"{replay_jar}{os.pathsep}{jars['good']}", "pilot.GroupReplayTest"],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_good.returncode, 0, p_good.stdout + p_good.stderr)
            p_bad = subprocess.run(
                ["java", "-cp", f"{replay_jar}{os.pathsep}{jars['bad']}", "pilot.GroupReplayTest"],
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_bad.returncode, 1, p_bad.stdout + p_bad.stderr)

            # 4. Unreachable harness -> unknown/assertion_unreachable
            req_unreach = td / "req_unreach.json"
            req_unreach.write_bytes(self._make_req(jars["good"], jars["unreach"], unwind=8))
            code_u, resp_u = run_check(
                req_unreach.read_bytes(),
                td / "ev_unreach",
                input_path=req_unreach,
                java_config=self.java_cfg,
            )
            self.assertEqual(code_u, 2, resp_u)
            self.assertEqual(resp_u["results"][0]["status"], "unknown")
            self.assertEqual(resp_u["results"][0]["reason"], "assertion_unreachable")

            # 5. Insufficient unwind bound (unwind=3 for length up to 8) -> unknown/unwind_incomplete
            req_low = td / "req_low.json"
            req_low.write_bytes(self._make_req(jars["good"], jars["harness"], unwind=3))
            code_l, resp_l = run_check(
                req_low.read_bytes(),
                td / "ev_low",
                input_path=req_low,
                java_config=self.java_cfg,
            )
            self.assertEqual(code_l, 2, resp_l)
            self.assertEqual(resp_l["results"][0]["status"], "unknown")
            self.assertEqual(resp_l["results"][0]["reason"], "unwind_incomplete")


class TestSP08UnrelatedKernelAndControls(unittest.TestCase):
    """SP-08: Unrelated Java kernel, signed overflow refutation, and negative security controls."""

    def setUp(self) -> None:
        self.jbmc = _find_jbmc()
        if self.jbmc is None:
            self.skipTest("jbmc not installed")
        self.models = _find_models(self.jbmc)
        if not self.models:
            self.skipTest("jbmc model libraries not found")
        self.java_cfg = JavaConfig(jbmc_path=self.jbmc, models_classpath=tuple(self.models))

    def test_clamp_proven_and_overflow_law_disproven(self) -> None:
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            cand_jar = td / "index_cand.jar"
            harn_jar = td / "index_harn.jar"
            _compile_jar([JAVA_EXAMPLES / "index_kernel/pilot/BoundedIndex.java"], cand_jar)
            _compile_jar(
                [
                    JAVA_EXAMPLES / "index_harness/pilot/IndexHarness.java",
                    JAVA_EXAMPLES / "index_harness/pilot/OverflowHarness.java",
                ],
                harn_jar,
                classpath=[cand_jar, *self.models],
            )

            # 1. BoundedIndex.clamp proven
            req1 = td / "req_clamp.json"
            req1.write_bytes(json.dumps({
                "version": 2,
                "kind": "java-bytecode",
                "candidate": {"path": cand_jar.name, "sha256": sha256_file(cand_jar)},
                "harness": {"path": harn_jar.name, "sha256": sha256_file(harn_jar)},
                "entryClass": "pilot.IndexHarness",
                "unwind": 8,
                "obligation": {
                    "id": "clamp-bounds",
                    "assertionId": "java::pilot.IndexHarness.main:([Ljava/lang/String;)V.assertion.1",
                    "domainNote": "All 32-bit signed integers with lo <= hi",
                },
            }).encode())
            code1, resp1 = run_check(req1.read_bytes(), td / "ev1", input_path=req1, java_config=self.java_cfg)
            self.assertEqual(code1, 0, resp1)
            self.assertEqual(resp1["results"][0]["status"], "proven")

            # 2. Mathematical law (a > b) <=> (a - b > 0) disproven under Java 32-bit overflow
            req2 = td / "req_overflow.json"
            req2.write_bytes(json.dumps({
                "version": 2,
                "kind": "java-bytecode",
                "candidate": {"path": cand_jar.name, "sha256": sha256_file(cand_jar)},
                "harness": {"path": harn_jar.name, "sha256": sha256_file(harn_jar)},
                "entryClass": "pilot.OverflowHarness",
                "unwind": 8,
                "obligation": {
                    "id": "overflow-compare",
                    "assertionId": "java::pilot.OverflowHarness.main:([Ljava/lang/String;)V.assertion.1",
                    "domainNote": "All 32-bit signed integer pairs (a, b)",
                },
            }).encode())
            code2, resp2 = run_check(req2.read_bytes(), td / "ev2", input_path=req2, java_config=self.java_cfg)
            self.assertEqual(code2, 1, resp2)
            self.assertEqual(resp2["results"][0]["status"], "disproven")

    def test_negative_controls_digest_traversal_shadow_unsupported_missing_prop(self) -> None:
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            cand_jar = td / "cand.jar"
            harn_jar = td / "harn.jar"
            _compile_jar([JAVA_EXAMPLES / "index_kernel/pilot/BoundedIndex.java"], cand_jar)
            _compile_jar(
                [JAVA_EXAMPLES / "index_harness/pilot/IndexHarness.java"],
                harn_jar,
                classpath=[cand_jar, *self.models],
            )

            # 1. Digest mismatch -> RequestError(digest)
            req_bad_sha = td / "req_sha.json"
            req_bad_sha.write_bytes(json.dumps({
                "version": 2,
                "kind": "java-bytecode",
                "candidate": {"path": cand_jar.name, "sha256": "0" * 64},
                "harness": {"path": harn_jar.name, "sha256": sha256_file(harn_jar)},
                "entryClass": "pilot.IndexHarness",
                "unwind": 8,
                "obligation": {"id": "o1", "assertionId": "x", "domainNote": "n"},
            }).encode())
            with self.assertRaises(RequestError) as ctx:
                run_check(req_bad_sha.read_bytes(), td / "ev_sha", input_path=req_bad_sha, java_config=self.java_cfg)
            self.assertEqual(ctx.exception.code, "digest")

            # 2. Path traversal -> RequestError(path)
            req_trav = td / "req_trav.json"
            req_trav.write_bytes(json.dumps({
                "version": 2,
                "kind": "java-bytecode",
                "candidate": {"path": "../cand.jar", "sha256": sha256_file(cand_jar)},
                "harness": {"path": harn_jar.name, "sha256": sha256_file(harn_jar)},
                "entryClass": "pilot.IndexHarness",
                "unwind": 8,
                "obligation": {"id": "o1", "assertionId": "x", "domainNote": "n"},
            }).encode())
            with self.assertRaises(RequestError) as ctx2:
                run_check(req_trav.read_bytes(), td / "ev_trav", input_path=req_trav, java_config=self.java_cfg)
            self.assertEqual(ctx2.exception.code, "path")

            # 3. Missing property ID -> unknown/property_missing
            req_mp = td / "req_mp.json"
            req_mp.write_bytes(json.dumps({
                "version": 2,
                "kind": "java-bytecode",
                "candidate": {"path": cand_jar.name, "sha256": sha256_file(cand_jar)},
                "harness": {"path": harn_jar.name, "sha256": sha256_file(harn_jar)},
                "entryClass": "pilot.IndexHarness",
                "unwind": 8,
                "obligation": {"id": "o1", "assertionId": "java::pilot.IndexHarness.nonexistent.99", "domainNote": "n"},
            }).encode())
            code_mp, resp_mp = run_check(req_mp.read_bytes(), td / "ev_mp", input_path=req_mp, java_config=self.java_cfg)
            self.assertEqual(code_mp, 2)
            self.assertEqual(resp_mp["results"][0]["reason"], "property_missing")

            # 4. Class shadowing (candidate JAR also contains pilot/IndexHarness.class) -> unsupported_bytecode
            shadow_jar = td / "shadow_cand.jar"
            with zipfile.ZipFile(cand_jar, "r") as zc, zipfile.ZipFile(harn_jar, "r") as zh, zipfile.ZipFile(shadow_jar, "w") as zo:
                for info in zc.infolist():
                    zo.writestr(info, zc.read(info))
                for info in zh.infolist():
                    if info.filename.endswith(".class"):
                        zo.writestr(info, zh.read(info))
            req_sh = td / "req_sh.json"
            req_sh.write_bytes(json.dumps({
                "version": 2,
                "kind": "java-bytecode",
                "candidate": {"path": shadow_jar.name, "sha256": sha256_file(shadow_jar)},
                "harness": {"path": harn_jar.name, "sha256": sha256_file(harn_jar)},
                "entryClass": "pilot.IndexHarness",
                "unwind": 8,
                "obligation": {"id": "o1", "assertionId": "java::pilot.IndexHarness.main:([Ljava/lang/String;)V.assertion.1", "domainNote": "n"},
            }).encode())
            code_sh, resp_sh = run_check(req_sh.read_bytes(), td / "ev_sh", input_path=req_sh, java_config=self.java_cfg)
            self.assertEqual(code_sh, 2)
            self.assertEqual(resp_sh["results"][0]["status"], "unsupported")
            self.assertEqual(resp_sh["results"][0]["reason"], "unsupported_bytecode")

            # 5. Disallowed bytecode API (Thread) -> unsupported_bytecode
            thread_src = td / "Threaded.java"
            thread_src.write_text("package pilot; public class Threaded { public static void f() { new Thread().start(); } }\n")
            thread_jar = td / "thread.jar"
            _compile_jar([thread_src], thread_jar)
            req_th = td / "req_th.json"
            req_th.write_bytes(json.dumps({
                "version": 2,
                "kind": "java-bytecode",
                "candidate": {"path": thread_jar.name, "sha256": sha256_file(thread_jar)},
                "harness": {"path": harn_jar.name, "sha256": sha256_file(harn_jar)},
                "entryClass": "pilot.IndexHarness",
                "unwind": 8,
                "obligation": {"id": "o1", "assertionId": "java::pilot.IndexHarness.main:([Ljava/lang/String;)V.assertion.1", "domainNote": "n"},
            }).encode())
            code_th, resp_th = run_check(req_th.read_bytes(), td / "ev_th", input_path=req_th, java_config=self.java_cfg)
            self.assertEqual(code_th, 2)
            self.assertEqual(resp_th["results"][0]["status"], "unsupported")
            self.assertEqual(resp_th["results"][0]["reason"], "unsupported_bytecode")


if __name__ == "__main__":
    unittest.main()
