"""Tests for the C/C++ CBMC native backend (kind: 'c-cbmc')."""

from __future__ import annotations

import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path

from sproof.backends import NativeConfigs
from sproof.backends.c_cbmc import CbmcConfig
from sproof.cli import run_check
from sproof.evidence import RequestError, sha256_file

REPO_ROOT = Path(__file__).resolve().parent.parent
C_EXAMPLES = REPO_ROOT / "examples" / "c"


def _find_cbmc() -> Path | None:
    env = os.environ.get("SPROOF_CBMC_BIN")
    if env and Path(env).is_file():
        return Path(env)
    found = shutil.which("cbmc")
    return Path(found) if found else None


class TestCCbmcBackend(unittest.TestCase):
    def setUp(self) -> None:
        self.cbmc = _find_cbmc()
        if self.cbmc is None:
            self.skipTest("cbmc not installed")
        self.native_cfgs = NativeConfigs(cbmc=CbmcConfig(cbmc_path=self.cbmc))

    def _make_req(self, cand: Path, harn: Path, unwind: int = 4) -> bytes:
        return json.dumps({
            "version": 2,
            "kind": "c-cbmc",
            "candidate": {"path": cand.name, "sha256": sha256_file(cand)},
            "harness": {"path": harn.name, "sha256": sha256_file(harn)},
            "entryFunction": "clamp_harness",
            "unwind": unwind,
            "obligation": {
                "id": "c-clamp-bounds",
                "assertionId": "clamp_harness.assertion.1",
                "domainNote": "All 32-bit signed integers with lo <= hi",
            },
        }).encode("utf-8")

    def test_c_proven_disproven_unreachable_and_controls(self) -> None:
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            for name in ("clamp_good.c", "clamp_bad.c", "clamp_harness.c", "unreachable_harness.c"):
                shutil.copy(C_EXAMPLES / name, td / name)

            # 1. Correct C clamp -> proven with reachability
            req_good = td / "req_good.json"
            req_good.write_bytes(self._make_req(td / "clamp_good.c", td / "clamp_harness.c"))
            code, resp = run_check(
                req_good.read_bytes(), td / "ev_good", input_path=req_good, native_configs=self.native_cfgs
            )
            self.assertEqual(code, 0, resp)
            r0 = resp["results"][0]
            self.assertEqual(r0["status"], "proven")
            self.assertEqual(r0["basis"], "bounded_tool")
            self.assertEqual(r0["reachability"]["status"], "reachable")
            self.assertEqual(resp["subject"]["kind"], "c-cbmc")

            # 2. Defective C clamp -> disproven with trace
            req_bad = td / "req_bad.json"
            req_bad.write_bytes(self._make_req(td / "clamp_bad.c", td / "clamp_harness.c"))
            code_b, resp_b = run_check(
                req_bad.read_bytes(), td / "ev_bad", input_path=req_bad, native_configs=self.native_cfgs
            )
            self.assertEqual(code_b, 1, resp_b)
            rb = resp_b["results"][0]
            self.assertEqual(rb["status"], "disproven")
            self.assertTrue((td / "ev_bad" / rb["details"]["traceArtifact"]).is_file())

            # 3. Unreachable C harness -> unknown/assertion_unreachable
            req_unreach = td / "req_unreach.json"
            req_unreach.write_bytes(self._make_req(td / "clamp_good.c", td / "unreachable_harness.c"))
            code_u, resp_u = run_check(
                req_unreach.read_bytes(), td / "ev_unreach", input_path=req_unreach, native_configs=self.native_cfgs
            )
            self.assertEqual(code_u, 2, resp_u)
            self.assertEqual(resp_u["results"][0]["status"], "unknown")
            self.assertEqual(resp_u["results"][0]["reason"], "assertion_unreachable")

            # 4. Disallowed C feature (system()) -> unsupported
            unsafe_c = td / "unsafe.c"
            unsafe_c.write_text('int system(const char*); int clamp(int v, int l, int h) { system("id"); return v; }\n')
            req_uns = td / "req_uns.json"
            req_uns.write_bytes(self._make_req(unsafe_c, td / "clamp_harness.c"))
            code_s, resp_s = run_check(
                req_uns.read_bytes(), td / "ev_uns", input_path=req_uns, native_configs=self.native_cfgs
            )
            self.assertEqual(code_s, 2, resp_s)
            self.assertEqual(resp_s["results"][0]["status"], "unsupported")

            # 5. Digest mismatch -> RequestError(digest)
            bad_req = json.loads(req_good.read_text())
            bad_req["candidate"]["sha256"] = "0" * 64
            with self.assertRaises(RequestError) as ctx:
                run_check(json.dumps(bad_req).encode(), td / "ev_dig", input_path=req_good, native_configs=self.native_cfgs)
            self.assertEqual(ctx.exception.code, "digest")


if __name__ == "__main__":
    unittest.main()
