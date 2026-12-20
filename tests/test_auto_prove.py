"""End-to-end tests for Paste Program -> Generate Formal Proof (Python, C, Java)."""

from __future__ import annotations

import json
import os
import shutil
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

from sproof.backends import NativeConfigs
from sproof.backends.c_cbmc import CbmcConfig
from sproof.engine import EngineConfig
from sproof.java import JavaConfig
from sproof.smt import SmtConfig
from tools.service import SProofHTTPServer

REPO_ROOT = Path(__file__).resolve().parent.parent


def _discover_paths() -> tuple[EngineConfig, NativeConfigs]:
    cvc5 = REPO_ROOT / ".toolchain/cvc5/cvc5-macOS-arm64-static/bin/cvc5"
    carcara = Path.home() / ".cargo/bin/carcara"
    jbmc = Path(shutil.which("jbmc")) if shutil.which("jbmc") else None
    cbmc = Path(shutil.which("cbmc")) if shutil.which("cbmc") else None
    return (
        EngineConfig(
            smt=SmtConfig(
                cvc5_path=cvc5 if cvc5.is_file() else None,
                carcara_path=carcara if carcara.is_file() else None,
            )
        ),
        NativeConfigs(
            java=JavaConfig(jbmc_path=jbmc),
            cbmc=CbmcConfig(cbmc_path=cbmc),
        ),
    )


class TestAutoProveEndpoint(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.ev_root = Path(self._td.name) / "ev"
        eng_cfg, nat_cfgs = _discover_paths()
        self.eng_cfg = eng_cfg
        self.nat_cfgs = nat_cfgs
        self.server = SProofHTTPServer(
            ("127.0.0.1", 0),
            evidence_root=self.ev_root,
            engine_config=eng_cfg,
            native_configs=nat_cfgs,
        )
        self.base_url = f"http://127.0.0.1:{self.server.server_address[1]}"
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()

    def tearDown(self) -> None:
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=2.0)
        self._td.cleanup()

    def _post(self, payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
        body = json.dumps(payload).encode("utf-8")
        req = urllib.request.Request(
            f"{self.base_url}/v2/prove-program",
            data=body,
            headers={"Content-Type": "application/json", "Content-Length": str(len(body))},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as err:
            return err.code, json.loads(err.read().decode("utf-8"))

    def test_python_certified_proof_and_bug_counterexample(self) -> None:
        if self.eng_cfg.smt.cvc5_path is None or self.eng_cfg.smt.carcara_path is None:
            self.skipTest("cvc5 and carcara required")

        # 1. Python function proved with Carcara checked certificate
        st1, d1 = self._post({
            "language": "python",
            "mode": "certified-smt",
            "source": "def total_score(x: int, y: int) -> int:\n    return x + y\n",
            "precondition": "x >= 10 and y >= 5",
            "postcondition": "result >= 15",
        })
        self.assertEqual(st1, 200, d1)
        self.assertEqual(d1["exitCode"], 0)
        r0 = d1["result"]["results"][0]
        self.assertEqual(r0["status"], "proven")
        self.assertEqual(r0["basis"], "checked_certificate")

        # 2. Buggy Python function disproven with concrete counterexample
        st2, d2 = self._post({
            "language": "python",
            "mode": "smt",
            "source": "def apply_fee(balance: int, vip: bool) -> int:\n    if vip:\n        return balance\n    return balance - 25\n",
            "precondition": "balance >= 0",
            "postcondition": "result >= 0",
        })
        self.assertEqual(st2, 200, d2)
        self.assertEqual(d2["exitCode"], 1)
        r2 = d2["result"]["results"][0]
        self.assertEqual(r2["status"], "disproven")
        self.assertIs(r2["witness"]["vip"], False)
        self.assertLess(int(r2["witness"]["balance"]), 25)

    def test_c_auto_prove_with_cbmc(self) -> None:
        if self.nat_cfgs.cbmc.cbmc_path is None:
            self.skipTest("cbmc required")
        st, d = self._post({
            "language": "c",
            "source": "int clamp(int v, int lo, int hi) { if (v < lo) return lo; if (v > hi) return hi; return v; }\n",
            "precondition": "lo <= hi",
            "postcondition": "result >= lo && result <= hi",
            "unwind": 4,
        })
        self.assertEqual(st, 200, d)
        self.assertEqual(d["exitCode"], 0)
        self.assertEqual(d["result"]["results"][0]["status"], "proven")
        self.assertEqual(d["result"]["results"][0]["reachability"]["status"], "reachable")

    def test_java_auto_prove_clamp_and_overflow(self) -> None:
        if self.nat_cfgs.java.jbmc_path is None:
            self.skipTest("jbmc required")

        # 1. Java clamp proven via JBMC
        st1, d1 = self._post({
            "language": "java",
            "source": "public static int clamp(int v, int lo, int hi) { if (v < lo) return lo; if (v > hi) return hi; return v; }\n",
            "precondition": "lo <= hi",
            "postcondition": "result >= lo && result <= hi",
            "unwind": 8,
        })
        self.assertEqual(st1, 200, d1)
        self.assertEqual(d1["exitCode"], 0)
        self.assertEqual(d1["result"]["results"][0]["status"], "proven")

        # 2. Java 32-bit overflow bug disproven via JBMC
        st2, d2 = self._post({
            "language": "java",
            "source": "public static boolean faultyGreaterThan(int a, int b) { return (a - b) > 0; }\n",
            "precondition": "",
            "postcondition": "result == (a > b)",
            "unwind": 8,
        })
        self.assertEqual(st2, 200, d2)
        self.assertEqual(d2["exitCode"], 1)
        self.assertEqual(d2["result"]["results"][0]["status"], "disproven")


if __name__ == "__main__":
    unittest.main()
