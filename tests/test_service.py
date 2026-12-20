"""End-to-end HTTP tests for the standalone SProof verification service (tools/service.py)."""

from __future__ import annotations

import json
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

from tools.service import SProofHTTPServer


class TestSProofService(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.ev_root = Path(self._td.name) / "evidence"
        self.server = SProofHTTPServer(("127.0.0.1", 0), evidence_root=self.ev_root)
        self.port = self.server.server_address[1]
        self.base_url = f"http://127.0.0.1:{self.port}"
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()

    def tearDown(self) -> None:
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=2.0)
        self._td.cleanup()

    def _get(self, path: str) -> tuple[int, bytes, dict[str, str]]:
        req = urllib.request.Request(f"{self.base_url}{path}", method="GET")
        try:
            with urllib.request.urlopen(req) as resp:
                return resp.status, resp.read(), dict(resp.headers)
        except urllib.error.HTTPError as err:
            return err.code, err.read(), dict(err.headers)

    def _post_json(self, path: str, payload: Any) -> tuple[int, dict[str, Any], dict[str, str]]:
        body = json.dumps(payload).encode("utf-8")
        req = urllib.request.Request(
            f"{self.base_url}{path}",
            data=body,
            headers={"Content-Type": "application/json", "Content-Length": str(len(body))},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8")), dict(resp.headers)
        except urllib.error.HTTPError as err:
            return err.code, json.loads(err.read().decode("utf-8")), dict(err.headers)

    def test_health_check_result_artifacts_and_invalid_input(self) -> None:
        # 0. Web UI served at /
        ui_status, ui_body, ui_headers = self._get("/")
        self.assertEqual(ui_status, 200)
        self.assertIn("text/html", ui_headers.get("Content-Type", ""))
        self.assertIn(b"SProof Verification Workbench", ui_body)

        # 1. Health endpoint
        status, body, _ = self._get("/v2/health")
        self.assertEqual(status, 200)
        health = json.loads(body.decode("utf-8"))
        self.assertEqual(health["engine"], "sproof")
        self.assertEqual(health["version"], 2)
        self.assertTrue(health["backends"]["exact"])

        # 2. Valid model check -> exitCode 1 (disproven) + persisted evidence
        req_obj = {
            "version": 2,
            "kind": "model",
            "mode": "exact",
            "variables": {"kg": {"int": [0, 100]}},
            "assumptions": [],
            "obligations": [
                {"id": "gap", "claim": "always", "expr": ["or", ["lt", "kg", 10], ["gt", "kg", 10]]}
            ],
        }
        status, data, headers = self._post_json("/v2/check", req_obj)
        self.assertEqual(status, 200)
        self.assertEqual(data["exitCode"], 1)
        self.assertEqual(headers.get("X-SProof-Exit-Code"), "1")
        run_id = data["runId"]
        self.assertEqual(data["result"]["results"][0]["witness"], {"kg": "10"})

        # 3. Fetch persisted result.json & request.json artifact
        r_status, r_body, _ = self._get(f"/v2/runs/{run_id}/result")
        self.assertEqual(r_status, 200)
        self.assertEqual(json.loads(r_body.decode("utf-8")), data["result"])

        a_status, a_body, a_headers = self._get(f"/v2/runs/{run_id}/artifacts/request.json")
        self.assertEqual(a_status, 200)
        self.assertEqual(a_headers.get("X-SProof-Sha256"), data["result"]["requestSha256"])

        # 4. Invalid request -> HTTP 400 + exit code 3 + error code unbound
        bad_status, bad_data, bad_headers = self._post_json(
            "/v2/check",
            {
                "version": 2,
                "kind": "model",
                "variables": {},
                "assumptions": [],
                "obligations": [{"id": "bad", "claim": "always", "expr": "missing"}],
            },
        )
        self.assertEqual(bad_status, 400)
        self.assertEqual(bad_headers.get("X-SProof-Exit-Code"), "3")
        self.assertEqual(bad_data["error"]["code"], "unbound")

        # 5. Multi-language /v2/inspect endpoint
        i_status, i_data, _ = self._post_json(
            "/v2/inspect",
            {"language": "python", "source": "def f(x: int) -> int:\n    return x + 1\n"},
        )
        self.assertEqual(i_status, 200)
        self.assertEqual(i_data["language"], "python")
        self.assertEqual(i_data["functions"][0]["name"], "f")

        # 6. Inline C/C++ CBMC endpoint (/v2/check-c-inline)
        if health["backends"]["cCbmc"]:
            c_status, c_data, _ = self._post_json(
                "/v2/check-c-inline",
                {
                    "candidateSource": "int clamp(int v, int lo, int hi) { if (v < lo) return lo; if (v > hi) return hi; return v; }\n",
                    "harnessSource": "#include <assert.h>\nint clamp(int v, int lo, int hi);\nint nondet_int(void);\nvoid __CPROVER_assume(_Bool);\nvoid h(void) { int v=nondet_int(), lo=nondet_int(), hi=nondet_int(); __CPROVER_assume(lo<=hi); int r=clamp(v,lo,hi); assert(r>=lo && r<=hi); }\n",
                    "entryFunction": "h",
                    "assertionId": "h.assertion.1",
                    "unwind": 4,
                },
            )
            self.assertEqual(c_status, 200)
            self.assertEqual(c_data["exitCode"], 0)
            self.assertEqual(c_data["result"]["results"][0]["status"], "proven")
            self.assertEqual(c_data["result"]["results"][0]["reachability"]["status"], "reachable")


if __name__ == "__main__":
    unittest.main()
