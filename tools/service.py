#!/usr/bin/env python3
"""Standalone local HTTP verification service wrapping SProof v1.1 for external consumers like SFlow.

Keeps SProof completely outside SFlow while exposing a clean, versioned JSON HTTP boundary:
  - GET  /v2/health                       Engine version and tool availability (no host paths)
  - POST /v2/check                        Run one wire-format-2 model or java-bytecode check
  - GET  /v2/runs/<runId>/result          Retrieve finalized result.json for a run
  - GET  /v2/runs/<runId>/artifacts/<p>   Retrieve a verified evidence artifact for a run

Security invariants:
  - Binds to 127.0.0.1 by default (loopback only).
  - Enforces SProof's 1 MiB request body limit before parsing.
  - Creates a fresh, isolated evidence directory per run under --evidence-root.
  - Toolchain binaries come ONLY from server environment, never from HTTP requests.
  - Native java-bytecode paths resolve ONLY inside server-configured --native-root.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import uuid
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from sproof import ENGINE_NAME, ENGINE_VERSION, WIRE_VERSION
from sproof.backends import SUPPORTED_REQUEST_KINDS, NativeConfigs
from sproof.cli import _load_trusted_configs, run_check
from sproof.engine import EngineConfig
from sproof.evidence import (
    MAX_REQUEST_BYTES,
    InternalIntegrityError,
    RequestError,
    sha256_bytes,
    sha256_file,
)
from sproof.java import JavaConfig
from tools.auto_prove import prove_c_program, prove_java_program, prove_python_program
from tools.inspect_code import inspect_source

_RUN_ID_RE = re.compile(r"^[a-f0-9]{32}$")


class SProofHTTPServer(ThreadingHTTPServer):
    allow_reuse_address = True

    def __init__(
        self,
        server_address: tuple[str, int],
        *,
        evidence_root: Path,
        native_root: Path | None = None,
        engine_config: EngineConfig | None = None,
        java_config: JavaConfig | None = None,
        native_configs: NativeConfigs | None = None,
    ) -> None:
        super().__init__(server_address, SProofRequestHandler)
        self.evidence_root = evidence_root.resolve()
        self.evidence_root.mkdir(parents=True, exist_ok=True)
        self.native_root = native_root.resolve() if native_root is not None else None
        default_eng, default_native = _load_trusted_configs()
        self.engine_config = engine_config if engine_config is not None else default_eng
        if native_configs is not None:
            self.native_configs = native_configs
        elif java_config is not None:
            self.native_configs = NativeConfigs(java=java_config, cbmc=default_native.cbmc)
        else:
            self.native_configs = default_native
        self.java_config = self.native_configs.java


class SProofRequestHandler(BaseHTTPRequestHandler):
    server: SProofHTTPServer  # type: ignore[assignment]

    def log_message(self, format: str, *args: Any) -> None:
        # Keep stdout clean; diagnostics to stderr only when SPROOF_SERVICE_DEBUG=1
        if os.environ.get("SPROOF_SERVICE_DEBUG") == "1":
            sys.stderr.write(f"[sproof-service] {format % args}\n")

    def _send_json(
        self,
        status: int,
        payload: dict[str, Any],
        extra_headers: dict[str, str] | None = None,
    ) -> None:
        body = (json.dumps(payload, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        if extra_headers:
            for k, v in extra_headers.items():
                self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def _send_bytes(self, status: int, content_type: str, data: bytes, extra_headers: dict[str, str] | None = None) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(data)))
        if extra_headers:
            for k, v in extra_headers.items():
                self.send_header(k, v)
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self) -> None:
        path = unquote(self.path.split("?", 1)[0])

        if path in ("/", "/index.html"):
            ui_file = Path(__file__).resolve().parent / "ui.html"
            if ui_file.is_file():
                self._send_bytes(HTTPStatus.OK, "text/html; charset=utf-8", ui_file.read_bytes())
                return

        if path == "/v2/health":
            eng = self.server.engine_config
            native = self.server.native_configs
            self._send_json(
                HTTPStatus.OK,
                {
                    "version": WIRE_VERSION,
                    "engine": ENGINE_NAME,
                    "engineVersion": ENGINE_VERSION,
                    "status": "ok",
                    "supportedKinds": sorted(SUPPORTED_REQUEST_KINDS),
                    "backends": {
                        "exact": True,
                        "smtCvc5": eng.smt.cvc5_path is not None and eng.smt.cvc5_path.is_file(),
                        "certifiedCarcara": eng.smt.carcara_path is not None and eng.smt.carcara_path.is_file(),
                        "cCbmc": native.cbmc.cbmc_path is not None and native.cbmc.cbmc_path.is_file(),
                        "javaBytecodeJbmc": (
                            native.java.jbmc_path is not None
                            and native.java.jbmc_path.is_file()
                            and self.server.native_root is not None
                        ),
                    },
                },
            )
            return

        # GET /v2/runs/<runId>/result
        m_res = re.fullmatch(r"/v2/runs/([a-f0-9]{32})/result", path)
        if m_res:
            run_id = m_res.group(1)
            result_file = (self.server.evidence_root / run_id / "result.json").resolve()
            if self.server.evidence_root not in result_file.parents or not result_file.is_file():
                self._send_json(HTTPStatus.NOT_FOUND, {"version": WIRE_VERSION, "error": {"code": "io", "path": path, "message": "Run result not found."}})
                return
            self._send_bytes(HTTPStatus.OK, "application/json; charset=utf-8", result_file.read_bytes())
            return

        # GET /v2/runs/<runId>/artifacts/<relPath>
        m_art = re.fullmatch(r"/v2/runs/([a-f0-9]{32})/artifacts/(.+)", path)
        if m_art:
            run_id, rel = m_art.group(1), m_art.group(2)
            parts = Path(rel).parts
            if not rel or rel.startswith("/") or "\\" in rel or any(p in ("", ".", "..") for p in parts):
                self._send_json(HTTPStatus.BAD_REQUEST, {"version": WIRE_VERSION, "error": {"code": "path", "path": path, "message": "Invalid artifact path."}})
                return
            run_dir = (self.server.evidence_root / run_id).resolve()
            art_file = (run_dir / rel).resolve()
            if run_dir not in art_file.parents or not art_file.is_file() or art_file.is_symlink():
                self._send_json(HTTPStatus.NOT_FOUND, {"version": WIRE_VERSION, "error": {"code": "io", "path": path, "message": "Artifact not found."}})
                return
            data = art_file.read_bytes()
            self._send_bytes(
                HTTPStatus.OK,
                "application/octet-stream",
                data,
                extra_headers={"X-SProof-Sha256": sha256_file(art_file)},
            )
            return

        self._send_json(
            HTTPStatus.NOT_FOUND,
            {"version": WIRE_VERSION, "error": {"code": "shape", "path": path, "message": "Unknown endpoint."}},
        )

    def do_POST(self) -> None:
        path = unquote(self.path.split("?", 1)[0])
        if path not in ("/v2/check", "/v2/inspect", "/v2/check-c-inline", "/v2/prove-program"):
            self._send_json(
                HTTPStatus.NOT_FOUND,
                {"version": WIRE_VERSION, "error": {"code": "shape", "path": path, "message": "Unknown endpoint."}},
            )
            return

        content_len_raw = self.headers.get("Content-Length")
        if content_len_raw is None:
            self._send_json(
                HTTPStatus.LENGTH_REQUIRED,
                {"version": WIRE_VERSION, "error": {"code": "shape", "path": "", "message": "Content-Length header is required."}},
            )
            return
        try:
            content_len = int(content_len_raw)
        except ValueError:
            self._send_json(
                HTTPStatus.BAD_REQUEST,
                {"version": WIRE_VERSION, "error": {"code": "shape", "path": "", "message": "Invalid Content-Length header."}},
            )
            return
        if content_len < 0 or content_len > MAX_REQUEST_BYTES:
            self._send_json(
                HTTPStatus.REQUEST_ENTITY_TOO_LARGE,
                {
                    "version": WIRE_VERSION,
                    "error": {
                        "code": "limit",
                        "path": "",
                        "message": f"Request size {content_len} exceeds limit of {MAX_REQUEST_BYTES} bytes.",
                    },
                },
            )
            return

        raw_bytes = self.rfile.read(content_len)

        if path == "/v2/prove-program":
            try:
                body = json.loads(raw_bytes.decode("utf-8"))
                lang = str(body.get("language", "python")).lower()
                source = str(body.get("source", ""))
                pre = str(body.get("precondition", ""))
                post = str(body.get("postcondition", ""))
                mode = str(body.get("mode", "certified-smt"))
                unwind = int(body.get("unwind", 8))
            except Exception as exc:
                self._send_json(
                    HTTPStatus.BAD_REQUEST,
                    {"version": WIRE_VERSION, "error": {"code": "shape", "path": "", "message": f"Invalid prove-program payload: {exc}"}},
                )
                return

            run_id = uuid.uuid4().hex
            ev_dir = self.server.evidence_root / run_id
            stage_dir = self.server.evidence_root / f"_prove_{run_id}"
            try:
                if lang == "python":
                    out = prove_python_program(
                        source=source,
                        precondition=pre,
                        postcondition=post,
                        mode=mode,
                        evidence_dir=ev_dir,
                        engine_config=self.server.engine_config,
                    )
                elif lang in ("c", "cpp"):
                    out = prove_c_program(
                        source=source,
                        precondition=pre,
                        postcondition=post,
                        unwind=unwind,
                        stage_dir=stage_dir,
                        evidence_dir=ev_dir,
                        engine_config=self.server.engine_config,
                        native_configs=self.server.native_configs,
                    )
                elif lang == "java":
                    out = prove_java_program(
                        source=source,
                        precondition=pre,
                        postcondition=post,
                        unwind=unwind,
                        stage_dir=stage_dir,
                        evidence_dir=ev_dir,
                        engine_config=self.server.engine_config,
                        native_configs=self.server.native_configs,
                    )
                else:
                    raise ValueError(f"Unsupported auto-prove language {lang!r}; choose python, c, or java.")

                self._send_json(
                    HTTPStatus.OK,
                    {"runId": run_id, **out},
                    extra_headers={
                        "X-SProof-Run-Id": run_id,
                        "X-SProof-Exit-Code": str(out["exitCode"]),
                    },
                )
            except (ValueError, RequestError) as exc:
                msg = exc.message if isinstance(exc, RequestError) else str(exc)
                code = exc.code if isinstance(exc, RequestError) else "shape"
                self._send_json(
                    HTTPStatus.BAD_REQUEST,
                    {"version": WIRE_VERSION, "error": {"code": code, "path": "", "message": msg}},
                    extra_headers={"X-SProof-Exit-Code": "3"},
                )
            except InternalIntegrityError as exc:
                self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, exc.to_response(), extra_headers={"X-SProof-Exit-Code": "4"})
            return

        if path == "/v2/inspect":
            try:
                body = json.loads(raw_bytes.decode("utf-8"))
                if not isinstance(body, dict) or not isinstance(body.get("source"), str):
                    raise ValueError("Expected JSON object with string field 'source'.")
                lang = str(body.get("language", "unknown")).lower()
                fname = str(body.get("filename", f"snippet.{lang}"))
                report = inspect_source(body["source"], lang, filename=fname)
                self._send_json(HTTPStatus.OK, report)
            except Exception as exc:
                self._send_json(
                    HTTPStatus.BAD_REQUEST,
                    {"version": WIRE_VERSION, "error": {"code": "shape", "path": "", "message": str(exc)}},
                )
            return

        if path == "/v2/check-c-inline":
            try:
                body = json.loads(raw_bytes.decode("utf-8"))
                cand_src = body["candidateSource"].encode("utf-8")
                harn_src = body["harnessSource"].encode("utf-8")
                entry_fn = str(body.get("entryFunction", "harness"))
                assertion_id = str(body.get("assertionId", f"{entry_fn}.assertion.1"))
                unwind = int(body.get("unwind", 4))
                domain_note = str(body.get("domainNote", "Inline C/C++ CBMC verification"))
            except Exception as exc:
                self._send_json(
                    HTTPStatus.BAD_REQUEST,
                    {"version": WIRE_VERSION, "error": {"code": "shape", "path": "", "message": f"Invalid inline C payload: {exc}"}},
                )
                return

            run_id = uuid.uuid4().hex
            stage_root = self.server.evidence_root / f"_inline_{run_id}"
            stage_root.mkdir(parents=True, exist_ok=True)
            cand_file = stage_root / "candidate.c"
            harn_file = stage_root / "harness.c"
            cand_file.write_bytes(cand_src)
            harn_file.write_bytes(harn_src)
            req_file = stage_root / "request.json"
            sproof_req = {
                "version": WIRE_VERSION,
                "kind": "c-cbmc",
                "candidate": {"path": "candidate.c", "sha256": sha256_bytes(cand_src)},
                "harness": {"path": "harness.c", "sha256": sha256_bytes(harn_src)},
                "entryFunction": entry_fn,
                "unwind": unwind,
                "obligation": {
                    "id": f"{entry_fn}-check",
                    "assertionId": assertion_id,
                    "domainNote": domain_note,
                },
            }
            req_bytes = json.dumps(sproof_req).encode("utf-8")
            req_file.write_bytes(req_bytes)
            ev_dir = self.server.evidence_root / run_id
            try:
                exit_code, response = run_check(
                    req_bytes,
                    ev_dir,
                    input_path=req_file,
                    engine_config=self.server.engine_config,
                    native_configs=self.server.native_configs,
                )
                self._send_json(
                    HTTPStatus.OK,
                    {"runId": run_id, "exitCode": exit_code, "result": response},
                    extra_headers={"X-SProof-Run-Id": run_id, "X-SProof-Exit-Code": str(exit_code)},
                )
            except RequestError as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, exc.to_response(), extra_headers={"X-SProof-Exit-Code": "3"})
            except InternalIntegrityError as exc:
                self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, exc.to_response(), extra_headers={"X-SProof-Exit-Code": "4"})
            return

        run_id = uuid.uuid4().hex
        ev_dir = self.server.evidence_root / run_id

        # For native jobs, resolve paths strictly inside --native-root
        virtual_input_path = (
            self.server.native_root / "__http_request__.json"
            if self.server.native_root is not None
            else None
        )

        try:
            exit_code, response = run_check(
                raw_bytes,
                ev_dir,
                input_path=virtual_input_path,
                engine_config=self.server.engine_config,
                native_configs=self.server.native_configs,
            )
            self._send_json(
                HTTPStatus.OK,
                {
                    "runId": run_id,
                    "exitCode": exit_code,
                    "result": response,
                },
                extra_headers={
                    "X-SProof-Run-Id": run_id,
                    "X-SProof-Exit-Code": str(exit_code),
                },
            )
        except RequestError as exc:
            self._send_json(
                HTTPStatus.BAD_REQUEST,
                exc.to_response(),
                extra_headers={"X-SProof-Exit-Code": "3"},
            )
        except InternalIntegrityError as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                exc.to_response(),
                extra_headers={"X-SProof-Exit-Code": "4"},
            )
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                InternalIntegrityError(f"Unexpected service error: {exc}").to_response(),
                extra_headers={"X-SProof-Exit-Code": "4"},
            )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run SProof v1.1 as a standalone local HTTP verification service.")
    ap.add_argument("--host", default="127.0.0.1", help="Bind host (default: 127.0.0.1)")
    ap.add_argument("--port", type=int, default=8787, help="Bind port (default: 8787)")
    ap.add_argument("--evidence-root", type=Path, required=True, help="Directory to store per-run evidence bundles")
    ap.add_argument("--native-root", type=Path, default=None, help="Optional trusted directory for java-bytecode JARs")
    args = ap.parse_args(argv)

    server = SProofHTTPServer(
        (args.host, args.port),
        evidence_root=args.evidence_root,
        native_root=args.native_root,
    )
    sys.stderr.write(f"sproof-service listening on http://{args.host}:{args.port} (evidence={args.evidence_root})\n")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
