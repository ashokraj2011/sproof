"""Bounded JSON CLI, evidence staging, and exit code handling (§4)."""

from __future__ import annotations

import json
import os
import shutil
import sys
from pathlib import Path
from typing import Any

from sproof import ENGINE_NAME, ENGINE_VERSION, WIRE_VERSION
from sproof.backends import NATIVE_BACKENDS, SUPPORTED_REQUEST_KINDS, NativeConfigs
from sproof.backends.c_cbmc import CbmcConfig
from sproof.engine import EngineConfig, compute_exit_code, run_model_request
from sproof.evidence import (
    MAX_REQUEST_BYTES,
    EvidenceBundle,
    InternalIntegrityError,
    RequestError,
    parse_strict_json,
    sha256_bytes,
)
from sproof.java import JavaConfig
from sproof.model import parse_model_request
from sproof.smt import SmtConfig


def _discover_tool(env_var: str, default_name: str) -> Path | None:
    """Resolve an external tool path from trusted local configuration or PATH."""
    explicit = os.environ.get(env_var)
    if explicit is not None:
        val = explicit.strip()
        if not val:
            return None
        p = Path(val)
        return p if p.is_file() else None
    found = shutil.which(default_name)
    return Path(found) if found else None


def _load_trusted_configs() -> tuple[EngineConfig, NativeConfigs]:
    cvc5_path = _discover_tool("SPROOF_CVC5_BIN", "cvc5")
    carcara_path = _discover_tool("SPROOF_CARCARA_BIN", "carcara")
    jbmc_path = _discover_tool("SPROOF_JBMC_BIN", "jbmc")
    cbmc_path = _discover_tool("SPROOF_CBMC_BIN", "cbmc")
    models_raw = os.environ.get("SPROOF_JBMC_MODELS_CP", "").strip()
    models_cp: tuple[Path, ...] = tuple(
        Path(p) for p in models_raw.split(os.pathsep) if p.strip()
    )
    return (
        EngineConfig(smt=SmtConfig(cvc5_path=cvc5_path, carcara_path=carcara_path)),
        NativeConfigs(
            java=JavaConfig(jbmc_path=jbmc_path, models_classpath=models_cp),
            cbmc=CbmcConfig(cbmc_path=cbmc_path),
        ),
    )


def _read_bounded_stdin() -> bytes:
    try:
        data = sys.stdin.buffer.read(MAX_REQUEST_BYTES + 1)
    except OSError as exc:
        raise RequestError("io", "", f"Failed reading stdin: {exc}") from exc
    if len(data) > MAX_REQUEST_BYTES:
        raise RequestError(
            "limit",
            "",
            f"Request exceeds maximum size of {MAX_REQUEST_BYTES} bytes.",
        )
    return data


def _read_bounded_file(path: Path) -> bytes:
    try:
        if not path.exists():
            raise RequestError("io", "", f"Request file does not exist: {path}")
        if not path.is_file():
            raise RequestError("io", "", f"Request path is not a regular file: {path}")
        size = path.stat().st_size
        if size > MAX_REQUEST_BYTES:
            raise RequestError(
                "limit",
                "",
                f"Request size {size} bytes exceeds maximum size of {MAX_REQUEST_BYTES} bytes.",
            )
        with path.open("rb") as f:
            data = f.read(MAX_REQUEST_BYTES + 1)
    except RequestError:
        raise
    except OSError as exc:
        raise RequestError("io", "", f"Failed reading request file: {exc}") from exc
    if len(data) > MAX_REQUEST_BYTES:
        raise RequestError(
            "limit",
            "",
            f"Request exceeds maximum size of {MAX_REQUEST_BYTES} bytes.",
        )
    return data


def _parse_cli_args(argv: list[str]) -> tuple[str, Path | None, Path | None]:
    """Parse CLI arguments strictly without silent fallbacks."""
    if not argv:
        raise RequestError("shape", "", "Usage: sproof --version | sproof check <request|-> --evidence-dir <dir>")
    if argv == ["--version"]:
        return "version", None, None
    if argv[0] != "check":
        raise RequestError("shape", "", f"Unknown command {argv[0]!r}; expected 'check' or '--version'.")

    req_arg: str | None = None
    evidence_arg: str | None = None
    i = 1
    while i < len(argv):
        tok = argv[i]
        if tok == "--evidence-dir":
            if i + 1 >= len(argv):
                raise RequestError("shape", "", "Missing value for --evidence-dir.")
            if evidence_arg is not None:
                raise RequestError("shape", "", "Duplicate --evidence-dir option.")
            evidence_arg = argv[i + 1]
            i += 2
        elif tok.startswith("--evidence-dir="):
            if evidence_arg is not None:
                raise RequestError("shape", "", "Duplicate --evidence-dir option.")
            evidence_arg = tok.split("=", 1)[1]
            i += 1
        elif tok.startswith("-") and tok != "-":
            raise RequestError("shape", "", f"Unknown CLI option {tok!r}.")
        else:
            if req_arg is not None:
                raise RequestError("shape", "", f"Unexpected extra positional argument {tok!r}.")
            req_arg = tok
            i += 1

    if req_arg is None:
        raise RequestError("shape", "", "Missing request path (or '-' for stdin).")
    if evidence_arg is None or not evidence_arg.strip():
        raise RequestError("shape", "", "Missing required --evidence-dir option.")

    input_path = None if req_arg == "-" else Path(req_arg)
    return "check", input_path, Path(evidence_arg)


def _emit_json(obj: dict[str, Any]) -> bytes:
    encoded = (json.dumps(obj, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")
    sys.stdout.buffer.write(encoded)
    sys.stdout.buffer.flush()
    return encoded


def run_check(
    raw_bytes: bytes,
    evidence_dir: Path,
    *,
    input_path: Path | None = None,
    engine_config: EngineConfig | None = None,
    java_config: JavaConfig | None = None,
    native_configs: NativeConfigs | None = None,
) -> tuple[int, dict[str, Any]]:
    """Programmatic entry point for checking one request object and writing evidence."""
    parsed = parse_strict_json(raw_bytes)
    if not isinstance(parsed, dict):
        raise RequestError("shape", "", "Top-level request must be a JSON object.")
    if "version" not in parsed:
        raise RequestError("shape", "", "Missing required top-level field 'version'.")
    ver = parsed["version"]
    if isinstance(ver, bool) or not isinstance(ver, int) or ver != WIRE_VERSION:
        raise RequestError("version", "/version", f"Unsupported wire version {ver!r}; expected {WIRE_VERSION}.")
    if "kind" not in parsed:
        raise RequestError("shape", "", "Missing required top-level field 'kind'.")
    kind = parsed["kind"]
    if kind not in SUPPORTED_REQUEST_KINDS:
        allowed = ", ".join(sorted(SUPPORTED_REQUEST_KINDS))
        raise RequestError("shape", "/kind", f"Unknown request kind {kind!r}; expected one of: {allowed}.")

    request_sha256 = sha256_bytes(raw_bytes)
    default_engine_cfg, default_native_cfgs = _load_trusted_configs()
    eff_engine_cfg = engine_config if engine_config is not None else default_engine_cfg
    if native_configs is not None:
        eff_native_cfgs = native_configs
    elif java_config is not None:
        eff_native_cfgs = NativeConfigs(java=java_config, cbmc=default_native_cfgs.cbmc)
    else:
        eff_native_cfgs = default_native_cfgs

    if kind == "model":
        model_req = parse_model_request(parsed)
        bundle = EvidenceBundle(evidence_dir, input_path=input_path)
        bundle.write_artifact("request.json", raw_bytes, index=True)
        response = run_model_request(model_req, request_sha256, bundle, config=eff_engine_cfg)
    else:
        handler = NATIVE_BACKENDS[kind]
        base_dir = input_path.resolve().parent if input_path is not None else Path.cwd().resolve()
        bundle = EvidenceBundle(evidence_dir, input_path=input_path)
        bundle.write_artifact("request.json", raw_bytes, index=True)
        response = handler(parsed, request_sha256, base_dir, bundle, eff_native_cfgs)

    response_bytes = (json.dumps(response, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")
    bundle.write_result(response_bytes)
    exit_code = compute_exit_code(response["results"])
    return exit_code, response


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    try:
        cmd, input_path, evidence_dir = _parse_cli_args(args)
        if cmd == "version":
            sys.stdout.write(f"{ENGINE_NAME} {ENGINE_VERSION}\n")
            sys.stdout.flush()
            return 0
        assert evidence_dir is not None
        raw_bytes = _read_bounded_stdin() if input_path is None else _read_bounded_file(input_path)
        exit_code, response = run_check(raw_bytes, evidence_dir, input_path=input_path)
        _emit_json(response)
        return exit_code
    except RequestError as exc:
        _emit_json(exc.to_response())
        return 3
    except InternalIntegrityError as exc:
        sys.stderr.write(f"sproof internal integrity error: {exc.message}\n")
        _emit_json(exc.to_response())
        return 4
    except Exception as exc:  # pragma: no cover - defensive fail-closed handler
        sys.stderr.write(f"sproof unexpected internal error: {exc!r}\n")
        _emit_json(InternalIntegrityError(f"Unexpected internal error: {exc}").to_response())
        return 4


if __name__ == "__main__":
    raise SystemExit(main())
