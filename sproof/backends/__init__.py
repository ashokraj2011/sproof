"""Closed, trusted multi-language native verification backend registry."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

from sproof.backends.c_cbmc import CbmcConfig, run_c_cbmc_request
from sproof.evidence import EvidenceBundle
from sproof.java import JavaConfig, run_java_bytecode_request


@dataclass(frozen=True)
class NativeConfigs:
    """Trusted local configurations for all built-in native language backends."""

    java: JavaConfig = field(default_factory=JavaConfig)
    cbmc: CbmcConfig = field(default_factory=CbmcConfig)


NativeHandler = Callable[[dict[str, Any], str, Path, EvidenceBundle, NativeConfigs], dict[str, Any]]


def _dispatch_java(
    raw: dict[str, Any],
    request_sha256: str,
    base_dir: Path,
    bundle: EvidenceBundle,
    configs: NativeConfigs,
) -> dict[str, Any]:
    return run_java_bytecode_request(raw, request_sha256, base_dir, bundle, configs.java)


def _dispatch_c_cbmc(
    raw: dict[str, Any],
    request_sha256: str,
    base_dir: Path,
    bundle: EvidenceBundle,
    configs: NativeConfigs,
) -> dict[str, Any]:
    return run_c_cbmc_request(raw, request_sha256, base_dir, bundle, configs.cbmc)


# Closed built-in registry of supported native request kinds (no untrusted dynamic loading)
NATIVE_BACKENDS: dict[str, NativeHandler] = {
    "java-bytecode": _dispatch_java,
    "c-cbmc": _dispatch_c_cbmc,
}

SUPPORTED_REQUEST_KINDS: frozenset[str] = frozenset({"model", *NATIVE_BACKENDS.keys()})
