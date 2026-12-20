"""Canonical digests, strict JSON parsing, limits, and evidence bundle management."""

from __future__ import annotations

import hashlib
import json
import os
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from sproof import MODEL_SEMANTICS_VERSION, NATIVE_SEMANTICS_VERSION, WIRE_VERSION

# §5.1 Safe interoperable integer bounds (IEEE-754 safe integer range)
SAFE_INT_MIN = -9007199254740991
SAFE_INT_MAX = 9007199254740991

# §9 Reproducibility, resource limits and process safety defaults
MAX_REQUEST_BYTES = 1024 * 1024  # 1 MiB
MAX_JSON_DEPTH = 128
MAX_VARIABLES = 64
MAX_ASSUMPTIONS = 128
MAX_OBLIGATIONS = 128
MAX_EXPR_DEPTH = 48
MAX_EXPR_TOTAL_NODES = 8192

EXACT_MAX_CELLS_PER_QUERY = 65_536
EXACT_MAX_WORK_PER_QUERY = 5_000_000
EXACT_MAX_AGGREGATE_WORK = 20_000_000

SMT_TIMEOUT_PER_INVOCATION_S = 10.0
SMT_TIMEOUT_AGGREGATE_S = 60.0
SMT_MEMORY_LIMIT_BYTES = 512 * 1024 * 1024  # 512 MiB

NATIVE_UNWIND_MIN = 1
NATIVE_UNWIND_MAX = 128
NATIVE_TIMEOUT_AGGREGATE_S = 120.0
NATIVE_MEMORY_LIMIT_BYTES = 2 * 1024 * 1024 * 1024  # 2 GiB

MAX_ARTIFACT_BYTES = 64 * 1024 * 1024  # 64 MiB per retained tool artifact
MAX_TOTAL_OUTPUT_BYTES = 256 * 1024 * 1024  # 256 MiB total output
MAX_NATIVE_JAR_COMPRESSED_BYTES = 64 * 1024 * 1024  # 64 MiB each
MAX_NATIVE_JAR_EXPANDED_BYTES = 256 * 1024 * 1024  # 256 MiB total

# Stable request error codes (§8.3)
REQUEST_ERROR_CODES = frozenset({
    "io",
    "json",
    "version",
    "shape",
    "limit",
    "domain",
    "duplicate_id",
    "unbound",
    "operator",
    "arity",
    "type",
    "path",
    "digest",
})

# Stable unknown/unsupported reasons (§8.3)
STABLE_REASONS = frozenset({
    "empty_domain",
    "assumptions_unknown",
    "exact_fragment",
    "nonlinear",
    "missing_tool",
    "cell_limit",
    "work_limit",
    "timeout",
    "resource_limit",
    "solver_unknown",
    "tool_error",
    "malformed_output",
    "certificate_unverified",
    "unsupported_bytecode",
    "unresolved_dependency",
    "property_missing",
    "assertion_unreachable",
    "reachability_unknown",
    "unwind_incomplete",
    "safety_failure",
    "not_run_budget",
})


class RequestError(Exception):
    """Input cannot be read, decoded, or validated (exit 3)."""

    def __init__(self, code: str, path: str, message: str) -> None:
        if code not in REQUEST_ERROR_CODES:
            raise ValueError(f"Unknown request error code: {code}")
        super().__init__(message)
        self.code = code
        self.path = path
        self.message = message

    def to_response(self) -> dict[str, Any]:
        return {
            "version": WIRE_VERSION,
            "error": {
                "code": self.code,
                "path": self.path,
                "message": self.message,
            },
        }


class InternalIntegrityError(Exception):
    """Internal integrity failure (exit 4)."""

    def __init__(self, message: str, path: str = "") -> None:
        super().__init__(message)
        self.code = "internal"
        self.path = path
        self.message = message

    def to_response(self) -> dict[str, Any]:
        return {
            "version": WIRE_VERSION,
            "error": {
                "code": "internal",
                "path": self.path,
                "message": self.message,
            },
        }


def escape_json_pointer(token: str) -> str:
    return token.replace("~", "~0").replace("/", "~1")


def join_pointer(base: str, segment: str | int) -> str:
    seg = str(segment) if isinstance(segment, int) else escape_json_pointer(segment)
    return f"{base}/{seg}"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    """Canonical compact UTF-8 JSON without trailing newline, sorted keys, ASCII-escaped."""
    text = json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    )
    return text.encode("utf-8")


def model_claim_sha256(
    variables_raw: dict[str, Any],
    assumptions_raw: list[Any],
    obligation_raw: dict[str, Any],
) -> str:
    """Compute canonical claimSha256 for a model obligation (§8.1)."""
    payload: dict[str, Any] = {
        "semantics": MODEL_SEMANTICS_VERSION,
        "variables": variables_raw,
        "assumptions": assumptions_raw,
        "claim": obligation_raw["claim"],
    }
    if obligation_raw["claim"] in ("always", "possible"):
        payload["expr"] = obligation_raw["expr"]
    else:
        payload["left"] = obligation_raw["left"]
        payload["right"] = obligation_raw["right"]
    return sha256_bytes(canonical_json_bytes(payload))


def native_claim_sha256(
    harness_sha256: str,
    entry_class: str,
    unwind: int,
    obligation_raw: dict[str, Any],
) -> str:
    """Compute canonical claimSha256 for a native java-bytecode obligation (§8.1)."""
    payload = {
        "semantics": NATIVE_SEMANTICS_VERSION,
        "harnessSha256": harness_sha256,
        "entryClass": entry_class,
        "unwind": unwind,
        "obligation": {
            "assertionId": obligation_raw["assertionId"],
            "domainNote": obligation_raw["domainNote"],
        },
    }
    return sha256_bytes(canonical_json_bytes(payload))


@dataclass(frozen=True)
class JsonFloatToken:
    """Sentinel wrapper for JSON numbers that are not decimal integer tokens (e.g. 1.0 or 1e2)."""

    raw: str


_INT_TOKEN_RE = re.compile(r"^-?(?:0|[1-9][0-9]*)$")
_NUM_TOKEN_RE = re.compile(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?")
_WHITESPACE_RE = re.compile(r"[ \t\r\n]*")
_HEX4_RE = re.compile(r"[0-9a-fA-F]{4}")


class _StrictJsonParser:
    """Strict RFC 8259 JSON parser enforcing depth, no duplicate keys, no NaN/Inf, exact int tokens."""

    def __init__(self, text: str, max_depth: int = MAX_JSON_DEPTH) -> None:
        self.text = text
        self.n = len(text)
        self.pos = 0
        self.max_depth = max_depth

    def _skip_ws(self) -> None:
        m = _WHITESPACE_RE.match(self.text, self.pos)
        if m:
            self.pos = m.end()

    def parse(self) -> Any:
        self._skip_ws()
        if self.pos >= self.n:
            raise RequestError("json", "", "Empty JSON input.")
        value = self._parse_value("", 0)
        self._skip_ws()
        if self.pos != self.n:
            raise RequestError("json", "", f"Trailing bytes after JSON document at offset {self.pos}.")
        return value

    def _parse_value(self, pointer: str, depth: int) -> Any:
        self._skip_ws()
        if self.pos >= self.n:
            raise RequestError("json", pointer, "Unexpected end of JSON input.")
        ch = self.text[self.pos]
        if ch == "{":
            if depth + 1 > self.max_depth:
                raise RequestError("limit", pointer, f"JSON nesting exceeds maximum depth of {self.max_depth}.")
            return self._parse_object(pointer, depth + 1)
        if ch == "[":
            if depth + 1 > self.max_depth:
                raise RequestError("limit", pointer, f"JSON nesting exceeds maximum depth of {self.max_depth}.")
            return self._parse_array(pointer, depth + 1)
        if ch == '"':
            return self._parse_string(pointer)
        if ch == "t":
            if self.text.startswith("true", self.pos):
                self.pos += 4
                return True
            raise RequestError("json", pointer, "Invalid JSON literal.")
        if ch == "f":
            if self.text.startswith("false", self.pos):
                self.pos += 5
                return False
            raise RequestError("json", pointer, "Invalid JSON literal.")
        if ch == "n":
            if self.text.startswith("null", self.pos):
                self.pos += 4
                return None
            raise RequestError("json", pointer, "Invalid JSON literal.")
        if ch == "-" or ("0" <= ch <= "9"):
            return self._parse_number(pointer)
        raise RequestError("json", pointer, f"Unexpected character {ch!r} at offset {self.pos}.")

    def _parse_object(self, pointer: str, depth: int) -> dict[str, Any]:
        self.pos += 1  # consume '{'
        self._skip_ws()
        result: dict[str, Any] = {}
        if self.pos < self.n and self.text[self.pos] == "}":
            self.pos += 1
            return result
        while True:
            self._skip_ws()
            if self.pos >= self.n or self.text[self.pos] != '"':
                raise RequestError("json", pointer, "Expected string key in JSON object.")
            key = self._parse_string(pointer)
            child_ptr = join_pointer(pointer, key)
            if key in result:
                raise RequestError("json", child_ptr, f"Duplicate JSON key {key!r}.")
            self._skip_ws()
            if self.pos >= self.n or self.text[self.pos] != ":":
                raise RequestError("json", child_ptr, "Expected ':' after object key.")
            self.pos += 1
            val = self._parse_value(child_ptr, depth)
            result[key] = val
            self._skip_ws()
            if self.pos >= self.n:
                raise RequestError("json", pointer, "Unterminated JSON object.")
            ch = self.text[self.pos]
            if ch == "}":
                self.pos += 1
                return result
            if ch == ",":
                self.pos += 1
                continue
            raise RequestError("json", pointer, f"Expected ',' or '}}' in JSON object, got {ch!r}.")

    def _parse_array(self, pointer: str, depth: int) -> list[Any]:
        self.pos += 1  # consume '['
        self._skip_ws()
        result: list[Any] = []
        if self.pos < self.n and self.text[self.pos] == "]":
            self.pos += 1
            return result
        idx = 0
        while True:
            child_ptr = join_pointer(pointer, idx)
            val = self._parse_value(child_ptr, depth)
            result.append(val)
            idx += 1
            self._skip_ws()
            if self.pos >= self.n:
                raise RequestError("json", pointer, "Unterminated JSON array.")
            ch = self.text[self.pos]
            if ch == "]":
                self.pos += 1
                return result
            if ch == ",":
                self.pos += 1
                continue
            raise RequestError("json", pointer, f"Expected ',' or ']' in JSON array, got {ch!r}.")

    def _parse_string(self, pointer: str) -> str:
        self.pos += 1  # consume '"'
        out: list[str] = []
        while self.pos < self.n:
            ch = self.text[self.pos]
            if ch == '"':
                self.pos += 1
                return "".join(out)
            if ch == "\\":
                self.pos += 1
                if self.pos >= self.n:
                    raise RequestError("json", pointer, "Unterminated escape sequence in string.")
                esc = self.text[self.pos]
                self.pos += 1
                if esc == '"':
                    out.append('"')
                elif esc == "\\":
                    out.append("\\")
                elif esc == "/":
                    out.append("/")
                elif esc == "b":
                    out.append("\b")
                elif esc == "f":
                    out.append("\f")
                elif esc == "n":
                    out.append("\n")
                elif esc == "r":
                    out.append("\r")
                elif esc == "t":
                    out.append("\t")
                elif esc == "u":
                    hex_str = self.text[self.pos : self.pos + 4]
                    if len(hex_str) != 4 or not _HEX4_RE.fullmatch(hex_str):
                        raise RequestError("json", pointer, "Invalid \\uXXXX escape in string.")
                    self.pos += 4
                    code = int(hex_str, 16)
                    if 0xD800 <= code <= 0xDBFF:
                        # High surrogate: must be followed by low surrogate
                        if self.text[self.pos : self.pos + 2] == "\\u":
                            low_hex = self.text[self.pos + 2 : self.pos + 6]
                            if len(low_hex) == 4 and _HEX4_RE.fullmatch(low_hex):
                                low = int(low_hex, 16)
                                if 0xDC00 <= low <= 0xDFFF:
                                    self.pos += 6
                                    code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)
                                    out.append(chr(code))
                                    continue
                        raise RequestError("json", pointer, "Unpaired UTF-16 high surrogate in string.")
                    if 0xDC00 <= code <= 0xDFFF:
                        raise RequestError("json", pointer, "Unpaired UTF-16 low surrogate in string.")
                    out.append(chr(code))
                else:
                    raise RequestError("json", pointer, f"Invalid escape character \\{esc} in string.")
            elif ord(ch) < 0x20:
                raise RequestError("json", pointer, "Unescaped control character in JSON string.")
            else:
                out.append(ch)
                self.pos += 1
        raise RequestError("json", pointer, "Unterminated JSON string.")

    def _parse_number(self, pointer: str) -> int | JsonFloatToken:
        m = _NUM_TOKEN_RE.match(self.text, self.pos)
        if not m:
            raise RequestError("json", pointer, "Invalid JSON number.")
        raw = m.group(0)
        self.pos = m.end()
        # Reject trailing number characters like leading zero followed by digit (e.g., 01)
        if self.pos < self.n and self.text[self.pos] in "0123456789.eE+-":
            raise RequestError("json", pointer, f"Invalid JSON number syntax near {raw!r}.")
        if _INT_TOKEN_RE.fullmatch(raw):
            # Guard against huge integer DoS before int() conversion
            if len(raw) > 25:
                raise RequestError(
                    "domain",
                    pointer,
                    f"Integer literal exceeds interoperable range [{SAFE_INT_MIN}, {SAFE_INT_MAX}].",
                )
            return int(raw)
        return JsonFloatToken(raw=raw)


def parse_strict_json(raw_bytes: bytes) -> Any:
    """Decode UTF-8 and strictly parse JSON according to SProof v1.1 §4 and §9."""
    if len(raw_bytes) > MAX_REQUEST_BYTES:
        raise RequestError(
            "limit",
            "",
            f"Request size {len(raw_bytes)} bytes exceeds limit of {MAX_REQUEST_BYTES} bytes.",
        )
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise RequestError("json", "", f"Invalid UTF-8 input: {exc}") from exc
    return _StrictJsonParser(text, max_depth=MAX_JSON_DEPTH).parse()


class EvidenceBundle:
    """Manages an isolated, bounded evidence output directory."""

    def __init__(self, evidence_dir: Path, input_path: Path | None = None) -> None:
        self.root = self._prepare_directory(evidence_dir, input_path)
        self._artifacts: dict[str, str] = {}  # rel_path -> sha256
        self._total_bytes = 0

    @staticmethod
    def _prepare_directory(evidence_dir: Path, input_path: Path | None) -> Path:
        if evidence_dir.is_symlink():
            raise RequestError("path", "", "Evidence directory must not be a symlink.")
        resolved = evidence_dir.resolve()
        if input_path is not None:
            try:
                input_resolved = input_path.resolve()
            except OSError as exc:
                raise RequestError("path", "", f"Cannot resolve input path: {exc}") from exc
            if input_resolved == resolved or resolved in input_resolved.parents:
                raise RequestError(
                    "path",
                    "",
                    "Evidence directory must be outside the input file path.",
                )
        if evidence_dir.exists():
            if not evidence_dir.is_dir():
                raise RequestError("path", "", "Evidence path exists and is not a directory.")
            try:
                entries = list(evidence_dir.iterdir())
            except OSError as exc:
                raise RequestError("io", "", f"Cannot inspect evidence directory: {exc}") from exc
            if entries:
                raise RequestError("path", "", "Evidence directory must be empty.")
            if not os.access(evidence_dir, os.W_OK):
                raise RequestError("io", "", "Evidence directory is not writable.")
        else:
            try:
                evidence_dir.mkdir(parents=True, exist_ok=False)
            except OSError as exc:
                raise RequestError("io", "", f"Cannot create evidence directory: {exc}") from exc
        return evidence_dir.resolve()

    def write_artifact(self, rel_path: str, data: bytes, *, index: bool = True) -> dict[str, str]:
        """Write an artifact safely inside the evidence directory and record its digest."""
        if not rel_path or rel_path.startswith("/") or "\\" in rel_path:
            raise InternalIntegrityError(f"Invalid artifact relative path: {rel_path!r}")
        parts = Path(rel_path).parts
        if any(p in ("", ".", "..") for p in parts):
            raise InternalIntegrityError(f"Unsafe artifact relative path: {rel_path!r}")
        if rel_path in self._artifacts:
            raise InternalIntegrityError(f"Artifact path collision: {rel_path!r}")
        if len(data) > MAX_ARTIFACT_BYTES:
            raise InternalIntegrityError(
                f"Artifact {rel_path!r} size {len(data)} exceeds limit of {MAX_ARTIFACT_BYTES} bytes."
            )
        if self._total_bytes + len(data) > MAX_TOTAL_OUTPUT_BYTES:
            raise InternalIntegrityError(
                f"Total evidence output exceeds limit of {MAX_TOTAL_OUTPUT_BYTES} bytes."
            )
        target = (self.root / rel_path).resolve()
        if self.root not in target.parents:
            raise InternalIntegrityError(f"Artifact path escapes evidence directory: {rel_path!r}")
        target.parent.mkdir(parents=True, exist_ok=True)
        # Write via temp file and atomic replace, then mark read-only
        tmp = target.with_name(f".{target.name}.tmp.{os.getpid()}")
        try:
            tmp.write_bytes(data)
            os.replace(tmp, target)
            os.chmod(target, 0o444)
        except OSError as exc:
            raise InternalIntegrityError(f"Failed writing artifact {rel_path!r}: {exc}") from exc
        digest = sha256_bytes(data)
        self._total_bytes += len(data)
        if index:
            self._artifacts[rel_path] = digest
        return {"path": rel_path, "sha256": digest}

    def verify_all(self) -> list[dict[str, str]]:
        """Re-hash all indexed artifacts on disk to ensure no mutation occurred."""
        verified: list[dict[str, str]] = []
        for rel_path, expected in self._artifacts.items():
            target = self.root / rel_path
            if not target.exists() or target.is_symlink():
                raise InternalIntegrityError(f"Indexed artifact missing or unsafe: {rel_path!r}")
            actual = sha256_file(target)
            if actual != expected:
                raise InternalIntegrityError(
                    f"Artifact digest changed during execution for {rel_path!r}."
                )
            verified.append({"path": rel_path, "sha256": expected})
        return verified

    def write_result(self, response_bytes: bytes) -> None:
        """Write final result.json once after all artifacts are verified."""
        target = self.root / "result.json"
        if target.exists():
            raise InternalIntegrityError("result.json already exists in evidence directory.")
        tmp = target.with_name(f".result.json.tmp.{os.getpid()}")
        try:
            tmp.write_bytes(response_bytes)
            os.replace(tmp, target)
            os.chmod(target, 0o444)
        except OSError as exc:
            raise InternalIntegrityError(f"Failed writing result.json: {exc}") from exc


def format_witness_value(value: bool | int) -> bool | str:
    """Format model witness values per §5.1: bool as JSON bool, int as canonical decimal string."""
    if isinstance(value, bool):
        return value
    if isinstance(value, int):
        return str(value)
    raise InternalIntegrityError(f"Unexpected witness value type: {type(value).__name__}")


def format_witness(assignment: dict[str, bool | int]) -> dict[str, bool | str]:
    """Return deterministically ordered formatted witness dictionary."""
    return {k: format_witness_value(assignment[k]) for k in sorted(assignment)}
