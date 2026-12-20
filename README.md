# SProof v1.1

Independent software verification engine implementing wire format 2 (`sproof 1.1.0`).

## Architecture

- `sproof/cli.py` — Bounded UTF-8 JSON CLI (`sproof --version`, `sproof check <request|-> --evidence-dir <dir>`), staging, exit codes (`0`..`4`), and evidence bundle creation.
- `sproof/model.py` — Closed-schema request validation, typed expression AST, direct arbitrary-precision evaluator, and query construction.
- `sproof/exact.py` — Offline exact finite partition planner, deterministic scan, witness completion, and shared work budget tracking.
- `sproof/smt.py` — Deterministic `QF_LIA` SMT-LIB2 encoder, `cvc5` subprocess adapter, restricted S-expression model parser with independent replay validation, and `Carcara` Alethe certificate checking (using pinned `sproof/qf_lia.rare` rules).
- `sproof/java.py` — Staged, read-only JAR preflight (digest/path/archive/class-shadowing/bytecode capability checks), pinned `JBMC` property inventory, bounded verification with unwinding assertions, and independent reachability verification.
- `sproof/engine.py` — Shared feasibility, method selection (`auto`, `exact`, `smt`, `certified-smt`), and normalized result contracts.
- `sproof/evidence.py` — Strict JSON parser, canonical SHA-256 digests (`requestSha256`, `claimSha256`), and fail-closed evidence verification.

## Usage

```bash
python3 -m sproof --version
python3 -m sproof check examples/ccre-group.json --evidence-dir ./run-001
python3 -m sproof check - --evidence-dir ./run-002 < examples/weak-contract.json
```

External tools are configured via trusted local environment variables (never from request files):

- `SPROOF_CVC5_BIN` — path to pinned `cvc5` binary
- `SPROOF_CARCARA_BIN` — path to pinned `carcara` binary
- `SPROOF_JBMC_BIN` — path to pinned `jbmc` binary
- `SPROOF_JBMC_MODELS_CP` — optional path-separated JBMC model JARs (`core-models.jar`, `cprover-api.jar`)

Exact mode (`"mode": "exact"`) requires no external tools and runs completely offline.

## Verification & Conformance

```bash
SPROOF_CVC5_BIN=$PWD/.toolchain/cvc5/cvc5-macOS-arm64-static/bin/cvc5 \
SPROOF_CARCARA_BIN=$HOME/.cargo/bin/carcara \
SPROOF_JBMC_BIN=/opt/homebrew/bin/jbmc \
python3 -m unittest discover -s tests -v
```

Exact pinned tool versions and SHA-256 digests used for release testing are recorded in `toolchain-manifest.json`.
