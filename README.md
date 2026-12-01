# Bluffproof

Test AI-generated code with differential fuzzing against a reference compiled from a formally proven specification.

Coding agents write both implementations and unit tests from the same prompt and assumptions. When those assumptions share a boundary error or state-machine bug, the implementation passes its own tests anyway. Green self-authored tests measure internal agreement, not compliance with an external specification.

Bluffproof breaks that loop with an independent, machine-checked reference:

1. A human reviews and freezes a compact specification and theorem contract.
2. Lean 4 and standalone kernel replay via `leanchecker` check the formal proofs.
3. The specification compiles into a standalone NDJSON reference binary (`bluffproof-oracle`).
4. Implementations under test are checked against that reference through property-based differential fuzzing, locally and in CI.
5. Pull requests receive a sticky verification scorecard.

Across 36 canonical RFC and distributed-systems specifications, this repository checks 316 zero-`sorry` Lean theorems, 139 build-time `example` cases, `108,000+` property-based differential fuzz cases, and 44 shared wire fixtures (42 rejections and 2 accepted edge cases) across Rust, TypeScript, and Python.

## Assurance Boundary

The formal and empirical layers prove different things.

- **Formally proven.** `lake build --wfail`, the forbidden-construct scanner, standalone kernel replay (`lake env leanchecker`), and the `.olean` plus `#print axioms` audit establish that the 36 models in [formal/Specs/](formal/Specs) satisfy their stated theorems relative to Lean's kernel and the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders. The `.olean` check also rejects `@[implemented_by]`, `@[extern]`, user `axiom`, `opaque`, and `unsafe` declarations.
- **Empirically tested and trusted boundaries.** `proptest` (Rust), `fast-check` (TypeScript), and `hypothesis` (Python) compare the implementations under test against `bluffproof-oracle` across finite samples of generated inputs and shared fixtures. Every suite must invoke `BLUFFPROOF_ORACLE_BIN` during its run so ordinary passing unit tests cannot pass `Oracle Parity`. Finite differential testing finds behavioral divergences without formally proving implementations correct. Furthermore, [OracleWire.lean](formal/Specs/OracleWire.lean) and [Main.lean](formal/Main.lean) carry no formal theorems (they are tested through fixtures and differential cases), theorems check human-selected properties rather than total equivalence, and Lean's compiler and native runtime remain part of the trusted computing base.
- **Implemented vs planned.** This repository implements the `bluffproof` CLI (`verify`, `doctor`, `toolchain`, `init`), the root composite GitHub Action ([action.yml](action.yml)), and the 36-spec corpus in Lean 4, Rust, TypeScript, and Python. `bluffproof verify` detects and runs Go `rapid` suites when a `go.mod` exists, though this repository does not include Go spec implementations. Tagged GitHub Action releases (`v1`), registry packages (`crates.io`, `npm`, `PyPI`), and a repository `LICENSE` file are not published yet.

## Install and Run Locally

Prerequisites are Rust `1.88+`, Node `20.11+`, Python `3.11+`, and `uv`. Repositories using `bluffproof` provide `formal/lakefile.toml` building `bluffproof-oracle` (legacy `spec-oracle` builds remain supported), paired `formal/Specs/<Name>Check.lean` audit modules, and test suites that invoke `BLUFFPROOF_ORACLE_BIN`.

Install Node and Python dependencies in this workspace, provision the pinned workspace-local Lean 4 toolchain from [formal/lean-toolchain](formal/lean-toolchain), inspect prerequisites with `doctor`, and install `bluffproof` into `~/.cargo/bin`:

```sh
npm ci
uv venv .venv && uv pip install --python .venv/bin/python -e ".[dev]"
cargo run --locked -p bluffproof -- toolchain --local
cargo run --locked -p bluffproof -- doctor
mise run install-cli
```

Available CLI subcommands:

- `bluffproof doctor` checks `lake`, `cargo`, `node`, `vitest`, `pytest`, and `go`.
- `bluffproof toolchain [--local]` installs `elan` and the pinned Lean version from [formal/lean-toolchain](formal/lean-toolchain).
- `bluffproof verify` runs the five-stage pipeline (`Forbidden Scan`, `Lake Build`, `Kernel Check`, `Axiom Audit`, `Oracle Parity`) with optional `--format human|json|markdown|pr-comment`, `--output`, `--json-output`, `--comment-marker`, `--spec`, and `--require-suites`.
- `bluffproof init --name 37-my-spec` scaffolds a new `specs/<slug>.md` contract, `formal/Specs/<Pascal>.lean` module, and paired `formal/Specs/<Pascal>Check.lean` audit file.

Run all static gates (`cargo fmt --check`, `cargo clippy --workspace --all-targets --all-features -- -D warnings`, `tsc --noEmit`, `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`) alongside full Lean and polyglot differential verification:

```sh
mise run check
```

Equivalent shortcuts are defined in [mise.toml](mise.toml), [justfile](justfile), and [scripts/verify-specs.sh](scripts/verify-specs.sh):

```sh
bluffproof verify
mise run verify-specs
mise run pr-comment
just check
./scripts/verify-specs.sh --format json --json-output report.json
```

Override oracle binary detection with `BLUFFPROOF_ORACLE_BIN` (`LEAN_ORACLE_BIN` remains supported for backward compatibility) when testing an alternate compiled binary:

```sh
printf '%s\n' '{"spec":"token-bucket","input":{"config":{"capacity":10,"initialTokens":4,"refillPerMs":2,"initialTimeMs":100},"requests":[{"requestId":1,"timestampMs":102,"cost":6}]}}' \
  | "${BLUFFPROOF_ORACLE_BIN:-./formal/.lake/build/bin/bluffproof-oracle}"
```

## GitHub Actions Integration

This repository's own workflow in [ci.yml](.github/workflows/ci.yml) runs static checks and invokes the root composite Action with `uses: ./`.

Once a `v1` release tag is published on [https://github.com/minikin/bluffproof](https://github.com/minikin/bluffproof), external repositories can run Bluffproof in pull requests with `uses: minikin/bluffproof@v1`. Until `v1` is tagged, pin a pushed commit SHA from `minikin/bluffproof`:

```yaml
name: Bluffproof

on:
  push:
    branches: [main]
  pull_request:

permissions:
  contents: read
  pull-requests: write

jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          persist-credentials: false
      - uses: dtolnay/rust-toolchain@stable
      - uses: actions/setup-node@v4
        with:
          node-version: "22"
          cache: "npm"
      - run: npm ci
      - uses: astral-sh/setup-uv@v5
      - run: |
          uv venv .venv
          uv pip install --python .venv/bin/python -e ".[dev]"
      - uses: minikin/bluffproof@v1 # Planned tag; use a pushed commit SHA before v1 is released
        with:
          require-suites: "true"
          github-token: ${{ secrets.GITHUB_TOKEN }}
```

The composite Action caches `~/.elan` and `formal/.lake`, runs `bluffproof verify --format pr-comment`, writes the scorecard to `$GITHUB_STEP_SUMMARY`, and maintains one sticky bot PR comment anchored by `<!-- bluffproof-report -->` (updating legacy `<!-- lean-spec-report -->` bot comments in place and skipping cleanly on HTTP 403 or 404 fork tokens). `BLUFFPROOF_COMMIT_SHA` and `BLUFFPROOF_RUN_URL` override footer metadata, with `LEAN_SPEC_COMMIT_SHA` and `LEAN_SPEC_RUN_URL` kept as compatibility fallbacks.

Sample PR scorecard excerpt on a clean 36-spec verification run (full comments also append the collapsible 36-spec matrix and footer):

```markdown
<!-- bluffproof-report -->
### ✅ Bluffproof verified · 36 of 36 specs

<kbd>✓ Forbidden Scan</kbd> → <kbd>✓ Lake Build</kbd> → <kbd>✓ Kernel Check</kbd> → <kbd>✓ Axiom Audit</kbd> → <kbd>✓ Oracle Parity</kbd> ∎

| Scorecard | Result | Evidence |
| :--- | ---: | :--- |
| **Specs verified** | **36 / 36** | `████████████` 100% · 13 domains |
| **Theorems audited** | **316** | 0 `sorry` · 0 of 36 specs axiom-free · `Quot.sound` in 36 · `propext` in 36 · `Classical.choice` in 28 |
| **Checked examples** | **139** | worked `example` cases, checked at build time |
| **Differential suites** | **3 / 3** | ✓ Rust `proptest` 7.1s · ✓ TypeScript `fast-check` 3.2s · ✓ Python `hypothesis` 42.1s |
```

## Multiplexed NDJSON Reference Contract

[Main.lean](formal/Main.lean) serves one JSON reply per `stdin` line and flushes `stdout` immediately.

- Envelope requests accept `{"spec": "<slug>", "input": <object>}` across all 36 specifications (`01-token-bucket` or `token-bucket` through `36-interval-merge` or `interval-merge`).
- Bare `{"config": ..., "requests": ...}` payloads route directly to `Specs.TokenBucket` for backward compatibility.
- Wire entry points across Lean ([OracleWire.lean](formal/Specs/OracleWire.lean)), Rust (`bluffproof_specs::wire`), TypeScript ([wire.ts](ts/wire.ts)), and Python ([wire.py](py/bluffproof_specs/wire.py)) enforce canonical unsigned integers in `0 .. 9007199254740991`, reject floats, exponents, `-0`, unpaired UTF-16 surrogates, duplicate keys, positional struct arrays, and object-tagged unit enums, and require exact JSON key sets.
- Malformed JSON, unknown keys, unknown spec names, and blank lines emit `{"error": "<message>"}` on `stdout` without terminating the oracle process.

## Repository Layout

| Path | Role |
| --- | --- |
| `crates/bluffproof` | `bluffproof` CLI (`verify`, `doctor`, `toolchain`, `init`), raw-string-aware literal scanner, `.olean` constant and theorem inventory cross-check, `leanchecker` runner, and PR scorecard formatter |
| `action.yml`, `actions/bluffproof/` | Root composite GitHub Action and [upsert-comment.mjs](actions/bluffproof/upsert-comment.mjs) bot-owned sticky comment updater covered by [upsert_comment.test.ts](tests/upsert_comment.test.ts) |
| `formal/` | Lean 4.36.0 workspace ([lakefile.toml](formal/lakefile.toml), [OracleWire.lean](formal/Specs/OracleWire.lean), [Specs.lean](formal/Specs.lean), [Main.lean](formal/Main.lean), and 72 `Specs/*.lean` proof and `*Check.lean` audit files) that builds `bluffproof-oracle` |
| `src/`, `ts/`, `py/bluffproof_specs/` | Spec implementations and strict JSON wire validators for `bluffproof-specs` in Rust, TypeScript, and Python |
| `tests/` | Single-process differential oracle harnesses covering `01-token-bucket` (`lean_oracle_token_bucket.rs`, `lean_oracle_token_bucket.test.ts`, `test_lean_oracle_token_bucket.py`), specs `02` through `36` (`lean_oracle_corpus.rs`, `lean_oracle_corpus.test.ts`, `test_lean_oracle_corpus.py`), shared oracle resolvers (`oracle_support/`, `oracle_bin.ts`, `strict_json_eq.py`), per-spec property generators (`corpus_support/`, `corpus_ts_specs/`, `corpus_py_specs/`), and [shared_wire_rejections.json](tests/fixtures/shared_wire_rejections.json) |
| `.github/workflows/ci.yml`, `mise.toml`, `justfile` | Local and CI verification entrypoints |

## Specification Catalog (36 Specs)

| # | Spec | Lean Module | Theorems | Examples |
| --- | --- | --- | --- | --- |
| 01 | [Token Bucket Rate Limiter](specs/01-token-bucket.md) | `Specs.TokenBucket` | 15 | 5 |
| 02 | [ITU-T I.371 Leaky Bucket](specs/02-leaky-bucket.md) | `Specs.LeakyBucket` | 8 | 3 |
| 03 | [Generic Cell Rate Algorithm](specs/03-gcra.md) | `Specs.Gcra` | 8 | 3 |
| 04 | [Sliding Window Counter](specs/04-sliding-window.md) | `Specs.SlidingWindow` | 8 | 3 |
| 05 | [Circuit Breaker State Machine](specs/05-circuit-breaker.md) | `Specs.CircuitBreaker` | 11 | 4 |
| 06 | [RFC 5681 AIMD and Backoff](specs/06-aimd-backoff.md) | `Specs.AimdBackoff` | 7 | 4 |
| 07 | [RFC 4632 IPv4 CIDR Arithmetic](specs/07-ipv4-cidr.md) | `Specs.Ipv4Cidr` | 9 | 4 |
| 08 | [SemVer 2.0.0 Comparator and Caret Matcher](specs/08-semver.md) | `Specs.Semver` | 13 | 4 |
| 09 | [DWARF Canonical Unsigned LEB128](specs/09-leb128.md) | `Specs.Leb128` | 12 | 4 |
| 10 | [RFC 3629 UTF-8 Validator](specs/10-utf8-validator.md) | `Specs.Utf8Validator` | 11 | 6 |
| 11 | [RFC 6901 JSON Pointer](specs/11-json-pointer.md) | `Specs.JsonPointer` | 9 | 4 |
| 12 | [RFC 7396 JSON Merge Patch](specs/12-json-merge-patch.md) | `Specs.JsonMergePatch` | 7 | 2 |
| 13 | [Lamport Logical Clock](specs/13-lamport-clock.md) | `Specs.LamportClock` | 8 | 3 |
| 14 | [Vector Clock](specs/14-vector-clock.md) | `Specs.VectorClock` | 10 | 4 |
| 15 | [Raft Leader Election Vote Safety](specs/15-raft-vote.md) | `Specs.RaftVote` | 9 | 4 |
| 16 | [Two-Phase Commit Coordinator](specs/16-two-phase-commit.md) | `Specs.TwoPhaseCommit` | 9 | 4 |
| 17 | [Fenced Distributed Lease Lock](specs/17-lease-lock.md) | `Specs.LeaseLock` | 14 | 4 |
| 18 | [Monotonic 53-Bit Snowflake ID](specs/18-snowflake-id.md) | `Specs.SnowflakeId` | 10 | 3 |
| 19 | [G-Counter CRDT](specs/19-g-counter.md) | `Specs.GCounter` | 10 | 4 |
| 20 | [PN-Counter CRDT](specs/20-pn-counter.md) | `Specs.PnCounter` | 6 | 4 |
| 21 | [LWW-Register CRDT](specs/21-lww-register.md) | `Specs.LwwRegister` | 7 | 4 |
| 22 | [2P-Set CRDT](specs/22-two-phase-set.md) | `Specs.TwoPhaseSet` | 8 | 4 |
| 23 | [OR-Set CRDT](specs/23-or-set.md) | `Specs.OrSet` | 8 | 3 |
| 24 | [MV-Register CRDT](specs/24-mv-register.md) | `Specs.MvRegister` | 7 | 3 |
| 25 | [Bounded LRU Cache](specs/25-lru-cache.md) | `Specs.LruCache` | 7 | 3 |
| 26 | [Bounded LFU Cache](specs/26-lfu-cache.md) | `Specs.LfuCache` | 6 | 4 |
| 27 | [Smooth Weighted Round-Robin](specs/27-smooth-wrr.md) | `Specs.SmoothWrr` | 6 | 3 |
| 28 | [Earliest-Deadline-First Scheduler](specs/28-edf-scheduler.md) | `Specs.EdfScheduler` | 6 | 4 |
| 29 | [Consistent Hash Ring Lookup](specs/29-consistent-hash.md) | `Specs.ConsistentHash` | 9 | 5 |
| 30 | [Bounded FIFO Ring Buffer](specs/30-ring-buffer.md) | `Specs.RingBuffer` | 7 | 4 |
| 31 | [ISO/IEC 7812 Luhn Checksum](specs/31-luhn-checksum.md) | `Specs.LuhnChecksum` | 9 | 4 |
| 32 | [RFC 9110 Single Byte-Range Resolver](specs/32-http-byte-range.md) | `Specs.HttpByteRange` | 10 | 6 |
| 33 | [IAM-Style RBAC Policy Evaluator](specs/33-rbac-policy.md) | `Specs.RbacPolicy` | 8 | 4 |
| 34 | [RFC 6238 TOTP Drift Window](specs/34-totp-window.md) | `Specs.TotpWindow` | 8 | 5 |
| 35 | [Atomic Double-Entry Ledger](specs/35-double-entry-ledger.md) | `Specs.DoubleEntryLedger` | 10 | 3 |
| 36 | [Half-Open Interval Merge](specs/36-interval-merge.md) | `Specs.IntervalMerge` | 6 | 4 |
