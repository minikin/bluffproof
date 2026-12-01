# Bluffproof

Test AI-generated code with differential fuzzing against a reference compiled from a formally proven specification.

Coding agents often write both an implementation and its unit tests from the same prompt and assumptions. When those assumptions share a boundary bug or state-machine error, self-authored tests pass anyway.

Bluffproof separates the reference from the code under test. A human reviews a short spec and theorem contract in Lean 4, `leanchecker` replays the compiled proofs, `lake` compiles the model into a standalone NDJSON binary (`bluffproof-oracle`), and property-based fuzzing checks implementations in Rust, TypeScript, Python, or Go against it. Across 36 RFC and distributed-systems specs in this repository, `bluffproof verify` checks 316 zero-`sorry` theorems, 139 build-time `example` cases, `108,000+` generated differential cases, and 44 shared wire fixtures (42 rejections and 2 edge acceptances).

| Stage | What runs | What fails it |
|---|---|---|
| Forbidden Scan | Raw-string-aware scanner over `formal/**/*.lean` | `sorry`, `admit`, `axiom`, `partial` (outside `Main.lean`), `unsafe`, `implemented_by`, `extern`, `opaque`, `native_decide`, `bv_decide`, `set_option`, `run_cmd`, `elab`, `macro`, `syntax`, `initialize`, `+native`, `#eval` |
| Lake Build | `lake build --wfail` | Type errors, failing `example` proofs, compiler warnings |
| Kernel Check | `lake env leanchecker` per spec module | Compiled `.olean` proof rejected by standalone kernel replay |
| Axiom Audit | Compiled `.olean` check and `#print axioms` | Axioms outside `propext`, `Classical.choice`, `Quot.sound`, missing `*Check.lean` entry, or elaborated `@[implemented_by]`, `@[extern]`, `axiom`, `opaque`, `unsafe` |
| Oracle Parity | `cargo test --locked --workspace`, `vitest run`, `pytest`, `go test` | Differential mismatch, crash, or a test runner exiting 0 without calling `BLUFFPROOF_ORACLE_BIN` |

## Use it in your project

You do not depend on a `bluffproof` runtime library. The CLI checks your Lean proofs, compiles `formal/.lake/build/bin/bluffproof-oracle`, and runs your existing test runner with `BLUFFPROOF_ORACLE_BIN` pointing at that binary. Your code under test can come from crates.io, npm, Python packages, or your own modules.

1. Install the `bluffproof` CLI.

   ```bash
   cargo install --locked --git https://github.com/minikin/bluffproof bluffproof
   ```

2. From your repository root (`Cargo.toml`, `package.json`, `pyproject.toml`, or `go.mod`), scaffold `formal/` and your first spec, then install the pinned Lean toolchain.

   ```bash
   bluffproof init --name semver-caret
   bluffproof toolchain --local
   ```

   When `formal/` does not exist yet, `bluffproof init --name <slug>` writes `formal/lean-toolchain`, `formal/lakefile.toml`, `formal/Specs/OracleWire.lean`, `formal/Specs.lean`, `formal/Main.lean`, `specs/<slug>.md`, `formal/Specs/<Pascal>.lean`, and `formal/Specs/<Pascal>Check.lean` without overwriting existing files. Write your model, wire validator, `example` checks, and theorems in `formal/Specs/<Pascal>.lean`, and add `#print axioms` entries to `formal/Specs/<Pascal>Check.lean`.

3. Keep one persistent `BLUFFPROOF_ORACLE_BIN` child process in your property tests (`proptest`, `fast-check`, or `hypothesis`) and compare your implementation against each NDJSON response line. Send one request line per evaluation:

   ```rust
   let bin = std::env::var("BLUFFPROOF_ORACLE_BIN")
       .unwrap_or_else(|_| String::from("formal/.lake/build/bin/bluffproof-oracle"));
   let mut child = std::process::Command::new(bin)
       .stdin(std::process::Stdio::piped())
       .stdout(std::process::Stdio::piped())
       .stderr(std::process::Stdio::null())
       .spawn()?;
   let stdin = child.stdin.as_mut().ok_or("missing oracle stdin")?;
   writeln!(stdin, r#"{{"spec":"semver-caret","input":...}}"#)?;
   // Read one JSON line from child stdout and compare against your library result.
   ```

   See the full persistent harnesses in [oracle_parity.rs](examples/rust-semver/tests/oracle_parity.rs) for Rust, [lru_oracle.test.ts](examples/typescript-lru-cache/tests/lru_oracle.test.ts) for TypeScript, and [test_cidr_acl_oracle.py](examples/python-cidr-acl/tests/test_cidr_acl_oracle.py) for Python.

4. Run all five verification stages locally.

   ```bash
   bluffproof verify --require-suites
   ```

`--require-suites` fails if no `cargo test`, `vitest`, `pytest`, or `go test` suite ran, or if a suite exits 0 without executing `BLUFFPROOF_ORACLE_BIN`.

## Examples

Each directory under `examples/` is a standalone project testing an open-source package against its own Lean 4 spec, `formal/` build, and `1,000`-case differential suite.

| Example | Open-source package | Test harness | Entry files |
|---|---|---|---|
| [examples/rust-semver](examples/rust-semver) | Rust `semver` (`VersionReq`) | `cargo test` (`proptest`, `1,000` cases) | [lib.rs](examples/rust-semver/src/lib.rs), [oracle_parity.rs](examples/rust-semver/tests/oracle_parity.rs) |
| [examples/typescript-lru-cache](examples/typescript-lru-cache) | TypeScript `lru-cache` (`LRUCache`) | `vitest` (`fast-check`, `1,000` cases) | [sessionCache.ts](examples/typescript-lru-cache/src/sessionCache.ts), [lru_oracle.test.ts](examples/typescript-lru-cache/tests/lru_oracle.test.ts) |
| [examples/python-cidr-acl](examples/python-cidr-acl) | Python `netaddr` (`IPNetwork`) | `pytest` (`hypothesis`, `1,000` cases) | [__init__.py](examples/python-cidr-acl/src/cidr_acl/__init__.py), [test_cidr_acl_oracle.py](examples/python-cidr-acl/tests/test_cidr_acl_oracle.py) |

Run any example from its own directory.

```bash
cd examples/rust-semver
bluffproof verify --require-suites
```

Run all three examples together via [verify-examples.sh](scripts/verify-examples.sh).

```bash
mise run verify-examples
```

## Quick start

On a checkout of this repository, prerequisites are Rust `1.88+`, Node `20.11+`, Python `3.11+`, and `uv`. Repositories using `bluffproof` provide `formal/lakefile.toml` building `bluffproof-oracle` (or legacy `spec-oracle`), paired `formal/Specs/<Name>Check.lean` files, and test suites that call `BLUFFPROOF_ORACLE_BIN`.

```bash
# Install Node and Python test dependencies.
npm ci
uv venv .venv && uv pip install --python .venv/bin/python -e ".[dev]"

# Install elan and the pinned Lean toolchain from formal/lean-toolchain into .elan.
cargo run --locked -p bluffproof -- toolchain --local

# Check local prerequisites and run the full pipeline.
cargo run --locked -p bluffproof -- doctor
cargo run --locked -p bluffproof -- verify

# Install bluffproof into ~/.cargo/bin.
mise run install-cli
```

Example terminal output on this repo:

```text
bluffproof verify PASSED: 36/36 specs, 316 theorems, 139 examples (leanprover/lean4:v4.36.0)
  [ok] Rust (7120ms): cargo test --locked --workspace
  [ok] TypeScript (3180ms): ./node_modules/.bin/vitest run
  [ok] Python (41900ms): pytest
```

Query the compiled oracle directly over stdin:

```bash
printf '%s\n' '{"spec":"token-bucket","input":{"config":{"capacity":10,"initialTokens":4,"refillPerMs":2,"initialTimeMs":100},"requests":[{"requestId":1,"timestampMs":102,"cost":6}]}}' \
  | "${BLUFFPROOF_ORACLE_BIN:-./formal/.lake/build/bin/bluffproof-oracle}"
```

```json
{"allowedCount":1,"decisions":[{"effectiveTimeMs":102,"outcome":"allowed","remainingTokens":2,"requestId":1}],"deniedCount":0,"duplicateCount":0,"finalState":{"lastRefillMs":102,"seenIds":[1],"tokens":2}}
```

## Command line

- `bluffproof doctor` checks `lake`, `cargo`, `node`, `vitest`, `pytest`, and `go`.
- `bluffproof toolchain [--local]` installs `elan` and the toolchain pinned in [formal/lean-toolchain](formal/lean-toolchain), into `.elan` with `--local` or `$ELAN_HOME` / `~/.elan` by default.
- `bluffproof verify` runs all five verification stages.
- `bluffproof init --name <slug>` bootstraps `formal/` (`lean-toolchain`, `lakefile.toml`, `Specs/OracleWire.lean`, `Specs.lean`, `Main.lean`) when missing and creates `specs/<slug>.md`, `formal/Specs/<Pascal>.lean`, and `formal/Specs/<Pascal>Check.lean`.

### Flags

| Flag | Default | Purpose |
|---|---|---|
| `--format {human,json,markdown,pr-comment}` | `human` | Output format written to stdout and `--output`. |
| `--output <PATH>` | none | Write rendered report to `<PATH>`. |
| `--json-output <PATH>` | none | Also write the serialized `VerifyReport` JSON to `<PATH>`. |
| `--comment-marker <STR>` | `<!-- bluffproof-report -->` | Single-line HTML marker placed on line 1 of `markdown` and `pr-comment` output. |
| `--spec <FILTER>` | none | Run Lean gates only for modules matching `<FILTER>`. |
| `--require-suites` | off | Fail with exit 1 if no differential test suite runs. |

### Exit codes

| Code | Meaning |
|---|---|
| `0` | All Lean gates and detected suites passed. |
| `1` | Verification failed in a gate or suite (or `--require-suites` found no suite). |
| `2` | Usage error or missing `lake` binary. |

`mise run check` and `just check` run `cargo fmt --check`, `cargo clippy --workspace --all-targets --all-features -- -D warnings`, `tsc --noEmit`, `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`, and `./scripts/verify-specs.sh`. [mise.toml](mise.toml) and [justfile](justfile) also expose `verify-specs`, `verify-examples`, and `pr-comment`.

## Add it to CI

No `v1` tag is cut yet, so external workflows must pin a commit SHA from [https://github.com/minikin/bluffproof](https://github.com/minikin/bluffproof). This repository's own workflow in [ci.yml](.github/workflows/ci.yml) uses `./`.

```yaml
# .github/workflows/bluffproof.yml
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
      - uses: minikin/bluffproof@<commit-sha>
        with:
          require-suites: "true"
          github-token: ${{ secrets.GITHUB_TOKEN }}
```

The composite Action in [action.yml](action.yml) caches `~/.elan` and `formal/.lake`, installs `bluffproof` from its own checkout into an isolated `mktemp` directory, runs `bluffproof verify --format pr-comment`, writes the report to `$GITHUB_STEP_SUMMARY`, and passes the output to [upsert-comment.mjs](actions/bluffproof/upsert-comment.mjs).

On pull requests, `upsertBluffproofComment` finds the bot comment whose first line matches `comment-marker` (or migrates a legacy `<!-- lean-spec-report -->` comment when using the default marker) and updates it in place. Pull requests from forks carry a read-only token, so HTTP 403 or 404 logs a warning without hiding a passing or failing check. Set `BLUFFPROOF_COMMIT_SHA` or `BLUFFPROOF_RUN_URL` to override footer links (`LEAN_SPEC_COMMIT_SHA` and `LEAN_SPEC_RUN_URL` remain fallback aliases).

### Inputs and outputs

| Input | Default | Purpose |
|---|---|---|
| `working-directory` | `.` | Repository directory holding `formal/` |
| `spec` | `""` | Substring filter passed to `--spec` |
| `require-suites` | `"false"` | Pass `--require-suites` when `"true"` |
| `comment` | `"true"` | Post or update the sticky PR comment |
| `comment-marker` | `<!-- bluffproof-report -->` | First-line marker used to find the sticky comment |
| `github-token` | `${{ github.token }}` | Token passed to [upsert-comment.mjs](actions/bluffproof/upsert-comment.mjs) |

| Output | Meaning |
|---|---|
| `status` | `passed` or `failed` |
| `specs-verified` | `specsPassed` from the JSON report |
| `theorems-verified` | `theoremsVerified` from the JSON report |
| `report` | Path to the rendered Markdown report |

Sample PR scorecard on a 36-spec pass (the full comment appends the specification matrix and footer).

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

## What is proven, and what is not

`lake build --wfail`, `scan_forbidden_tokens`, `lake env leanchecker`, and `verify_axiom_output` check that the 36 modules in [formal/Specs/](formal/Specs) establish their theorems under Lean's kernel and standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and no `@[implemented_by]`, `@[extern]`, `axiom`, `opaque`, or `unsafe` declarations.

The Rust, TypeScript, and Python implementations are tested, not proven. Each suite runs against `bluffproof-oracle` across generated inputs and shared fixtures. `verify` wraps `BLUFFPROOF_ORACLE_BIN` in a shim that records invocations, so an ordinary unit-test suite that exits 0 without querying the oracle fails `Oracle Parity`. [OracleWire.lean](formal/Specs/OracleWire.lean) and [Main.lean](formal/Main.lean) carry no formal theorems either, and Lean's compiler and runtime remain in the trusted computing base.

This repo includes Go detection in [verify.rs](crates/bluffproof/src/verify.rs) (running `go test -v ./...` with `RAPID_CHECKS=1000` when `go.mod` exists), though no Go spec implementations live here. External projects do not depend on a published `bluffproof` library package: install the CLI from git or add the GitHub Action, scaffold `formal/`, and spawn `BLUFFPROOF_ORACLE_BIN` from tests.

## Wire protocol

[Main.lean](formal/Main.lean) reads one JSON object per line from `stdin` and flushes one compact JSON reply per line on `stdout`.

- Envelopes use `{"spec": "<slug>", "input": <object>}` for any spec from `01-token-bucket` (`token-bucket`) through `36-interval-merge` (`interval-merge`).
- Bare `{"config": ..., "requests": ...}` objects route directly to `Specs.TokenBucket`.
- [OracleWire.lean](formal/Specs/OracleWire.lean), [wire.rs](src/wire.rs), [wire.ts](ts/wire.ts), and [wire.py](py/bluffproof_specs/wire.py) accept canonical unsigned integers in `0 .. 9007199254740991`, reject floats, exponents, `-0`, unpaired UTF-16 surrogates, duplicate keys, positional arrays for structs, and object-encoded unit enums, and reject missing or unknown fields.
- Malformed input, unknown keys, unknown spec names, and blank lines emit `{"error": "<message>"}` on `stdout` without exiting the oracle process.

## Repository layout

| Path | What it is |
|---|---|
| `crates/bluffproof/` | `bluffproof` CLI (`verify`, `doctor`, `toolchain`, `init`), raw-string scanner, `.olean` audit, `leanchecker` runner, and PR scorecard renderer |
| `examples/` | Standalone projects checking `semver` (Rust), `lru-cache` (TypeScript), and `netaddr` (Python) against Lean 4 oracles |
| `action.yml`, `actions/bluffproof/` | Root composite GitHub Action and [upsert-comment.mjs](actions/bluffproof/upsert-comment.mjs), tested by [upsert_comment.test.ts](tests/upsert_comment.test.ts) |
| `formal/` | Lean 4.36.0 workspace ([lakefile.toml](formal/lakefile.toml), [OracleWire.lean](formal/Specs/OracleWire.lean), [Main.lean](formal/Main.lean), 36 spec files, 36 `*Check.lean` audit files) building `bluffproof-oracle` |
| `src/`, `ts/`, `py/bluffproof_specs/` | Spec implementations and wire validators for `bluffproof-specs` in Rust, TypeScript, and Python |
| `tests/` | Single-process harnesses ([lean_oracle_token_bucket.rs](tests/lean_oracle_token_bucket.rs), [lean_oracle_token_bucket.test.ts](tests/lean_oracle_token_bucket.test.ts), [test_lean_oracle_token_bucket.py](tests/test_lean_oracle_token_bucket.py), [lean_oracle_corpus.rs](tests/lean_oracle_corpus.rs), [lean_oracle_corpus.test.ts](tests/lean_oracle_corpus.test.ts), [test_lean_oracle_corpus.py](tests/test_lean_oracle_corpus.py)), shared oracle resolvers, generators, and [shared_wire_rejections.json](tests/fixtures/shared_wire_rejections.json) |
| `.github/workflows/ci.yml`, `scripts/`, `mise.toml`, `justfile` | CI workflow, [verify-specs.sh](scripts/verify-specs.sh), [verify-examples.sh](scripts/verify-examples.sh), and local task definitions |

## Specs

| # | Spec | Lean module | Theorems | Examples |
|---|---|---|---|---|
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

## License

MIT. See the [LICENSE](LICENSE) file.
