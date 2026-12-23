# Rust: caret version matching

This example checks how the `semver` crate matches Cargo caret requirements (`^M.m.p`) against a hand-written spec and its model in `formal/Specs/SemverCaret.lean`. It also holds [a caught bluff](#a-caught-bluff): code with a bug that its own tests miss.

## Files

| Path | Role |
|---|---|
| `Cargo.toml` | Standalone crate manifest with `unsafe_code = "forbid"` and clippy pedantic lints. |
| `specs/01-semver-caret.md` | Specification of Cargo caret rules, wire schema, and proved invariants. |
| `formal/Specs/SemverCaret.lean` | Lean 4 model, `evalWireJson` validator, three `decide` examples, and four zero-`sorry` theorems. |
| `formal/Specs/SemverCaretCheck.lean` | Axiom check printing `#print axioms` for all four theorems. |
| `formal/Main.lean` | NDJSON oracle entrypoint reading envelopes on `stdin` and flushing verdicts to `stdout`. |
| `src/lib.rs` | `SemverTriple`, `VersionOrder`, `CaretQuery`, `CaretVerdict`, `EvalError`, `evaluate_caret`, and `evaluate_wire_json`. |
| `tests/oracle_parity.rs` | Persistent Lean oracle harness running deterministic checks, bound checks, and 1,000 `proptest` cases. |
| `bluff/lib.rs` | A plausible AI-written replacement for `src/lib.rs` with one bug its own unit tests miss. Cargo never builds it. |

## How parity works

`evaluate_caret` rejects any of the six components above `MAX_SAFE_INT` (`9_007_199_254_740_991`), builds `^M.m.p` with `semver::VersionReq::parse`, and returns a `CaretVerdict` with `compatible` and `ordering`.

`tests/oracle_parity.rs` takes the oracle from `BLUFFPROOF_ORACLE_BIN`, else from `formal/.lake/build/bin/bluffproof-oracle`. It sends the oracle's `stderr` to null and shares one child process across tests behind a mutex, so request and response lines never interleave.

The property suite runs 1,000 cases. Zero is the most likely value of each component, so the `^0.0.z`, `^0.y.z`, and `^x.y.z` branches all get heavy coverage next to values near `MAX_SAFE_INT`. `rejects_above_max_safe_int` checks that Rust returns `EvalError::FieldOutOfRange` and the oracle returns an `{"error": ...}` line for `MAX_SAFE_INT + 1`. `oracle_rejects_malformed_wire_payloads` checks that the oracle rejects six malformed lines and that `evaluate_wire_json` rejects an unknown field.

## Verification

Run these commands from `examples/rust-semver`:

```sh
cargo fmt --check
cargo clippy --all-targets --all-features -- -D warnings
bluffproof verify --require-suites
```

`bluffproof verify` builds the oracle with `lake`, runs `cargo test` with `BLUFFPROOF_ORACLE_BIN` pointing at it, and compares every output that the suite writes to `BLUFFPROOF_PARITY_REPORT` with the oracle's own answer. It fails when the suite reports fewer than 100 distinct inputs.

## A caught bluff

`bluff/lib.rs` is what a coding agent writes from "implement `^M.m.p` matching and test it". It drops the `semver` crate, exposes the same API as `src/lib.rs`, and carries 10 unit tests of its own, all green. It handles `^0.0.z` like `^0.y.z`, so `^0.0.3` accepts `0.0.4`. Rule 3 of the spec says `^0.0.z` accepts only `0.0.z`. The agent's `caret_0_0_3_accepts_itself_and_rejects_a_minor_bump` test tries `0.0.3`, `0.1.0`, and `0.0.2`, and never a later patch.

Run both suites against it in a scratch copy. The oracle must exist first: `bluffproof verify --require-suites` builds it, or run `lake build` in `formal/`.

```sh
oracle="$PWD/formal/.lake/build/bin/bluffproof-oracle"
work=$(mktemp -d)
cp -R Cargo.toml Cargo.lock tests "$work"
mkdir "$work/src" && cp bluff/lib.rs "$work/src/lib.rs"
(cd "$work" && cargo test --lib)
(cd "$work" && BLUFFPROOF_ORACLE_BIN="$oracle" cargo test --test oracle_parity)
```

The first command reports `10 passed`. The second fails. `left` is the Lean oracle and `right` is the bluff:

```text
Test failed: assertion `left == right` failed: counterexample input: CaretQuery { requirement: SemverTriple { major: 0, minor: 0, patch: 0 }, candidate: SemverTriple { major: 0, minor: 0, patch: 1 } }
  left: Object {"compatible": Bool(false), "ordering": String("lt")}
 right: Object {"compatible": Bool(true), "ordering": String("lt")}.
```

`proptest` shrinks the failure to requirement `0.0.0` against candidate `0.0.1`. `deterministic_caret_cases_match_oracle` also fails, on its fixed `^0.0.3` against `0.0.4` case.

[render.sh](../../docs/assets/hero/render.sh) replays this run and writes the captured output to [caught-bluff-output.txt](../../docs/assets/hero/caught-bluff-output.txt).
