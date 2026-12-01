# Rust SemVer Caret Example

Standalone Rust crate and Lean 4 formal specification checking Cargo caret version matching (`^M.m.p`) between the `semver` crate and `Specs.SemverCaret`.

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

## How parity works

`evaluate_caret` checks that all six integer fields do not exceed `MAX_SAFE_INT` (`9_007_199_254_740_991`), builds `^M.m.p` via `semver::VersionReq::parse`, and returns `CaretVerdict` with `compatible` and `ordering`. `tests/oracle_parity.rs` resolves the oracle binary from `BLUFFPROOF_ORACLE_BIN` or falls back to `formal/.lake/build/bin/bluffproof-oracle`, redirects `stderr` to null, and reuses one child process across tests so mutex poison and pipe deadlocks cannot occur.

The property suite runs 1,000 cases biased toward zero components so `^0.0.z`, `^0.y.z`, and `^x.y.z` branches all receive heavy coverage alongside large values near `MAX_SAFE_INT`. Separate tests confirm that `MAX_SAFE_INT + 1` and malformed wire payloads produce `{"error": ...}` from the oracle and `Err` from Rust.

## Verification

Run these commands from `examples/rust-semver`:

```sh
cargo fmt --check
cargo clippy --all-targets --all-features -- -D warnings
bluffproof verify --require-suites
```
