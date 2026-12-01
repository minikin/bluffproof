# Writing a spec

A spec has four parts that move together: a Markdown document with the rules, a Lean module
with the model and its theorems, a check module that lists the theorems for the axiom audit,
and a property test that compares your implementation with the compiled model. This guide
builds all four for a spec named `01-rate-limit` in a Rust project. The Lean steps are the
same for `--lang ts` and `--lang python`, and the [TypeScript](typescript.md),
[Python](python.md) and [Rust](rust.md) guides cover the property test in each language.

[examples/rust-semver](../../examples/rust-semver) is a finished spec of the same shape and
is quoted below.

## 1. Scaffold

Run `init` from the directory that holds your `Cargo.toml`, `package.json` or
`pyproject.toml`:

```bash
bluffproof init --name 01-rate-limit --lang rust
```

`init` never overwrites a file. It creates whichever of these do not exist yet.

| File | Contents |
|---|---|
| `formal/lean-toolchain` | `leanprover/lean4:v4.36.0` |
| `formal/lakefile.toml` | The `Specs` library and the `bluffproof-oracle` executable rooted at `Main` |
| `formal/Specs/OracleWire.lean` | The shared [wire](../reference/wire-protocol.md) validators |
| `formal/Specs.lean` | Imports of `Specs.OracleWire`, `Specs.RateLimit` and `Specs.RateLimitCheck` |
| `formal/Main.lean` | The stdin loop and a dispatch arm for this spec |
| `specs/01-rate-limit.md` | A starter spec document |
| `formal/Specs/RateLimit.lean` | A starter model holding `SpecInput`, `SpecOutput`, `evaluate`, `evalWireJson`, one `example`, one theorem |
| `formal/Specs/RateLimitCheck.lean` | `#print axioms Specs.RateLimit.evaluate_identity` |
| `tests/01_rate_limit_oracle.rs` | A starter parity test |

The slug must match `[0-9a-z][0-9a-z_-]*`, be at most 80 characters and not be
`oracle-wire`. A leading number and separator are dropped for the Lean name, so
`01-rate-limit` becomes the module `Specs.RateLimit`. The dispatch arm accepts both forms:

```lean
| "rate-limit" | "01-rate-limit" => Specs.RateLimit.evalWireJson inputJson
```

The starter test file depends on `--lang`:

| `--lang` | Starter test | Runner |
|---|---|---|
| `rust` (default) | `tests/01_rate_limit_oracle.rs` | `cargo test` with `proptest` |
| `ts` | `tests/01_rate_limit.oracle.test.ts` | vitest with fast-check |
| `python` | `tests/test_01_rate_limit_oracle.py` | pytest with Hypothesis |

When `formal/Specs.lean` or `formal/Main.lean` already exists, `init` leaves it alone and
prints the lines to add under `Next steps`.

## 2. Write the rules

Edit `specs/01-rate-limit.md` before any Lean. The corpus specs under
[specs/](../../specs/README.md) all use the same sections.

| Section | Holds |
|---|---|
| Context | The problem and the boundary cases that make it worth a spec |
| Wire contract | Every input and output type as JSON, with `camelCase` keys and the `uint` range |
| Rules | Numbered, testable statements, each opening with a label such as `**Rule 3 (Clock monotonicity):**` |
| Proofs | Optional table mapping each theorem and `example` to what it shows |
| Acceptance tests | Given, When, Then scenarios with concrete values |

Write each rule so that it can become a theorem, an `example`, or both. A rule that cannot
be stated in Lean will not be checked by anything except your tests.

## 3. Model the spec in Lean

`formal/Specs/RateLimit.lean` holds four things.

**Types.** Each wire type is a `structure` or `inductive` deriving `FromJson` and
`ToJson`, so Lean's JSON layer encodes them, and `DecidableEq`, so `decide` can check
`example` equalities:

```lean
structure SpecInput where
  requirement : Version
  candidate : Version
  deriving Repr, DecidableEq, FromJson, ToJson
```

**The model.** A total function from `SpecInput` to `SpecOutput`. Keep it close to the
rules: it is the reference every implementation is compared against, and a reviewer has to
be able to read it.

```lean
def evaluate (input : SpecInput) : SpecOutput :=
  { compatible := matchesCaret input.candidate input.requirement
    ordering := compareVersions input.requirement input.candidate }
```

**The wire decoder.** `evalWireJson` checks exact keys at every level, decodes the input,
bounds every number with `checkSafeNat`, and returns the encoded output:

```lean
def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["requirement", "candidate"] j
  let reqJson ← OracleWire.getObjField "payload" "requirement" j
  OracleWire.checkExactKeys "payload.requirement" ["major", "minor", "patch"] reqJson
  let candJson ← OracleWire.getObjField "payload" "candidate" j
  OracleWire.checkExactKeys "payload.candidate" ["major", "minor", "patch"] candJson
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "payload.requirement.major" input.requirement.major
  -- one checkSafeNat per numeric field
  pure (Lean.toJson (evaluate input))
```

**Examples and theorems.** An `example` pins one concrete case and is checked when Lake
builds. A `theorem` pins a rule for every input:

```lean
example :
    evaluate
      { requirement := { major := 1, minor := 2, patch := 3 }
        candidate := { major := 1, minor := 9, patch := 0 } } =
      { compatible := true, ordering := .lt } := by
  decide

theorem caret_pins_major (candidate req : Version) :
    matchesCaret candidate req = true → candidate.major = req.major := by
  unfold matchesCaret
  by_cases hm : req.major > 0 <;> by_cases hn : req.minor > 0 <;>
    simp [hm, hn, Bool.and_eq_true] <;> omega
```

The scaffolded `lakefile.toml` has no dependencies, and every spec in this repository uses
only Lean core. The [Forbidden Scan](../explanation/how-it-works.md#forbidden-scan) rejects
`sorry`, `partial`, `native_decide`, `set_option`, macros and the rest of its list anywhere
under `formal/`, so:

- Write recursion that Lean can prove terminates: structural recursion, or an explicit fuel
  or `termination_by` measure.
- Prove `example` cases with `decide`, `rfl` or `simp`, never `native_decide`.
- Keep numbers as `Nat` in the model. `checkSafeNat` enforces the wire range at the edge,
  so the model never overflows.

## 4. List the theorems for the audit

Every public theorem in `RateLimit.lean` needs a line in `RateLimitCheck.lean`:

```lean
import Specs.RateLimit

#print axioms Specs.RateLimit.evaluate_identity
```

A theorem without its line fails spec discovery with
``missing `#print axioms Specs.RateLimit.<name>` ``. Theorems marked `private` are exempt
and do not count toward the report's theorem total.

## 5. Check the proofs alone

```bash
bluffproof verify --proof-only
```

This runs the Forbidden Scan, Lake Build, Kernel Check and Axiom Audit, skips every test
suite, and ends with `Lean proofs passed. Oracle parity skipped.` when the Lean side is
sound. Iterate here until it passes, then build the parity test against a model that is
known to hold.

## 6. Replace the starter test

The starter test sends three fixed values and returns early, or skips, when
`BLUFFPROOF_ORACLE_BIN` is unset. Replace it with a property test that:

- starts `BLUFFPROOF_ORACLE_BIN` once and keeps it running, sending one
  `{"spec":"rate-limit","input":<SpecInput>}` line per case and reading one reply line
- falls back to `formal/.lake/build/bin/bluffproof-oracle` when the variable is unset, so
  the test also runs under plain `cargo test`
- generates 1,000 or more inputs, weighted toward the edges the rules name, such as zero,
  one, the capacity and `9007199254740991`
- compares parsed JSON values, never raw strings
- asserts with the oracle on the expected side, so a failure renders as a counterexample
  (see [Failure evidence](../explanation/how-it-works.md#failure-evidence))
- sends a few invalid inputs and asserts that both the oracle and the implementation reject
  them

Each language guide has a complete harness of this shape for the `01-clamp` spec, and the
three example harnesses follow the same list for larger specs. The Python example words its
mismatch messages as `Value mismatch at <path>: got <actual>, expected <expected>`, so the
report shows its falsifying example but not an expected and actual diff.

| Language | Guide | Example harness | Property framework |
|---|---|---|---|
| TypeScript | [TypeScript](typescript.md) | [lru_oracle.test.ts](../../examples/typescript-lru-cache/tests/lru_oracle.test.ts) | `fast-check`, `numRuns: 1000` |
| Python | [Python](python.md) | [test_cidr_acl_oracle.py](../../examples/python-cidr-acl/tests/test_cidr_acl_oracle.py) | `hypothesis`, `max_examples=1000` |
| Rust | [Rust](rust.md) | [oracle_parity.rs](../../examples/rust-semver/tests/oracle_parity.rs) | `proptest`, 1,000 cases |

## 7. Run everything

```bash
bluffproof verify --require-suites
```

`--require-suites` fails the run if no suite was found. Every suite that does run must
receive at least one non-error reply from the oracle, or Oracle Parity fails it. If your test command is not
`cargo test --locked --workspace`, `./node_modules/.bin/vitest run` or `pytest` in the
project root, declare it in [`.bluffproof.toml`](../reference/config.md).
