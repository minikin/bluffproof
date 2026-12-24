# Hand-written specs

Use a hand-written spec when scenarios cannot express the inputs, for example a list of
operations, or when the model needs recursion. You write everything that `compile` would
otherwise generate: the types, the JSON decoder, the list of theorems to audit, and the parity
test. For anything that fits a table of fields, [a Gherkin feature](writing-a-spec.md) is less
work and gets stricter checks.

This guide models `clamp(value, low, high)`. The language guides then test it.
[examples/rust-semver](../../examples/rust-semver) is a larger finished spec of this kind.

## 1. Create the files

```bash
bluffproof init --name 01-clamp --lang ts   # or python, or rust
bluffproof toolchain --local
bluffproof verify --proof-only
```

| File | Holds |
|---|---|
| `specs/01-clamp.md` | The rules, for people to review |
| `formal/Specs/Clamp.lean` | The model, its decoder, examples and theorems |
| `formal/Specs/ClampCheck.lean` | One `#print axioms` line per public theorem |
| `formal/Main.lean` | The oracle: reads JSON lines and routes `01-clamp` to this spec |
| `formal/Specs.lean`, `formal/lakefile.toml`, `formal/lean-toolchain`, `formal/Specs/OracleWire.lean` | The Lean project |
| `tests/01_clamp.oracle.test.ts`, `tests/test_01_clamp_oracle.py` or `tests/01_clamp_oracle.rs` | A starter parity test |

`init` never overwrites a file. When `formal/Specs.lean` or `formal/Main.lean` already exists, it
prints the lines to add under `Next steps`. `compile` never touches a hand-written spec.

The starter model returns its input, so the first run passes.

## 2. Write the rules

`specs/01-clamp.md` is what a reviewer reads. The [spec library](../../specs/README.md) uses these
sections:

| Section | Holds |
|---|---|
| Context | The problem, and the edge cases that make it worth a spec |
| Wire contract | Each input and output type as JSON, with `camelCase` keys and number ranges |
| Rules | Numbered statements that can be tested, such as `**Rule 1:** ...` |
| Proofs | Optional table of what each theorem shows |
| Acceptance tests | Scenarios with concrete values |

## 3. Write the model

In `formal/Specs/Clamp.lean`, add `low` and `high` to `SpecInput` and replace `evaluate`,
`evalWireJson`, the `example` and the theorem:

```lean
structure SpecInput where
  value : Nat
  low : Nat
  high : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def evaluate (input : SpecInput) : SpecOutput :=
  { result := min (max input.value input.low) input.high }

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["value", "low", "high"] j
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "payload.value" input.value
  OracleWire.checkSafeNat "payload.low" input.low
  OracleWire.checkSafeNat "payload.high" input.high
  pure (Lean.toJson (evaluate input))

example : evaluate { value := 15, low := 2, high := 10 } = { result := 10 } := by
  decide

theorem result_within_bounds (x : SpecInput) (h : x.low ≤ x.high) :
    x.low ≤ (evaluate x).result ∧ (evaluate x).result ≤ x.high := by
  simp only [evaluate]
  omega
```

- **Types** derive `FromJson` and `ToJson` for the JSON layer, and `DecidableEq` so that `decide`
  can check an `example`.
- **`evaluate`** is the model: a total function, close to the rules.
- **`evalWireJson`** is what the oracle runs. It must reject missing and extra keys at every level
  and check every number with `checkSafeNat`. For a nested object, read the field with
  `OracleWire.getObjField "payload" "requirement" j` and check its keys as well.
- **An `example`** pins one case. **A `theorem`** pins a rule for every input.

`verify` fails a module without a theorem, and one with a public theorem that holds by its form
alone, such as `True` or `x = x`. It does not check that each rule in the document has a theorem,
nor whether a theorem says anything useful about the model. Check that in review.

While a proof is still a `sorry`, `bluffproof prove --spec Clamp` tries to write it, and looks for
values for which the theorem is false. See [prove](../reference/cli.md#prove).

## 4. List the theorems

`formal/Specs/ClampCheck.lean` needs one line for each public theorem. You maintain it:

```lean
import Specs.Clamp

#print axioms Specs.Clamp.result_within_bounds
```

A theorem without its line fails with
``missing `#print axioms Specs.Clamp.<name>` ``. Theorems marked `private`, `local` or `scoped`
need no line. The Axiom Audit still checks them.

Run `bluffproof verify --proof-only` again. It reports 1 theorem and 1 example.

## 5. Write the parity test

The starter test only fits the starter model. Replace it with a property test that:

- starts `BLUFFPROOF_ORACLE_BIN` once and keeps it running, with one
  `{"spec":"01-clamp","input":<SpecInput>}` line per case and one reply line
- generates 1,000 or more inputs, with extra weight on the edges the rules name, such as zero, a
  limit and `9007199254740991`
- **asserts** that your code gives the oracle's answer
- **reports** each comparison, before it asserts: one
  `{"spec":"01-clamp","input":<SpecInput>,"actual":<your output>}` line, appended to the file that
  `BLUFFPROOF_PARITY_REPORT` names. `verify` asks the oracle for these inputs again and compares.
  For an input that your code rejects, report `"actual":{"error":"<message>"}`.
- keeps the oracle on the expected side, so that a failure becomes a
  [readable counterexample](../reference/evidence.md#how-the-report-finds-a-counterexample)
- sends a few invalid inputs and expects an error

Complete tests for `clamp`, with setup and CI steps:

| Language | Guide | Larger example |
|---|---|---|
| TypeScript | [vitest and fast-check](typescript.md) | [lru_oracle.test.ts](../../examples/typescript-lru-cache/tests/lru_oracle.test.ts) |
| Python | [pytest and Hypothesis](python.md) | [test_cidr_acl_oracle.py](../../examples/python-cidr-acl/tests/test_cidr_acl_oracle.py) |
| Rust | [cargo test and proptest](rust.md) | [oracle_parity.rs](../../examples/rust-semver/tests/oracle_parity.rs) |

In another language, follow the [wire protocol](../reference/wire-protocol.md) and add a suite to
[`.bluffproof.toml`](../reference/config.md).

## 6. Verify

```bash
bluffproof verify --require-suites
```

The suite must report at least 100 distinct inputs that the oracle accepts.
[Parity evidence](../reference/evidence.md#hand-written-specs) has the full rule.
