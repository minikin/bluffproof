# Tutorial: catch an off-by-one

You will write a two-rule spec, prove it, connect it to code that has a bug, and watch
Bluffproof find the input that shows it. You need no Lean experience: every line is here to
copy.

You need Git, `bluffproof` ([Install](install.md)) and one of the languages below. This page
describes the `main` branch. With an older release, some output looks different.

- Node.js 22.18 or later, for TypeScript. No npm packages are needed.
- Python 3
- Rust 1.88 or later
- Go 1.21 or later

The text shows TypeScript. [Step 5](#5-connect-your-code) has the Python and Rust versions too.
The outputs were captured on a busy machine, so your times will differ.

## 1. Write the spec

Start in an empty directory:

```bash
mkdir shipping && cd shipping
git init
mkdir specs
```

Save this as `specs/01-shipping.feature.md`:

```markdown
`@slug(01-shipping)`
# Feature: Shipping fee

## Rule: Orders of at least 100 ship free

### Scenario: A large order

- Given total is 250
- When the fee is computed
- Then fee is 0

## Rule: Smaller orders pay 7

### Scenario: A small order

- Given total is 40
- When the fee is computed
- Then fee is 7
```

This is a Gherkin feature written as Markdown. `Given` sets the inputs, `Then` sets the
outputs, and `When` is text for people. A `Rule:` is a statement about every order. You will
prove it. A `Scenario:` is one example of it.

## 2. Generate the project

```bash
bluffproof init 01-shipping --bdd --lang ts
```

`init` keeps the feature you wrote and generates the rest from it:

```text
Created:
  package.json
  formal/lean-toolchain
  formal/lakefile.toml
  formal/Specs/OracleWire.lean
  formal/lake-manifest.json
  formal/Specs.lean
  formal/Main.lean
  formal/Specs/Shipping.lean
  formal/Specs/ShippingCheck.lean
  tests/01_shipping.oracle.test.ts
Installed or updated 10 agent files.
Fields read from the scenarios, input => output:
  Shipping: total: Nat => fee: Nat
Next: write evaluate and prove the rules in formal/Specs/Shipping.lean. Check it with `bluffproof verify --proof-only --spec Shipping`, connect your code in the parity test, then run `bluffproof verify --require-suites`. `bluffproof guide` explains each step.
```

`Fields read` shows the type of each field. `Nat` is a whole number from 0. You will edit two of these files: `formal/Specs/Shipping.lean` and the test. The agent files
are rules and hooks for coding agents. `--no-agents` leaves them out.

Now install Lean into `.elan/` in this directory, and keep the build output out of Git. The
download is large: Lean 4.36.0 takes 3.1 GB on disk on Linux x86_64.

```bash
bluffproof toolchain --local
printf '.elan/\nformal/.lake/\n' > .gitignore
```

`bluffproof doctor` ends with `Ready.` when everything is in place.

## 3. Write the model

`formal/Specs/Shipping.lean` has generated blocks, between `-- BEGIN GENERATED` and
`-- END GENERATED` lines, and code that is yours. Leave the blocks alone. Between the first and
the second block, `init` wrote a placeholder that only knows your two scenarios:

```lean
  def evaluate (input : SpecInput) : SpecOutput :=
    if input = ({ total := 250 : SpecInput }) then { fee := 0 : SpecOutput } else
    { fee := 7 : SpecOutput }
```

Replace it with the real rule:

```lean
  def evaluate (input : SpecInput) : SpecOutput :=
    { fee := if input.total ≥ 100 then 0 else 7 }
```

This function is the **model**. You can type `>=` instead of `≥`.

## 4. Prove the rules

At the end of the file, each rule has a stub. It states nothing, and `sorry` marks the missing
proof:

```lean
-- Rule 1: Orders of at least 100 ship free
theorem rule_1_orders_of_at_least_100_ship_free (input : SpecInput) :
    evaluate input = evaluate input := by
  sorry
```

Replace both stubs, and keep the `end Specs.Shipping` line below them:

```lean
-- Rule 1: Orders of at least 100 ship free
theorem rule_1_orders_of_at_least_100_ship_free (input : SpecInput)
    (h : input.total ≥ 100) : (evaluate input).fee = 0 := by
  simp [evaluate, h]

-- Rule 2: Smaller orders pay 7
theorem rule_2_smaller_orders_pay_7 (input : SpecInput)
    (h : input.total < 100) : (evaluate input).fee = 7 := by
  simp [evaluate, h]
```

Read the first one as: for every `input`, if its total is at least 100, the model's fee is 0.
`simp [evaluate, h]` is the proof. It opens the definition of `evaluate` and uses the
assumption `h`. Check the Lean side:

```bash
bluffproof verify --proof-only
```

```text
bluffproof verify PASSED: 1/1 specs, 2 theorems, 2 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 21.0s
Lean proofs passed. Oracle parity skipped.
```

Next time you can leave the `sorry` below a statement and run `bluffproof prove`. It writes simple
proofs like these for you, or shows an input for which the rule is false.

Lean has now checked both rules for every possible total, not only for 250 and 40.

The outputs on this page are shortened. The real output also names the Lean installation. After
`toolchain --local` it warns that the toolchain is inside the project, which is expected here.
A run that follows a passing one also says that the proofs were not checked again.

If you leave a `sorry` in the file, the same command fails and names the line. It also lists each
unproved rule with a code, `BP203`, and says what to do next:

```text
Failed stage: Forbidden Scan
  Proofs: failed | Corpus: skipped | Parity: skipped
  Duration: 5ms

Forbidden Scan details:
Forbidden Lean construct scan failed:
/home/dev/shipping/formal/Specs/Shipping.lean:53: forbidden 'sorry'
/home/dev/shipping/formal/Specs/Shipping.lean:58: forbidden 'sorry'
```

## 5. Connect your code

Write the implementation, with a mistake that is easy to make: `>` where the rule says "at
least".

The generated test compares your code with the model. Between its two generated blocks is an
`evaluate` function, the **adapter**. Replace the adapter so that it calls your code, and put
your import there as well.

### TypeScript

`src/shipping.ts`:

```ts
export function shippingFee(total: number): number {
  return total > 100 ? 0 : 7;
}
```

The adapter in `tests/01_shipping.oracle.test.ts`, below `// END GENERATED PARITY HARNESS`:

```ts
import { shippingFee } from '../src/shipping.ts';

function evaluate(input: Json): Json {
  const { total } = input as { total: number };
  return { fee: shippingFee(total) };
}
```

### Python

Use `--lang python` in step 2. `src/shipping.py`:

```python
def shipping_fee(total: int) -> int:
    return 0 if total > 100 else 7
```

The adapter in `tests/test_01_shipping_oracle.py`, below `# END GENERATED PARITY HARNESS`:

```python
from shipping import shipping_fee


def evaluate(value):
    return {"fee": shipping_fee(value["total"])}
```

### Rust

Use `--lang rust` in step 2. `src/lib.rs`:

```rust
#[must_use]
pub fn shipping_fee(total: u64) -> u64 {
    if total > 100 { 0 } else { 7 }
}
```

The adapter in `tests/01_shipping_oracle.rs`, below `// END GENERATED PARITY HARNESS`. The crate
that `init` creates is `bdd-01-shipping`. In a crate of your own, use its name instead.

```rust
fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        panic!("the input is an object");
    };
    let Json::Nat(total) = fields["total"] else {
        panic!("total is an integer");
    };
    let fee = bdd_01_shipping::shipping_fee(total);
    Json::Object(BTreeMap::from([("fee".into(), Json::Nat(fee))]))
}
```

## 6. Catch the bug

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify FAILED: 1/1 specs, 2 theorems, 2 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] TypeScript (726ms): node --test tests/01_shipping.oracle.test.ts
  Duration: 27.5s

Counterexample (TypeScript suite)
  Input: {"total":100}
  Expected: {"fee":0}
  Actual: {"fee":7}
```

The report also gives a code, `BP301`, the file and line of the spec and the model, the next
step, and the log of the test.

`Proofs: passed` says the model is fine. `Parity: failed` says your code gives a different
answer. `Expected` is the answer of the **oracle**, the program that Lean built from your model.
`Actual` is the answer of your code.

Both scenarios pass with this bug, since 250 and 40 are far from 100. Bluffproof found the case
because it reads the constants of the model and tries the values next to each one.

The last line of the output says that the input was saved:

```text
Saved the failing input to specs/corpus/01-shipping.jsonl. Commit that file: every later run compares it first.
```

## 7. Fix it

Change `>` to `>=` in your code and run the same command:

```text
bluffproof verify PASSED: 1/1 specs, 2 theorems, 2 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] TypeScript (832ms, 1106 suite-reported comparisons matched oracle): node --test tests/01_shipping.oracle.test.ts
  Duration: 16.0s
```

Your code and the model agreed on 1,106 comparisons: the two scenarios, 104 inputs built around the
constants, with the saved one among them, and 1,000 generated totals.

## What you have now

- Lean proved that the **model** follows both rules, for every total.
- Tests showed that your **code** agrees with the model on the inputs they tried. That is
  strong evidence, not a proof.
- Nothing checked that the rules are what the shop wants. That is the job of the person who
  reviews `specs/01-shipping.feature.md`.

Commit everything except `.elan/` and `formal/.lake/`.

## Next

- [Write a spec](guides/writing-a-spec.md) for your own code, with more than one field.
- [Run it in CI](guides/github-action.md) on every pull request.
- [Let a coding agent](guides/agents.md) write the model, the proofs and the adapter.
- [Trust boundary](explanation/trust-boundary.md) explains exactly what a pass rests on.
