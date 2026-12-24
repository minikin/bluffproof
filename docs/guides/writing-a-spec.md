# Write a spec

This guide shows how to go from a rule in your head to a verified feature: what to put in the
feature, what `compile` generates, how to prove a rule, how to connect your code, and how to
change all of it later. If you have not seen Bluffproof run yet, do the
[tutorial](../getting-started.md) first.

The example is a rate limiter, taken from
[examples/bdd-rate-limit](../../examples/bdd-rate-limit), where you find the finished files.
When a model needs recursion or types that scenarios cannot express, use a
[hand-written spec](handwritten-specs.md) instead.

## 1. Write the feature

`specs/01-rate-limit.feature.md`:

````markdown
`@slug(01-rate-limit)`
# Feature: Fixed-window rate limit

Charge each accepted request against the current window.
The caller supplies the limit, previous usage, and request cost.

## Rule: Allow requests within the limit

### Scenario: A request consumes the final token

- Given limit is 10 and used is 8 and cost is 2
- When the request is charged
- Then allowed is true and rejected is false and remaining is 0

### Scenario Outline: Decide requests at the capacity boundary

- Given limit is <limit>, used is <used>, cost is <cost>
- When the request is charged
- Then allowed is <allowed>, rejected is <rejected>, remaining is <remaining>

#### Examples:

| limit            | used             | cost | allowed | rejected | remaining |
| ---------------- | ---------------- | ---- | ------- | -------- | --------- |
| 0                | 0                | 0    | true    | false    | 0         |
| 0                | 0                | 1    | false   | true     | 0         |
| 9007199254740991 | 9007199254740990 | 1    | true    | false    | 0         |
| 9007199254740991 | 9007199254740990 | 2    | false   | true     | 1         |

## Rule: Charge the cost of accepted requests

### Scenario: An accepted request leaves unused tokens

- Given limit is 10 and used is 3 and cost is 2
- When the request is charged
- Then allowed is true and rejected is false and remaining is 5

## Rule: Preserve available capacity when a request is rejected

### Scenario: A rejected request leaves the previous capacity intact

- Given limit is 10 and used is 8 and cost is 3
- When the request is charged
- Then allowed is false and rejected is true and remaining is 2

### Scenario: Usage above the limit has no available capacity

- Given limit is 1 and used is 2 and cost is 0
- When the request is charged
- Then allowed is false and rejected is true and remaining is 0
````

- `Given` sets fields of the input and `Then` sets fields of the output. `When` is text for the
  reader.
- Every scenario sets the same fields.
- Text of more than one word needs double quotes, as in `reason is "over the limit"`.
- A `Rule:` is a statement that you will prove for every input. Write it so that a colleague can
  say yes or no to it.
- Choose scenario values at the edges a rule names: zero, the exact limit, one past it, and
  `9007199254740991`, the largest integer Bluffproof accepts.

[Gherkin reference](../reference/gherkin.md) lists every construct, the value types and the
classic `.feature` syntax.

## 2. Generate the Lean files and the test

```bash
bluffproof init 01-rate-limit --bdd --lang rust
bluffproof toolchain --local
```

`init` is for the first feature of a project. After you add or change a feature, run:

```bash
bluffproof compile
```

`compile` prints the type it read for every field. Look at that line once: a number that arrived as
`String` was not written as a number.

```text
Fields read from the scenarios, input => output:
  RateLimit: cost: Nat, limit: Nat, used: Nat => allowed: Bool, rejected: Bool, remaining: Nat
```

| File | What it is | Yours to edit |
|---|---|---|
| `formal/Specs/RateLimit.lean` | Types, JSON decoder, one `example` per scenario, a stub for each rule | The model and the theorems, outside the generated blocks |
| `tests/01_rate_limit_oracle.rs` | The parity test | The `evaluate` adapter, between the generated blocks |
| `formal/Specs/RateLimitCheck.lean`, `formal/Specs.lean`, `formal/Main.lean`, `formal/lakefile.toml`, `formal/Specs/OracleWire.lean` | The Lean project around the model | No. `compile` rewrites them. |
| `formal/lean-toolchain`, `formal/lake-manifest.json` | The Lean version and Lake's lock file, created when missing | Only to change the Lean version |
| Agent files | Rules, a skill and hooks. See [Coding agents](agents.md). | Outside the marked section |

The leading number of the slug is dropped in Lean, so `01-rate-limit` becomes `Specs.RateLimit`.
[Command line](../reference/cli.md) has the rest: which languages get a test, where slugs come
from, and what `compile --check` compares.

## 3. Write the model and prove the rules

The generated module looks like this:

```text
-- BEGIN GENERATED TYPES                            rewritten by every compile
  SpecInput, SpecOutput
-- END GENERATED TYPES
  def evaluate                                      yours
-- BEGIN GENERATED WIRE                             rewritten by every compile
  evalWireJson, which decodes JSON and calls evaluate
-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES                         rewritten by every compile
  one example per scenario row
-- END GENERATED EXAMPLES
theorem rule_1_allow_requests_within_the_limit      yours, compile adds stubs
end Specs.RateLimit
```

**The model.** The first version of `evaluate` only looks up your scenarios. Replace it with a
function that a reviewer can read against the rules:

```lean
  def evaluate (input : SpecInput) : SpecOutput :=
    let charged := input.used + input.cost
    if charged ≤ input.limit then
      { allowed := true, rejected := false, remaining := input.limit - charged }
    else
      { allowed := false, rejected := true, remaining := input.limit - input.used }
```

**The theorems.** Each rule has a stub that states nothing. Replace the statement with the rule,
for every input, and `sorry` with a proof:

```lean
-- Rule 2: Charge the cost of accepted requests
theorem rule_2_charge_the_cost_of_accepted_requests (input : SpecInput)
    (h : input.used + input.cost ≤ input.limit) :
    (evaluate input).rejected = false ∧
      (evaluate input).remaining + input.used + input.cost = input.limit := by
  simp [evaluate, h]
  omega
```

`simp [evaluate, h]` opens the model and uses the assumption. `omega` finishes goals about sums
and comparisons of integers. Those two, with `decide` and `rfl`, are enough for many rules. You can
rename a theorem if you keep the `-- Rule 2: ...` comment right above it. A helper lemma must be
`private`.

**Let Bluffproof try first.** Once the model and the statements are there, leave the `sorry` and run:

```bash
bluffproof prove --spec RateLimit
```

It writes a proof in place of each `sorry` when simple tactics are enough, which holds for all three
rules here. When a rule is false for your model, it shows an input. Suppose the model forgot
the limit of a parking fee:

```text
  FALSE      rule_2_a_fee_is_never_above_20 (line 58)
    Input:  {"minutes":501}
    Model:  {"fee":21}
    Rule:   (evaluate input).fee ≤ 20
            left side: 21, right side: 20
```

Then the model or the rule is wrong, not the theorem. Correct the model, or decide again what the
rule should be. `prove` says so when it finds neither a proof nor an input, and that is not evidence
that the rule holds. It is no verification either. [prove](../reference/cli.md#prove) has the
details.

**The examples.** Lean must compute each scenario inside a proof. When it reports that it cannot,
although the model returns the expected result, write `attribute [simp] f` above the examples for
each recursive function `f` of the model.

A spec must mean what its text says. So `notation`, `variable`, `include`, `local`, `export` and
most other commands are not allowed: write the binders in each theorem and call functions by name.
An instance must be for a type you declare. A declaration cannot take a name that Lean already
uses, such as `min`, `insert` or `Nat`, except as a member of your own type: `def Cart.insert` is
fine, and you call it `Cart.insert`. [Meaning check](../reference/stages.md#meaning-check)
has the rules.

Check your work as you go:

```bash
bluffproof verify --proof-only --spec RateLimit
```

**Read each theorem against its rule.** This is the step that no tool does for you. `verify`
rejects statements that say nothing, such as `evaluate input = evaluate input`. It accepts one
that says too little: a theorem about `rejected` alone would pass for rule 2, which also promises
the remaining capacity. [Rules for theorems](../reference/stages.md#rules-for-theorems) has the
exact checks and their messages.

## 4. Connect your code

The test starts with an adapter that returns the scenario outputs. `verify` refuses to run the
suite until you replace it with a call to your production code:

```rust
fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        panic!("rate limit input is an object");
    };
    let number = |name| match &fields[name] {
        Json::Nat(value) => *value,
        value => panic!("expected {name} to be an integer, got {value:?}"),
    };
    let decision = bdd_01_rate_limit::evaluate(number("limit"), number("used"), number("cost"));
    Json::Object(BTreeMap::from([
        ("allowed".into(), Json::Bool(decision.allowed)),
        ("rejected".into(), Json::Bool(decision.rejected)),
        ("remaining".into(), Json::Nat(decision.remaining)),
    ]))
}
```

`bdd_01_rate_limit` is the crate that `init` creates in an empty directory. In a project of your
own, use its name. The [tutorial](../getting-started.md#5-connect-your-code) shows a TypeScript and
a Python adapter.

Keep the adapter to converting values and calling your code. Bluffproof cannot check it, so
anything clever in it weakens the result. Then run everything:

```bash
bluffproof verify --require-suites
```

With `cost < remaining` in place of `cost <= remaining`, the implementation refuses the request
that uses the last tokens, and the report shows it:

```text
Counterexample (Rust suite)
  Input: {"cost":2,"limit":10,"used":8}
  Expected: {"allowed":true,"rejected":false,"remaining":0}
  Actual: {"allowed":false,"rejected":true,"remaining":2}
```

[Work with failing inputs](failing-inputs.md) covers what to do next.

## 5. Change a feature

Edit the feature and run `bluffproof compile`. It rewrites the generated blocks and keeps your
model, proofs and adapter.

| Change | What you do next |
|---|---|
| New rule | Prove the new stub |
| Renamed rule | Change the `-- Rule <n>: <title>` comment above its theorem to the new title, before you run `compile`. Otherwise `compile` adds a new stub, exits 10 and names the old theorem: move the proof and delete the old one. |
| Deleted rule | Delete its theorem. `compile` exits 10 and names it until you do. |
| New or renamed field | Update the model, the theorems that use it, and the adapter |
| New scenario | Nothing, if the model already agrees with it |
| New file name or slug | Keep the old name with `@slug`, or move the generated files as the message says. Do not delete them: they hold your model, proofs and adapter. |

`verify` fails with `is out of sync` until `compile` has run. In CI, `bluffproof compile --check`
finds that without starting Lean. [Placeholders and edited code](../reference/cli.md#placeholders-and-edited-code)
says exactly what `compile` replaces.

Changes to an existing feature deserve a review of their own:
[Review spec changes](review-spec-changes.md).

<a id="gherkin-reference"></a><a id="text-without-quotes"></a><a id="cucumber-markdown"></a><a id="hand-written-lean-modules"></a>

## See also

- [Gherkin reference](../reference/gherkin.md), with the Markdown and the classic syntax
- [Hand-written specs](handwritten-specs.md)
- [OpenSpec projects](openspec.md)
- [Lean stage failures](../troubleshooting.md#lean-stages)
