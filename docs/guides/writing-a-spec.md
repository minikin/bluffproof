# Writing a spec

A spec starts as a Gherkin feature in `specs/`, written either as Cucumber Markdown in
`specs/<slug>.feature.md` or as classic Gherkin in `specs/<slug>.feature`.
`bluffproof compile` turns it into a Lean
module with the wire types, a strict JSON decoder, one `example` per scenario and one
theorem stub per rule, plus a parity test in your language. You write the model and the
proofs, and connect the test to your code. This guide builds the rate limiter of
[examples/bdd-rate-limit](../../examples/bdd-rate-limit) from an empty directory and
quotes the example's model and proofs.

A model that needs recursive state or types that scenario bindings cannot express is
written by hand instead. [Hand-written Lean modules](#hand-written-lean-modules) at the end
covers that path.

## 1. Write the feature

`specs/01-rate-limit.feature.md`, in Cucumber Markdown. Each keyword is a heading and each
step a list item:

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

`Given` binds fields of the input, `Then` binds fields of the output, and `When` is prose
for the reader. Every scenario binds the same fields, and each `Rule:` is a statement you
will prove about every input, not just the listed ones. Pick scenario values at the edges
a rule names: zero, the exact capacity, and `9007199254740991`, the largest integer the
wire accepts. [Gherkin reference](#gherkin-reference) lists every construct.

The same feature also works as classic Gherkin in `specs/01-rate-limit.feature`, with each
keyword indented under the one above it:

```gherkin
@slug(01-rate-limit)
Feature: Fixed-window rate limit
  Charge each accepted request against the current window.
  The caller supplies the limit, previous usage, and request cost.

  Rule: Allow requests within the limit

    Scenario: A request consumes the final token
      Given limit is 10 and used is 8 and cost is 2
      When the request is charged
      Then allowed is true and rejected is false and remaining is 0

    Scenario Outline: Decide requests at the capacity boundary
      Given limit is <limit>, used is <used>, cost is <cost>
      When the request is charged
      Then allowed is <allowed>, rejected is <rejected>, remaining is <remaining>

      Examples:
        | limit            | used             | cost | allowed | rejected | remaining |
        | 0                | 0                | 0    | true    | false    | 0         |
        | 0                | 0                | 1    | false   | true     | 0         |
        | 9007199254740991 | 9007199254740990 | 1    | true    | false    | 0         |
        | 9007199254740991 | 9007199254740990 | 2    | false   | true     | 1         |
```

The remaining rules convert the same way. Both formats compile to the same Lean module and
parity test.

## 2. Scaffold and compile

Save the feature as `specs/01-rate-limit.feature.md` in an empty directory, or in the root of
a Rust project, and run:

```bash
bluffproof init 01-rate-limit --bdd --lang rust
bluffproof toolchain --local
```

`init` keeps the feature you wrote and compiles it. Compiling resets
`formal/lakefile.toml` and `formal/Specs/OracleWire.lean` to the shipped copies and rewrites
`formal/Main.lean` and `formal/Specs.lean` in their generated form, so keep project
settings out of those four files.
With neither `specs/01-rate-limit.feature.md` nor `specs/01-rate-limit.feature` present,
it writes a one-scenario `specs/01-rate-limit.feature.md` instead, which you replace with
your rules.
In a directory with no `Cargo.toml`, `package.json` or `pyproject.toml`, it first writes a
minimal manifest for `--lang`. For Rust that is a package named `bdd-01-rate-limit`, with a
`Cargo.lock` and an empty `src/lib.rs`. `toolchain --local` installs the Lean version
pinned in `formal/lean-toolchain` into `.elan/`. A feature kept outside `specs/` comes in
with `bluffproof init --from <path>` instead, and
[Command line](../reference/cli.md#slug-of-a-copied-feature) shows how its slug is chosen.
After every later change to a feature, run:

```bash
bluffproof compile
```

`compile` discovers every `specs/*.feature.md` and `specs/*.feature` file, ignoring prose
`specs/*.md` files without `.feature` in their name. Explicit file paths passed to
`compile` or `init --from` parse `.feature.md`, `.md` and `.markdown` as Cucumber Markdown
and `.feature` as classic Gherkin, generate outputs only for the named files, and still
check `specs/` siblings for slug and module collisions. Each compiled feature updates these
files.

| File | Contents |
|---|---|
| `formal/Specs/RateLimit.lean` | Three generated blocks for the types, the decoder and the examples, around the model and theorems you write |
| `formal/Specs/RateLimitCheck.lean` | A `#print axioms` line for every public theorem in the module, rewritten on each run |
| `formal/Specs.lean` | Imports of `Specs.OracleWire`, `Specs.RateLimit` and `Specs.RateLimitCheck`, and nothing else |
| `formal/Main.lean` | The oracle's stdin loop and one dispatch arm per feature, rendered from the shipped template |
| `formal/lean-toolchain`, `formal/lake-manifest.json` | Created when missing |
| `formal/lakefile.toml`, `formal/Specs/OracleWire.lean` | The Lake project and the shared wire validators, reset to the shipped copy whenever they differ |
| `tests/01_rate_limit_oracle.rs` | The parity test. Its two generated blocks are refreshed on every run. |
| Agent files | Rules, skills and hooks, unless `--no-agents`. See [Coding agents](agents.md). |

`formal/lakefile.toml`, `formal/Specs.lean` and `formal/Main.lean` are the formal
entrypoints. While `specs/` holds a feature, `compile --check` and Spec Discovery accept
them only in that generated form: the shipped lakefile, a `Specs.lean` of
`import Specs.<Module>` lines, and a `Main.lean` with no definition or route beyond the
generated ones. Anything else fails with
``formal/Main.lean is out of sync. Run `bluffproof compile`.``, or the same for the other
two files. `compile` rewrites all three, except a `Main.lean` dispatch arm that it cannot
parse, which it reports with the same message for you to remove.

The slug comes from `@slug(<slug>)`, or from the file name without `.feature.md` or
`.feature`. It must match
`[0-9a-z][0-9a-z_-]*` and be at most 80 characters. A leading number and separator are
dropped for the Lean name, so `01-rate-limit` becomes `Specs.RateLimit`. A slug whose
module name would be `OracleWire` or end in `Check` is reserved. The dispatch arm accepts
both forms:

```lean
| "rate-limit" | "01-rate-limit" => Specs.RateLimit.evalWireJson inputJson
```

Two features that map to the same module, parity test or route stop `compile` and
`verify` with an error. That includes `specs/01-rate-limit.feature.md` next to
`specs/01-rate-limit.feature`, so keep one format per slug.

`compile` writes a parity test for every manifest at the project root: Rust for
`Cargo.toml`, TypeScript for `package.json` and Python for `pyproject.toml`. `--lang` adds
one more language. With no manifest and no `--lang` it writes the Rust test. A `[suites]`
table in [`.bluffproof.toml`](../reference/config.md) replaces the per-manifest tests with
one, for `--lang`, or else for the languages that already have a parity test, or else for
the first manifest in that order. Every parity test in the project needs a suite that runs
it. The name and generator follow
the language:

| Language | Parity test | Generator |
|---|---|---|
| Rust | `tests/01_rate_limit_oracle.rs` | A `proptest` strategy when it is a dependency, else a built-in sampler |
| TypeScript | `tests/01_rate_limit.oracle.test.ts` | A `fast-check` arbitrary when it is a dependency, else a built-in sampler, in a vitest test when vitest is declared and a `node:test` test otherwise |
| Python | `tests/test_01_rate_limit_oracle.py` | A Hypothesis strategy when the project depends on it, else a built-in sampler, in a `unittest` test case that pytest also runs |

Without a `.bluffproof.toml`, `verify` runs the test with these commands:

- **Rust:** `cargo test --locked --workspace`.
- **TypeScript:** `./node_modules/.bin/vitest run` when vitest is installed in
  `node_modules/.bin` or declared in `package.json`. A declared but uninstalled vitest
  stops `doctor` and `verify` with a request to run `npm ci`. Only when vitest is neither
  installed nor declared and at least one `tests/*.oracle.test.ts` file exists does it fall
  back to `node --test` on those files.
- **Python:** `pytest`, from `.venv/bin` or `PATH`. It falls back to
  `python3 -m unittest discover -s tests -p "test_*_oracle.py"` only when
  `.venv/bin/pytest` is absent, `specs/` holds a `.feature.md` or `.feature` file, and at least one
  `tests/*_oracle.py` file exists.

`compile --check` writes nothing. It exits 10 with
``formal/Specs/RateLimit.lean is out of sync. Run `bluffproof compile`.`` when anything
`compile` would write is stale, including a parity test that is missing for one of the
manifests above, and exits 11 with a missing-theorem message when a rule has no theorem, which
makes it a cheap CI step. It does not check the agent files, so a project that keeps them
also runs `bluffproof agents --check`. [Command line](../reference/cli.md#checks) lists
every check.

## 3. Write the model and prove the rules

`compile` owns three marked blocks in the Lean module and leaves everything else alone:

```text
imports, namespace Specs.RateLimit, open Lean       written once, then yours
-- BEGIN GENERATED TYPES                            rewritten by every compile
  SpecInput, SpecOutput
-- END GENERATED TYPES
  def evaluate                                      yours
-- BEGIN GENERATED WIRE                             rewritten by every compile
  evalWireJson, which calls evaluate
-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES                         rewritten by every compile
  one example per scenario row
-- END GENERATED EXAMPLES
-- Rule 1: Allow requests within the limit          yours, compile adds stubs
theorem rule_1_allow_requests_within_the_limit      yours
end Specs.RateLimit
```

The types block declares `SpecInput` and `SpecOutput` as structures deriving `Repr`,
`DecidableEq`, `FromJson` and `ToJson`. `evaluate` comes next, outside every generated
block, and the wire block after it defines `evalWireJson`. The oracle runs `evalWireJson`
for each request. It rejects missing and extra keys at every level, numbers outside
`0 .. 9007199254740991`, and wrong value types, before `evaluate` sees the input. It runs
the same checks on the encoded output, so the oracle never replies with a value your test
cannot represent.

The wire block calls the model as `_root_.Specs.RateLimit.evaluate`, so another definition
named `evaluate` cannot take its place. The Axiom Audit also walks every
constant that the compiled `Specs.RateLimit.evalWireJson` uses. It prints
`INVALID_WIRE:Specs.RateLimit:<reason>` when `evalWireJson` does not reference
`Specs.RateLimit.evaluate`, or reaches a declaration of the module from outside the
`GENERATED TYPES` block, such as a handwritten `FromJson` or `ToJson` instance. Declarations from Lean, `Std` and `Specs.OracleWire`
are allowed, and one from any other module fails as an external declaration.

The six marker lines stay directly in `namespace Specs.RateLimit`, in this order, as live
code. Inside a nested `namespace`, `section` or `mutual`, or a comment, `compile` stops
with `formal/Specs/RateLimit.lean has generated regions inside a Lean comment, literal, or unexpected scope`.
A module from an earlier release, with one `TYPES AND WIRE` block and `evaluate` inside a
`mutual` block, moves to this layout on the next `compile`, which keeps your model and
proofs.

Right after the first compile, the proofs fail on purpose:

```bash
bluffproof verify --proof-only
```

```text
bluffproof verify FAILED: 0/0 specs, 0 theorems, 0 examples (leanprover/lean4:v4.36.0)
Failed stage: Forbidden Scan
  Proofs: failed | Corpus: skipped | Parity: skipped
  Duration: 2ms

Forbidden Scan details:
Forbidden Lean construct scan failed:
/home/dev/limiter/formal/Specs/RateLimit.lean:91: forbidden 'sorry'
/home/dev/limiter/formal/Specs/RateLimit.lean:96: forbidden 'sorry'
/home/dev/limiter/formal/Specs/RateLimit.lean:101: forbidden 'sorry'
```

**The model.** Replace the stub `evaluate` between the types block and the wire block.
The first compile writes a stub that returns each scenario's output for its exact input, so
the examples pass from the start. A real model is a total function that a reviewer can read
against the rules:

```lean
  def evaluate (input : SpecInput) : SpecOutput :=
    let charged := input.used + input.cost
    if charged ≤ input.limit then
      { allowed := true, rejected := false, remaining := input.limit - charged }
    else
      { allowed := false, rejected := true, remaining := input.limit - input.used }
```

**The examples.** Each scenario row becomes an `example` that Lake checks when it builds:

```lean
-- Scenario: A request consumes the final token
example : evaluate ({ cost := 2, limit := 10, used := 8 : SpecInput }) = { allowed := true, rejected := false, remaining := 0 : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl
```

A model that disagrees with a scenario fails Lake Build at that line.

**The built oracle.** With a compiled feature, every `verify` run, `--proof-only`
included, also builds `bluffproof-oracle` and sends it each scenario input, once under
`01-rate-limit` and once under the `rate-limit` route, and compares each reply with the
scenario's output. It then sends `{"__bluffproof_probe__": null}` on both routes and
expects a string error back. A wrong reply fails the `Corpus` stage, as in
`Built-oracle scenario audit failed:` followed by
`spec "01-rate-limit", route "01-rate-limit", scenario "A request consumes the final token": expected {"allowed":true,"rejected":false,"remaining":0}, got {"allowed":true}`.
It tests the compiled binary end to end, so a crash, a reply after more than 5 seconds or
an extra reply line fails here even when the `example` proofs pass.

**The theorems.** Each `Rule:` gets a stub that states nothing and proves it with `sorry`:

```lean
-- Rule 2: Charge the cost of accepted requests
theorem rule_2_charge_the_cost_of_accepted_requests (input : SpecInput) :
    evaluate input = evaluate input := by
  sorry
```

Replace the statement with the rule as a property of `evaluate` for every input, and
replace `sorry` with a proof:

```lean
-- Rule 2: Charge the cost of accepted requests
theorem rule_2_charge_the_cost_of_accepted_requests (input : SpecInput)
    (h : input.used + input.cost ≤ input.limit) :
    (evaluate input).rejected = false ∧
      (evaluate input).remaining + input.used + input.cost = input.limit := by
  simp [evaluate, h]
  omega
```

The other two rules follow the same pattern, as in
[RateLimit.lean](../../examples/bdd-rate-limit/formal/Specs/RateLimit.lean). With all three
proved, `bluffproof verify --proof-only` passes.

```text
bluffproof verify PASSED: 1/1 specs, 3 theorems, 8 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 7.5s
Lean proofs passed. Oracle parity skipped.
```

The Forbidden Scan also rejects `partial`, `native_decide`, `set_option`, `axiom`, macros
and the rest of [its list](../explanation/how-it-works.md#forbidden-scan). Prove with
`decide`, `rfl`, `simp` and `omega`, and keep recursion structural or bounded by
`termination_by`.

A spec must mean what its text says. So `notation`, `variable`, `include`, `local`, `scoped`,
`export` and most other commands are not allowed: write the binders in each theorem and call
functions by name. An instance must be for a type you declare, and a declaration cannot take a
name such as `min` or `true` that Lean already uses for the same arguments. See
[Meaning check](../explanation/how-it-works.md#meaning-check).

### How verify checks the theorems

`verify` holds a compiled feature to three checks. Spec Discovery runs the first two
before Lean builds anything, and the Axiom Audit runs the third on the elaborated
theorems.

1. **Sync.** The generated blocks of the module and of every parity test match the
   feature, as live code rather than inside a comment or string, with the Lean blocks
   directly in `namespace Specs.RateLimit`. This is what `compile --check` tests.
2. **One theorem per rule.** Every `Rule:` has its own public theorem in the module's
   namespace. A theorem counts for rule `k` when it is named `rule_<k>_<title in snake_case>`
   or when the line right above it is the comment `-- Rule <k>: <Title>`, so you can rename
   a theorem as long as the comment stays. Two rules cannot share one theorem. A missing
   theorem fails with
   `missing a distinct public theorem for Rule 2: Charge the cost of accepted requests (expected rule_2_charge_the_cost_of_accepted_requests or an immediately preceding rule annotation)`,
   and a stub such as `evaluate input = evaluate input` fails with
   `public theorem Specs.RateLimit.rule_2_charge_the_cost_of_accepted_requests has a tautological conclusion`.
3. **No vacuous statement.** The Axiom Audit runs a `MetaM` check on every public theorem
   of the module after Lean elaborates it. It keeps `Specs.RateLimit.evaluate` and
   `evalWireJson` opaque, so no tactic in the check can unfold the model, and reports the
   first of these that applies:

   | Reason | The statement |
   |---|---|
   | `missing model reference` | Applies `Specs.RateLimit.evaluate` (or `evalWireJson`) in no hypothesis and not in the conclusion. A decoy definition of the module with the same body as `evaluate` does not count. |
   | `missing universal input parameter` | Never applies `evaluate` to a term built from one of the theorem's universally bound, non-`Prop` parameters, such as `input`. A call on closed literals, as in `(evaluate { cost := 2, limit := 10, used := 8 }).allowed = true`, fails. Scenarios belong in the feature. |
   | `contradictory hypothesis` | Has hypotheses that `contradiction`, `trivial`, `omega` or `simp_all` turn into `False` together, after case splits on up to three `Option` values, such as `input.cost < 0` for a `Nat`, or `input.used < input.limit` next to `input.limit < input.used` |
   | `tautological conclusion` | Still holds when every model call is replaced by a fresh opaque variable, by `rfl`, `trivial`, `decide`, `omega` or `simp_all`, after case splits on up to three `Bool` or `Option` values. `(evaluate input).remaining ≤ (evaluate input).remaining + input.cost` fails this way. The module's non-recursive helper definitions are unfolded first, so a helper such as `def bounded (out : SpecOutput) : Prop := out.remaining ≤ out.remaining + 1` cannot hide the tautology in `bounded (evaluate input)`. |

   A failure names the theorem and the reason, as in
   `VACUOUS_THM:Specs.RateLimit.rule_3_preserve_available_capacity_when_a_request_is_rejected:contradictory hypothesis`.

Helper lemmas marked `private` are exempt from the last two checks, and the Axiom Audit
still checks their axioms. Run
`bluffproof compile` after adding or renaming a public theorem, which regenerates the check
module, then iterate on the proofs with `bluffproof verify --proof-only`.

These checks reject statements that say nothing. They cannot tell whether a statement says
everything the rule means. A theorem about `rejected` alone would pass for rule 2, which
also promises the remaining capacity. Read each theorem against its rule's prose before
you trust it, the way you would review any test.

## 4. Connect the parity test

The generated test starts `BLUFFPROOF_ORACLE_BIN` once and keeps it open. It sends every
scenario and checks both the oracle and your implementation against the feature's output,
then compares the two on the inputs saved in `specs/corpus/01-rate-limit.jsonl`, on inputs at
the constants of the model, the theorem statements and the feature, and on 1,000 sampled
inputs, or on every combination when the input is only booleans, enums and objects of those and there are at most 1,000 of them, then
sends malformed inputs and expects an error reply for each. The file has two generated
blocks and your adapter between them:

```text
// BEGIN GENERATED PARITY HARNESS             rewritten by every compile
  imports, SLUG, SCHEMA, GUIDE, SCENARIOS, INVALID_INPUTS, the sampler, the oracle client
// END GENERATED PARITY HARNESS
fn evaluate(input: &Json) -> Json             yours, kept by compile
// BEGIN GENERATED PARITY TESTS               rewritten by every compile
  scenario replay, saved, guided and sampled inputs, shrinking, wire-rejection checks
// END GENERATED PARITY TESTS
```

TypeScript uses the same `//` markers and Python uses `#`. For every comparison that
passes, the test appends one JSON line,
`{"spec":"01-rate-limit","harness":"rust","input":<input>,"actual":<your output>}`, to the file that `verify`
names in `BLUFFPROOF_PARITY_REPORT`. The `actual` value is whatever your `evaluate` adapter
returned, so the adapter is part of the trusted test harness. `verify` pairs each line with
a non-error reply that its oracle shim recorded for the same input, one reply per line.
Then it asks the oracle for that input again and checks `actual` against the answer. The suite fails unless `verify` finds:

- at least 3,201 suite-reported comparisons that match the oracle: 1,000 generated inputs,
  8 scenario rows and 2,193 guided inputs. `01-rate-limit` has number fields, so it samples. A feature
  whose fields are only booleans, enums and objects of those, with at most 1,000
  combinations, sends each combination once, and the minimum is that count plus the
  scenario rows
- a comparison for every scenario row of the feature
- every combination, when the feature is one of those small finite domains, so a repeated
  input cannot hide a missing cell. Any other schema needs at least 200 distinct inputs, or
  fewer when the schema allows fewer than 400
- a comparison for every saved input and for every
  [guided input](../explanation/how-it-works.md#which-inputs-are-compared)
- at least as many non-error oracle replies to requests naming `01-rate-limit` as
  comparisons. For this feature that is 3,201. Replies on the `rate-limit` alias can back a
  comparison but do not count here.
- the record that the test writes as its last step, so code that ends the process early fails

The adapter starts as a lookup of the scenario outputs. A `verify` run that runs the suites
refuses to start them while live code outside the two generated blocks still names
`SCENARIOS`, with
`tests/01_rate_limit_oracle.rs uses the scaffolded SCENARIOS lookup. Replace it in evaluate with a call to the production implementation.`
`compile --check` and `verify --proof-only` do not run this check. Write the implementation in `src/lib.rs`, as in the example's
[lib.rs](../../examples/bdd-rate-limit/src/lib.rs), and replace the adapter with a call to
it. The package that `init` created is `bdd-01-rate-limit`, so the library is
`bdd_01_rate_limit`:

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

In a project with its own `Cargo.toml`, use that package's name instead. The example's
package is `bluffproof-bdd-rate-limit`, so its test calls
`bluffproof_bdd_rate_limit::evaluate`.
[Getting started](../getting-started.md#6-connect-the-parity-test) shows the adapter in
TypeScript and Python. Then run everything.

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify PASSED: 1/1 specs, 3 theorems, 8 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Rust (1.8s, 3201 suite-reported comparisons matched oracle): cargo test --locked --workspace
  Duration: 4.1s
```

An off-by-one in the implementation, `cost < remaining` where the example has
`cost <= remaining`, rejects a request that would use the last tokens:

```text
bluffproof verify FAILED: 1/1 specs, 3 theorems, 8 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Rust (757ms): cargo test --locked --workspace
  Duration: 2.0s

Counterexample (Rust suite)
  Input: {"cost":2,"limit":10,"used":8}
  Expected: {"allowed":true,"rejected":false,"remaining":0}
  Actual: {"allowed":false,"rejected":true,"remaining":2}
```

The generated tests in all three languages fail with `counterexample input:`,
`expected:` and `actual:` lines, which the report shows as `Input`, `Expected` from the
oracle and `Actual` from your code.

## 5. Change a feature

Edit the feature and run `bluffproof compile` again. It rewrites the three generated Lean
blocks and the check module, appends a `sorry` stub for every `Rule:` that has no theorem
yet, and keeps your model and proofs. A stub `evaluate` or theorem that nobody has edited
follows the feature. A rule you delete or rename leaves the theorem you proved behind, and
`compile` exits 10 and names it until you remove it or change its `-- Rule <n>: <title>`
comment. See [Placeholders and edited code](../reference/cli.md#placeholders-and-edited-code).

`compile` also rewrites the two generated blocks of the parity test, so new scenarios,
renamed fields and new invalid-wire inputs reach the test while your adapter stays. A new
or renamed field still needs the same change in the adapter. An existing test at the
generated path must keep all four markers as live code. With a marker missing, reordered or
commented out, `compile` stops with
``tests/01_rate_limit_oracle.rs is missing valid Bluffproof parity markers. Run `bluffproof compile --force-tests`.``
`bluffproof compile --force-tests` replaces the whole test, adapter included, with a fresh
copy.

Until `compile` runs, `verify` stops in Spec Discovery with the same `is out of sync`
message as `compile --check`. A renamed rule is the exception, because no generated block
holds a rule title. The old theorem no longer matches the new title, so `compile --check`
and Spec Discovery fail with
`missing a distinct public theorem for Rule 2: Charge the full cost of accepted requests (expected rule_2_charge_the_full_cost_of_accepted_requests or an immediately preceding rule annotation)`.
Change its `-- Rule 2:` comment to match, or run `compile`, which appends a new stub and names
the old theorem, then move the proof into the stub and delete the old theorem.

## Gherkin reference

`compile` accepts this subset of Gherkin, in classic `.feature` files and in Cucumber
Markdown `.feature.md` files. The tables below use the classic syntax, and
[Cucumber Markdown](#cucumber-markdown) shows how each construct looks in Markdown. Every
error names the file and line, for example
`error: specs/01-rate-limit.feature: line 18: Examples require a Scenario Outline` when
`Examples:` follows a plain `Scenario:`.

| Construct | Meaning |
|---|---|
| `# text` | A comment line, ignored |
| `@slug(<slug>)` | Before `Feature:`, at most once. Sets the slug, the module name and the oracle routes. |
| `@enum(<field>: <a>, <b>)` | Before `Feature:`. Values of `<field>` must be one of the variants, which become a Lean `inductive`. A variant uses letters, digits, `-` and `_`, and cannot be a name that Lean declares for every type, such as `rec` or `casesOn`. Every declared field must be bound somewhere. |
| `@int(<field>, <field>)` | Before `Feature:`. Makes the fields signed integers. See [Signed integers](#signed-integers). |
| `@optional(<field>, <field>[])` | Before `Feature:`. Lets a field, or the elements of an array, be `null`. See [Optional values](#optional-values). |
| `Feature: <title>` | Required. Lines up to the first keyword are a description. |
| `Background:` | Steps added to every scenario in its scope. One before the first scenario of the feature, and one at the top of each `Rule:`. |
| `Rule: <title>` | A rule to prove. Its theorem stub is `rule_<n>_<title in snake_case>`. Lines up to the first keyword are a description. |
| `Scenario: <title>` | One `example` and one replayed parity case. |
| `Scenario Outline:`, `Scenario Template:` | Expanded once per row of each `Examples:` or `Scenarios:` table. See [Outlines](#outlines). |
| `Given` | Input bindings |
| `When` | Prose. Text that reads as a value, such as `limit is 5`, is refused because nothing would check it. |
| `Then` | Output bindings. Every scenario needs at least one. |
| `And`, `But`, `*` | Continue the previous `Given`, `When` or `Then` of the same scenario or background, so none of them can come first |

A scenario checks one input against one output, so every `Given` and `When` comes before the
first `Then`. Put a note on a line that starts with `#`: other text inside a scenario or
background is refused, and so are tags such as `@skip` below `Feature:`, keywords in another
case and `# language:` other than `en`.

A step binds values in one of three ways. When a step has a DataTable or a DocString, its
own text is prose and must not hold a value.

| Form | Syntax |
|---|---|
| Inline | `key is value` or `key = value`, separated by `,` or ` and ` |
| DataTable | The header `\| field \| value \|`, then one row per field. `\|`, `\\` and `\n` escape a pipe, a backslash and a newline. In a quoted cell only `\|` is an escape of the table, and the others are those of JSON. |
| JSON DocString | A JSON object between `"""` or `"""json` and `"""`. Each member is a binding. Nested objects and arrays need this form. |

| Value | Lean type |
|---|---|
| `true`, `false` | `Bool` |
| An integer from `0` to `9007199254740991` | `Nat` |
| An integer from `-9007199254740991` to `9007199254740991` in an `@int` field | `Int` |
| `null`, or a value of any type in this table, in an `@optional` field | `Option` of the value's type |
| `"quoted text"`, with JSON escapes | `String` |
| One bare word, such as `standard` | `String`, or the variant of an `@enum` field |
| A JSON object | A generated `structure`, such as `SpecInput_Parcel` for the `parcel` field |
| A JSON array | `List` of its element type |

Decimals are rejected, because they are not exact in any of the languages. Use whole minor
units instead, such as `cents is 1999` for 19.99. Exponents such as `1e3`, `-0`, and
integers whose magnitude is above `9007199254740991` are rejected too, and so are a negative
number in a field without `@int` and `null` in a field without `@optional`. A key starts with a lowercase letter and continues with letters and digits, so `camelCase`
works and `snake_case` does not. Lean keywords such as `match`, `from`, `at` and `end` are
rejected. Every scenario binds the same input keys and the same output keys, with the same
types at every depth. Two scenarios with the same input and different outputs are
rejected, and so is an array that is empty in every scenario, which has no element type.

There is no map type. Write a map or dictionary as an array of entries, each an object with
the same keys, such as `{"stock": [{"sku": "a1", "count": 3}, {"sku": "b2", "count": 0}]}`.
An array can hold the same key twice and has an order, so say in a rule what a repeated key
means, and sort the entries in the output.

### Text without quotes

A value without quotes is `true`, `false`, `null`, an integer, or one word. A word starts with
a letter, continues with letters, digits, `-`, `_` and `.`, and ends with a letter or digit.
Everything else needs double quotes, as in `reason is "over the limit"`, because a person could
read it as something other than text. `compile` stops and names the likely intention:

| Written | Instead |
|---|---|
| `ok is not true`, `ok is True`, `ok is yes` | `ok is false`, `ok is true` |
| `count is >= 5`, `count is at least 5` | One exact value. The condition belongs in the `Rule:`. |
| `count is 1 # one` | The comment on its own line |
| `tags is [1, 2]` | A JSON DocString |
| `weight is 5 kg`, `rate is 10%`, `price is $7` | A number, with the unit in the name: `weightKg is 5` |
| `count is 1_000`, `count is 007` | `count is 1000`, `count is 7` |
| `day is 2026-01-31` | `day is "2026-01-31"` |
| `count is **1**`, `` count is `1` ``, `name is 'bob'` | `count is 1`, `name is "bob"` |
| `note is none`, `note is empty` | `note is null` with `@optional(note)`, `note is ""` |
| `left is limit`, where `limit` is another field | The value itself |

The words `yes`, `no`, `on`, `off`, `none`, `nil`, `undefined`, `missing`, `absent`, `empty`,
`nan`, `inf` and `infinity`, and `true`, `false` and `null` with capital letters, need quotes
unless they are variants of the field's `@enum`. A character that a reader cannot see, such as a zero-width
space or a no-break space, is refused in quotes too. Write it as `\u200b`.

After it compiles, `compile` prints the type of every field in one line per feature. Read it
once: a number that arrived as `String` was not written as a number.

```text
Fields read from the scenarios, input => output:
  RateLimit: cost: Nat, limit: Nat, used: Nat => allowed: Bool, rejected: Bool, remaining: Nat
```

### Outlines

`<column>` placeholders work in the title, steps, table cells and DocStrings of a
`Scenario Outline:`. A column can have any name, and a placeholder without a column is an error.

- Every column must supply a value of a `Given` or `Then` step. To keep a column as a note, put
  it in the title: `Scenario Outline: <case>`. A column that nothing uses is an error, because
  its values would look checked.
- A cell follows the rules for text without quotes where its placeholder stands alone, so write
  `"salt, pepper"` in the cell. Inside quotes, as in `"<name>"`, the cell is plain text.
- In JSON, a placeholder outside quotes needs a cell that is a JSON value.
- A second table needs its own `Examples:` line.

### Signed integers

`@int(delta)` makes every number field called `delta` a Lean `Int`, in inputs and outputs, at
any depth and inside arrays. A negative number never changes a type by itself, because one
new scenario would then change the model and every proof about it. Without the tag, `compile`
stops and names the tag to add.

### Optional values

`@optional(note)` makes every field called `note` an `Option`. The absent value is the bare
word `null`, as in JSON. `"null"` in quotes is a string. The
key itself is always required: a request without it is rejected. `@optional(tags[])` makes
the elements of the array `tags` optional instead of the array, and `@optional(grid[][])` the
elements of its inner arrays. At least one scenario must give the field a value, which
decides its type.

```gherkin
@slug(03-withdrawal) @int(balance, left) @optional(limit, reason)
Feature: Withdrawal

  Rule: An account without a limit can go below zero

    Scenario: No limit
      Given balance is 10, amount is 25 and limit is null
      Then left is -15 and reason is null

  Rule: A withdrawal never passes the limit

    Scenario: Past the limit
      Given balance is 10, amount is 25 and limit is 5
      Then left is 10 and reason is "over the limit"
```

`SpecInput` gets `amount : Nat`, `balance : Int` and `limit : Option Nat`, and `SpecOutput`
gets `left : Int` and `reason : Option String`. The parity tests also try negative numbers,
both signs of each constant in the model, and `null`.

In the adapter, an `@int` input is `Json::Int` in Rust and a `number` or `int` elsewhere. An
absent value is `Json::Null` in Rust, `null` in TypeScript and `None` in Python. A TypeScript
implementation that returns `-0` in a feature with an `@int` field is compared as if it
returned `0`.

### Where Lean arithmetic differs

The model is the reference, so parity fails when the implementation uses its language's own
arithmetic in these places. Decide which result you want, and write it in the model.

| In Lean | Result | Elsewhere |
|---|---|---|
| `a - b` on `Nat` | Stops at `0`: `3 - 5 = 0` | Rust panics or wraps on unsigned types. JavaScript and Python give `-2`. |
| `n / 0`, on `Nat` and `Int` | `0`, and `n % 0 = n` | Rust panics, Python raises, and JavaScript gives `Infinity` or `NaN` |
| `a / b` on `Int` | The remainder `a % b` is never negative: `-7 / 2 = -4` and `-7 / -2 = 4` | See the next table |

`Int` has three divisions:

| Lean | `-7` by `2` | `7` by `-2` | `-7` by `-2` | Same as |
|---|---|---|---|---|
| `a / b` | `-4` | `-3` | `4` | Rust `a.div_euclid(b)` |
| `Int.tdiv a b` | `-3` | `-3` | `3` | Rust `a / b`, JavaScript `Math.trunc(a / b)` |
| `Int.fdiv a b` | `-4` | `-4` | `3` | Python `a // b`, JavaScript `Math.floor(a / b)` |

To subtract below zero, use `Int`: `(input.used : Int) - input.limit`. To treat a zero divisor
as an error, give the output an optional field and return `none`.

An output outside the range of its type is an oracle error, not a number. Keep the model's
sums and products inside `9007199254740991`, for example with a rule that caps them.

This feature uses every construct except `@int` and `@optional`:

```gherkin
# Prices follow the 2026 carrier contract.
@slug(02-shipping-quote) @enum(speed: standard, express)
Feature: Shipping quote
  Price a parcel by its started kilograms and its delivery speed.

  Background:
    Given country is "DE"

  Rule: Standard delivery costs 450 cents per started kilogram

    Scenario: A parcel of exactly two kilograms
      Given speed is standard
      And the parcel
        """json
        {"parcel": {"grams": 2000}}
        """
      When the parcel is quoted
      Then cents is 900 and label = "standard, tracked"

  Rule: Express delivery doubles the standard price

    Background:
      Given speed is express

    Scenario Outline: An express parcel of <grams> grams
      Given the parcel
        """
        {"parcel": {"grams": <grams>}}
        """
      When the parcel is quoted
      Then cents is <cents>
      * the label
        | field | value            |
        | label | "express, tracked" |

      Examples:
        | grams | cents |
        | 1     | 900   |
        | 1001  | 1800  |
```

`SpecInput` gets `country : String`, `parcel : SpecInput_Parcel` and
`speed : SpecInput_Speed_Enum`, and `SpecOutput` gets `cents : Nat` and
`label : String`. The quoted label keeps its comma in an inline binding and in a table cell.

### Cucumber Markdown

A `.feature.md` file holds the same constructs in Markdown syntax. Every structural
keyword is a heading, every step is a list item, and a paragraph under `# Feature:` or
`## Rule:` is a description.

| Classic Gherkin | Cucumber Markdown |
|---|---|
| `@slug(<slug>)`, `@enum(<field>: <a>, <b>)`, `@int(<field>)`, `@optional(<field>)` | The tag in inline code on its own line above `# Feature:`, such as `` `@slug(02-shipping-quote)` ``. A bare tag line there works too. |
| `Feature: <title>` | `# Feature: <title>` |
| `Rule: <title>` | `## Rule: <title>` |
| `Background:` | `### Background:` |
| `Scenario: <title>` | `### Scenario: <title>` |
| `Scenario Outline:`, `Scenario Template:` | `### Scenario Outline:`, `### Scenario Template:` |
| `Examples:`, `Scenarios:` | `#### Examples:`, `#### Scenarios:`, followed by a GFM table whose header row is followed by a `\| --- \|` separator row |
| `Given`, `When`, `Then`, `And`, `But`, `*` | A list item that starts with `-`, `*` or `+`, such as `- Given limit is 10`, `- And the parcel` or `- \* tracked` (escape `*` as `\*` when formatting with Prettier) |
| DataTable | A GFM pipe table under the step: `\| field \| value \|`, a `\| --- \| --- \|` row and the bindings. The separator row is optional (include it when using Prettier `--prose-wrap always`). |
| JSON DocString | A fenced code block under the step, opened with ```` ```json ````, ```` ``` ```` or `~~~json` |
| `# text` comment | `<!-- text -->`. A line that starts with `#` is a heading. Close an inline comment on the same line, while standalone `<!-- ... -->` blocks can span lines. |

A `Rule:` or `Scenario:` line without its heading, or a line that starts with `Given`,
`When`, `Then`, `And` or `But` without a list bullet, stops `compile` with an error, so a
rule or scenario never turns into a description by accident. Start a description sentence
with another word. In a `Scenario Outline`, `<col>` placeholders outside JSON code fences
may also be written in inline code such as `` `<grams>` `` so Markdown previewers do not
strip them as HTML tags.

The reader follows CommonMark for the block structure around headings. An indented line
continues the paragraph or list item above it, an HTML comment line closes a paragraph, a
blockquote right after a list ends the list, a bare `##` is an empty heading, a backtick in
the info string means the line does not open a backtick fence, and `\<!--` is text rather
than a comment opener. A section heading that CommonMark places inside a paragraph, a list
item or a blockquote, such as `- ### Scenario: Hidden`, `> ## Rule: Hidden` or an indented
`### Scenario:` under a list item, stops `compile` with
`a Gherkin section heading must be a top-level Markdown heading with ASCII spaces, not inside a paragraph, list item, or blockquote`,
so a scenario cannot drop out of the feature unnoticed. The same error covers a heading
whose `#` run is followed by a no-break space instead of an ASCII space. A keyword heading
with a Unicode space around the keyword, such as a no-break space in
`### Scenario Outline:` or after `### `, fails with
`a Gherkin section heading must use ASCII spaces around its keyword`.

The shipping quote above, as `specs/02-shipping-quote.feature.md`:

````markdown
<!-- Prices follow the 2026 carrier contract. -->
`@slug(02-shipping-quote)`
`@enum(speed: standard, express)`
# Feature: Shipping quote

Price a parcel by its started kilograms and its delivery speed.

### Background:

- Given country is "DE"

## Rule: Standard delivery costs 450 cents per started kilogram

### Scenario: A parcel of exactly two kilograms

- Given speed is standard
- And the parcel
  ```json
  {"parcel": {"grams": 2000}}
  ```
- When the parcel is quoted
- Then cents is 900 and label = "standard, tracked"

## Rule: Express delivery doubles the standard price

### Background:

- Given speed is express

### Scenario Outline: An express parcel of <grams> grams

- Given the parcel
  ```
  {"parcel": {"grams": <grams>}}
  ```
- When the parcel is quoted
- Then cents is <cents>
- And the label
  | field | value            |
  | ----- | ---------------- |
  | label | "express, tracked" |

#### Examples:

| grams | cents |
| ----- | ----- |
| 1     | 900   |
| 1001  | 1800  |
````

## Hand-written Lean modules

Without `--bdd` or `--from`, `init` scaffolds a prose Markdown spec, `specs/<slug>.md`, and
a starter Lean module that `compile` never touches:

```bash
bluffproof init --name 01-rate-limit --lang rust
```

`init` never overwrites a file. It creates whichever of these do not exist yet, plus the
agent files unless you pass `--no-agents`.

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

Replace the starter theorem with properties of your model. `verify` fails a module without a
theorem, and one with a public theorem that holds by its form alone, such as `True` or `x = x`.

When `formal/Specs.lean` or `formal/Main.lean` already exists, `init` leaves it alone and
prints the lines to add under `Next steps`.

[examples/rust-semver](../../examples/rust-semver) is a finished spec of this shape and is
quoted below.

**The rules.** `specs/01-rate-limit.md` is what a reviewer reads. The corpus specs under
[specs/](../../specs/README.md) all use the same sections.

| Section | Holds |
|---|---|
| Context | The problem and the boundary cases that make it worth a spec |
| Wire contract | Every input and output type as JSON, with `camelCase` keys and the `uint` range |
| Rules | Numbered, testable statements, each opening with a label such as `**Rule 3 (Clock monotonicity):**` |
| Proofs | Optional table mapping each theorem and `example` to what it shows |
| Acceptance tests | Given, When, Then scenarios with concrete values |

**Types.** Each wire type is a `structure` or `inductive` deriving `FromJson` and
`ToJson`, so Lean's JSON layer encodes them, and `DecidableEq`, so `decide` can check
`example` equalities:

```lean
structure SpecInput where
  requirement : Version
  candidate : Version
  deriving Repr, DecidableEq, FromJson, ToJson
```

**The model.** A total function from `SpecInput` to `SpecOutput`, close to the rules:

```lean
def evaluate (input : SpecInput) : SpecOutput :=
  { compatible := matchesCaret input.candidate input.requirement
    ordering := compareVersions input.requirement input.candidate }
```

**The wire decoder.** You write `evalWireJson` yourself. It checks exact keys at every
level, decodes the input, bounds every number with `checkSafeNat`, and returns the encoded
output:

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

**The check module.** Every public theorem in `RateLimit.lean` needs a line in
`RateLimitCheck.lean`, which you maintain by hand on this path:

```lean
import Specs.RateLimit

#print axioms Specs.RateLimit.evaluate_identity
```

A theorem without its line fails spec discovery with
``missing `#print axioms Specs.RateLimit.<name>` ``. Theorems marked `private`, `local` or
`scoped` need no line and do not count toward the report's theorem total, but the Axiom
Audit still checks them, and their axioms count toward the module's `axioms` in the JSON
report.

**The parity test.** The starter test sends 100 fixed values, 0 to 98 and
`9007199254740991`, through one oracle process, and returns early, or skips, when
`BLUFFPROOF_ORACLE_BIN` is unset. It reports each comparison in `BLUFFPROOF_PARITY_REPORT`.
That meets the minimum of 100 distinct inputs that `verify` sets for each hand-written spec,
but it checks only the starter identity model. Replace it with
a property test that:

- starts `BLUFFPROOF_ORACLE_BIN` once and keeps it running, sending one
  `{"spec":"rate-limit","input":<SpecInput>}` line per case and reading one reply line
- falls back to `formal/.lake/build/bin/bluffproof-oracle` when the variable is unset, so
  the test also runs under plain `cargo test`
- generates 1,000 or more inputs, weighted toward the edges the rules name, such as zero,
  one, the capacity and `9007199254740991`
- appends `{"spec":"rate-limit","input":<SpecInput>,"actual":<your output>}` as one line per
  case to the file named by `BLUFFPROOF_PARITY_REPORT`, before it asserts. `verify` checks
  these lines against the oracle itself. For an input that your code rejects, report
  `"actual":{"error":"<message>"}`
- compares parsed JSON values, never raw strings
- asserts with the oracle on the expected side, so a failure renders as a counterexample
  (see [Failure evidence](../explanation/how-it-works.md#failure-evidence))
- sends a few invalid inputs and asserts that both the oracle and the implementation reject
  them

| Language | Guide | Example harness | Property framework |
|---|---|---|---|
| TypeScript | [TypeScript](typescript.md) | [lru_oracle.test.ts](../../examples/typescript-lru-cache/tests/lru_oracle.test.ts) | `fast-check`, `numRuns: 1000` |
| Python | [Python](python.md) | [test_cidr_acl_oracle.py](../../examples/python-cidr-acl/tests/test_cidr_acl_oracle.py) | `hypothesis`, `max_examples=1000` |
| Rust | [Rust](rust.md) | [oracle_parity.rs](../../examples/rust-semver/tests/oracle_parity.rs) | `proptest`, 1,000 cases |

The Python example words its mismatch messages as
`Value mismatch at <path>: got <actual>, expected <expected>`, so the report shows its
falsifying example but not an expected and actual diff.

Check the Lean side with `bluffproof verify --proof-only`, then the whole spec with
`bluffproof verify --require-suites`. If your test command is not
`cargo test --locked --workspace`, `./node_modules/.bin/vitest run` or `pytest` in the
project root, declare it in [`.bluffproof.toml`](../reference/config.md).
