# Getting started

This page takes one spec, `01-clamp`, from a Cucumber Markdown feature to a passing
`bluffproof verify --require-suites` in a TypeScript, Python or Rust project, then plants a
bug for the oracle to catch. It assumes `bluffproof` is installed. See
[Install](install.md). TypeScript and Python projects do not need a Rust toolchain.

Each part of a spec has its own author and its own check.

| Part | Written by | Checked by |
|---|---|---|
| `specs/01-clamp.feature.md` | You, in Gherkin written as Markdown | A reviewer |
| Generated blocks in `formal/Specs/Clamp.lean` | `bluffproof compile` | `compile --check`, Lake Build for every scenario, and a replay of every scenario through the built oracle |
| `evaluate` and the theorems in `formal/Specs/Clamp.lean` | You, or your coding agent | Lean's kernel, in the first four stages of `verify` |
| `bluffproof-oracle` | Lake, from the Lean model | Trusted, like Lean's compiler and `formal/Main.lean` |
| `tests/` parity test | `bluffproof compile`, connected to your code by you | Oracle Parity, the fifth stage |

Steps 5 and 6 are the part a coding agent can do for you. [Coding agents](guides/agents.md)
shows the prompt, and step 10 below has a short version.

## 1. Scaffold

From your project root, the directory that holds `package.json`, `pyproject.toml`,
`Cargo.toml` or `.git`, run:

```bash
bluffproof init 01-clamp --bdd --lang ts
```

`init` writes a one-scenario starter feature, compiles it, and installs the agent files. It
prints the files it created and the next step:

```text
specs/01-clamp.feature.md         the starter feature
formal/Specs/Clamp.lean           generated types, decoder and example, a stub model and theorem
formal/Specs/ClampCheck.lean      one #print axioms line per theorem
formal/Main.lean                  reads JSON lines and routes "01-clamp" to Clamp.evalWireJson
formal/lakefile.toml              plus lean-toolchain, lake-manifest.json, Specs.lean and Specs/OracleWire.lean
tests/01_clamp.oracle.test.ts     the parity test
AGENTS.md, CLAUDE.md, GEMINI.md   plus .claude/, .codex/ and .agents/, see Coding agents
```

In a project root without a manifest, `init` also writes a minimal `package.json`,
`pyproject.toml`, or `Cargo.toml` with `Cargo.lock` and an empty `src/lib.rs`. `--lang`
picks the parity test:

| `--lang` | Parity test | Suite command without extra dependencies |
|---|---|---|
| `ts` | `tests/01_clamp.oracle.test.ts` | `node --test tests/01_clamp.oracle.test.ts` |
| `python` | `tests/test_01_clamp_oracle.py` | `python3 -m unittest discover -s tests -p test_*_oracle.py` |
| `rust` | `tests/01_clamp_oracle.rs` | `cargo test --locked --workspace` |

`node --test` runs the TypeScript test only on a Node.js release that strips TypeScript
types by default: Node 22.18 or later on the 22.x line, or Node 23.6 and later. With vitest or pytest installed, `verify` runs those instead, as step 6
describes. Pass `--no-agents` to skip the agent files.

## 2. Install Lean

```bash
bluffproof toolchain --local
```

This installs elan and the version pinned in `formal/lean-toolchain` into `.elan/`, where
`verify` finds it without a `PATH` change. Add `.elan/` and `formal/.lake/` to
`.gitignore`.

## 3. Write the feature

The starter feature is Gherkin written as Markdown. It specifies an identity function:

```markdown
`@slug(01-clamp)`
# Feature: Clamp

## Rule: The result equals the input value

### Scenario: Identity round trip

- Given value is 3
- When the input is evaluated
- Then result is 3
```

Replace the whole of `specs/01-clamp.feature.md` with the clamp:

```markdown
`@slug(01-clamp)`
# Feature: Clamp a value into bounds

clamp(value, low, high) returns min(max(value, low), high).

## Rule: Result within bounds

### Scenario: A value inside the bounds is unchanged

- Given value is 5 and low is 2 and high is 10
- When the value is clamped
- Then result is 5

### Scenario Outline: A value outside the bounds moves to the nearest bound

- Given value is <value>, low is <low>, high is <high>
- When the value is clamped
- Then result is <result>

#### Examples:

| value            | low | high             | result           |
| ---------------- | --- | ---------------- | ---------------- |
| 0                | 2   | 10               | 2                |
| 15               | 2   | 10               | 10               |
| 9007199254740991 | 0   | 9007199254740991 | 9007199254740991 |

## Rule: High wins when the bounds cross

### Scenario: A low bound above the high bound returns high

- Given value is 0 and low is 8 and high is 0
- When the value is clamped
- Then result is 0
```

Headings carry the keywords, `# Feature:`, `## Rule:` and `### Scenario:`, and each step is
a list item. `Given` binds the input fields `value`, `low` and `high`, `Then` binds the
output field `result`, and `When` is prose. Each `Rule:` becomes a theorem you prove for every input,
and each scenario row becomes a concrete case. The second rule fixes the answer when `low`
is above `high`, a case that implementations get wrong and unit tests skip.
[Writing a spec](guides/writing-a-spec.md#gherkin-reference) lists every construct that
`compile` accepts, and how each one looks in Markdown and in a classic Gherkin
`specs/01-clamp.feature` file, which `compile` reads too.

## 4. Compile

`compile` keeps everything outside the generated blocks of `formal/Specs/Clamp.lean`,
including the theorem it wrote for the starter rule. That rule is gone from the feature, so
delete its theorem from `formal/Specs/Clamp.lean` first:

```lean
-- Rule 1: The result equals the input value
theorem rule_1_the_result_equals_the_input_value (input : SpecInput) :
    evaluate input = evaluate input := by
  sorry
```

Then compile:

```bash
bluffproof compile
```

`formal/Specs/Clamp.lean` now declares the new wire types between
`-- BEGIN GENERATED TYPES` and `-- END GENERATED TYPES`:

```lean
structure SpecInput where
  high : Nat
  low : Nat
  value : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  result : Nat
  deriving Repr, DecidableEq, FromJson, ToJson
```

The stub `evaluate` follows, outside every generated block. After it, `evalWireJson` in the
`GENERATED WIRE` block rejects missing or extra keys and numbers above 2^53 - 1 before
`evaluate` runs. The `GENERATED EXAMPLES` block holds one `example` per scenario row, five
in all, each proved by `first | decide | (simp [evaluate]; done) | rfl`, and the end of
the file has one stub per rule:

```lean
-- Rule 1: Result within bounds
theorem rule_1_result_within_bounds (input : SpecInput) :
    evaluate input = evaluate input := by
  sorry

-- Rule 2: High wins when the bounds cross
theorem rule_2_high_wins_when_the_bounds_cross (input : SpecInput) :
    evaluate input = evaluate input := by
  sorry
```

The stubs fail on purpose:

```bash
bluffproof verify --proof-only
```

```text
bluffproof verify FAILED: 0/0 specs, 0 theorems, 0 examples (leanprover/lean4:v4.36.0)
Failed stage: Forbidden Scan
  Proofs: failed | Corpus: skipped | Parity: skipped
  Duration: 1ms

Forbidden Scan details:
Forbidden Lean construct scan failed:
/home/dev/app/formal/Specs/Clamp.lean:72: forbidden 'sorry'
/home/dev/app/formal/Specs/Clamp.lean:77: forbidden 'sorry'
```

## 5. Write the model and prove the rules

Edit only outside the three `-- BEGIN GENERATED` blocks. The stub model sits between the
types block and the wire block and returns the output of the last scenario:

```lean
  def evaluate (_input : SpecInput) : SpecOutput :=
    { result := 3 : SpecOutput }
```

Replace it with the clamp in the same place, where `evalWireJson` below it can call it:

```lean
  def evaluate (input : SpecInput) : SpecOutput :=
    { result := min (max input.value input.low) input.high }
```

Replace each stub with its rule as a property of `evaluate`, and each `sorry` with a proof:

```lean
-- Rule 1: Result within bounds
theorem rule_1_result_within_bounds (input : SpecInput) (h : input.low ≤ input.high) :
    input.low ≤ (evaluate input).result ∧ (evaluate input).result ≤ input.high := by
  simp only [evaluate]
  omega

-- Rule 2: High wins when the bounds cross
theorem rule_2_high_wins_when_the_bounds_cross (input : SpecInput)
    (h : input.high < input.low) :
    (evaluate input).result = input.high := by
  simp only [evaluate]
  omega
```

`rule_1_result_within_bounds` states the bounds for every input with `low <= high`, and
`omega` proves it once `simp` has unfolded `evaluate`. A theorem belongs to a rule when it
carries the generated `rule_<n>_<title>` name or sits right under the rule's
`-- Rule <n>: <title>` comment, so keep the comment if you rename one. Then:

```bash
bluffproof verify --proof-only
```

```text
bluffproof verify PASSED: 1/1 specs, 2 theorems, 5 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: skipped
  Duration: 1.9s
Lean proofs passed. Oracle parity skipped.
```

Replacing `sorry` with `rfl` while keeping `evaluate input = evaluate input` does not pass.
Spec Discovery rejects it with
`public theorem Specs.Clamp.rule_1_result_within_bounds has a tautological conclusion`.
The Axiom Audit also rejects a vacuous theorem with `VACUOUS_THM:<theorem>:<reason>`. The
reason is `missing model reference` when it never applies `Specs.Clamp.evaluate` itself,
and `missing universal input parameter` when it calls `evaluate` only on fixed values. It is
`contradictory hypothesis` when the hypotheses are impossible together, such as
`input.high < 0`, and `tautological conclusion` when the statement still holds with
`evaluate` replaced by an arbitrary value.
[Writing a spec](guides/writing-a-spec.md#how-verify-checks-the-theorems) shows an example
of each.

A model that disagrees with a scenario fails Lake Build at that scenario's `example`. Even
under `--proof-only`, `verify` then builds `bluffproof-oracle` and replays every scenario
through it, under both `01-clamp` and `clamp`, plus one malformed request that must come
back as an error. A wrong reply fails the `Corpus` stage.

## 6. Connect the parity test

The generated test starts the oracle once, replays the five scenarios against both the
oracle and your code, compares the two on inputs at every constant your model uses and on
1,000 sampled inputs, and checks that the oracle rejects 17 malformed inputs. For each comparison it appends a JSON line with the
input and your code's `actual` output to the file named by `BLUFFPROOF_PARITY_REPORT`.
`verify` asks the oracle for each reported input again and compares the answer with `actual`. The value comes from your `evaluate` adapter, so the adapter is part of the trusted
test harness. Oracle Parity needs at least 1,005 suite-reported comparisons that match the
oracle, 1,000 plus one per scenario row,
covering every scenario row, every input at a constant of the model and at least 200
distinct inputs, and the same number of
non-error oracle replies to requests naming `01-clamp`. `01-clamp` has number fields, so it
stays on that sample. A feature whose fields are only booleans, enums and objects of those,
with at most 1,000 combinations, compares each combination once instead, and the minimum is
that count plus the scenario rows. Every combination has to appear. A hand-written suite for a Markdown
spec, without a feature, needs at least 100 distinct inputs that it reports the same way.

You do not need a scenario at every boundary. If the model says `input.value ≤ limit` with
`def limit := 100`, `verify` reads the 100 from the compiled model and makes the test compare
99, 100 and 101 in each number field. When your code disagrees with the oracle, the test
shrinks the input to the simplest one that still disagrees, and `verify` saves it to
`specs/corpus/01-clamp.jsonl`. Commit that file, and every later run compares it first.
[How it works](explanation/how-it-works.md#which-inputs-are-compared) has the details.

`compile` writes one parity test for each of `Cargo.toml`, `package.json` and
`pyproject.toml` at the project root, unless `.bluffproof.toml` has a `[suites]` table. If
you add a second manifest later, `compile --check` and `verify` report the missing test as
``tests/test_01_clamp_oracle.py is out of sync. Run `bluffproof compile`.`` until `compile`
writes it.

The test has two generated blocks, marked `BEGIN GENERATED PARITY HARNESS` and
`BEGIN GENERATED PARITY TESTS`, and an `evaluate` adapter between them that looks up the
scenario outputs until you point it at your implementation. `compile` rewrites the two
blocks whenever the feature changes and keeps the adapter, so put your import and your
`evaluate` between the blocks. An import inside a generated block is lost on the next
compile. Keep the four marker lines as live code: with one commented out or deleted,
`compile` stops with `is missing valid Bluffproof parity markers` until you restore it or
run `compile --force-tests`, which also resets the adapter. Until the adapter stops naming
`SCENARIOS`, `verify` refuses to run the suite with
`tests/01_clamp.oracle.test.ts uses the scaffolded SCENARIOS lookup. Replace it in evaluate with a call to the production implementation.`

### TypeScript

`src/clamp.ts`:

```ts
export function clamp(value: number, low: number, high: number): number {
  return Math.min(Math.max(value, low), high);
}
```

In `tests/01_clamp.oracle.test.ts`, replace the adapter below
`// END GENERATED PARITY HARNESS` with:

```ts
import { clamp } from '../src/clamp.ts';

function evaluate(input: Json): Json {
  const { value, low, high } = input as { value: number; low: number; high: number };
  return { result: clamp(value, low, high) };
}
```

`verify` runs `node --test` while vitest is neither installed nor declared in
`package.json`. After `npm install -D vitest`, run `bluffproof compile` once more: it
switches the generated block to `import { test } from 'vitest'`, and `verify` then runs
`./node_modules/.bin/vitest run`.

### Python

`src/clamp.py`:

```python
def clamp(value: int, low: int, high: int) -> int:
    return min(max(value, low), high)
```

In `tests/test_01_clamp_oracle.py`, replace the adapter below
`# END GENERATED PARITY HARNESS` with:

```python
from clamp import clamp


def evaluate(value):
    return {"result": clamp(value["value"], value["low"], value["high"])}
```

The generated block puts the project root and `src/` on `sys.path`, so the import works
under `python3 -m unittest` and under `pytest` without any `pythonpath` setting. `verify`
runs `pytest` once `.venv/bin/pytest` exists.

### Rust

`src/lib.rs`:

```rust
#[must_use]
pub fn clamp(value: u64, low: u64, high: u64) -> u64 {
    value.max(low).min(high)
}
```

In `tests/01_clamp_oracle.rs`, replace the `evaluate` adapter between the generated
blocks. The crate that `init` created is `bdd-01-clamp`, so its library is
`bdd_01_clamp`. In an existing crate, use its name from `Cargo.toml` instead.

```rust
fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else {
        panic!("clamp input is an object");
    };
    let number = |name| match &fields[name] {
        Json::Nat(value) => *value,
        value => panic!("expected {name} to be an integer, got {value:?}"),
    };
    let result = bdd_01_clamp::clamp(number("value"), number("low"), number("high"));
    Json::Object(BTreeMap::from([("result".into(), Json::Nat(result))]))
}
```

## 7. Run everything

```bash
bluffproof verify --require-suites
```

In the TypeScript project:

```text
bluffproof verify PASSED: 1/1 specs, 2 theorems, 5 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] TypeScript (1.1s, 1218 suite-reported comparisons matched oracle): node --test tests/01_clamp.oracle.test.ts
  Duration: 4.9s
```

The suite line names the command that `verify` ran and the number of comparisons it
matched against the oracle: 5 scenario rows, 213 inputs at constants and 1,000 samples. The Python project reports
`[ok] Python (915ms, 1218 suite-reported comparisons matched oracle): python3 -m unittest discover -s tests -p test_*_oracle.py`,
or the same with `pytest` once `.venv/bin/pytest` exists, and the Rust project
`[ok] Rust (2.1s, 1218 suite-reported comparisons matched oracle): cargo test --locked --workspace`.
Tests elsewhere, or
another command, need a [`.bluffproof.toml`](reference/config.md). `--require-suites`
fails the run when no suite is found.

A passing run also writes `formal/.lake/bluffproof-verified.json`, which the agent hooks
read to tell whether the latest edits were verified.

## 8. Break it on purpose

Check the bounds in the other order:

| Language | Wrong line |
|---|---|
| TypeScript | `return Math.max(Math.min(value, high), low);` |
| Python | `return max(min(value, high), low)` |
| Rust | `value.min(high).max(low)` |

It agrees with the model whenever `low <= high`, so a unit test written with ordinary
bounds passes. In the TypeScript project:

```text
bluffproof verify FAILED: 1/1 specs, 2 theorems, 5 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] TypeScript (301ms): node --test tests/01_clamp.oracle.test.ts
  Duration: 3.0s

Counterexample (TypeScript suite)
  Input: {"high":0,"low":8,"value":0}
  Expected: {"result":0}
  Actual: {"result":8}
  Actual: { result: 8 },
  Expected: { result: 0 },
```

The generated test fails with `counterexample input:`, `expected:` and `actual:` lines in
all three languages, and the report turns them into `Input`, `Expected` (the oracle) and
`Actual` (your code). Under `node --test`, the last two lines repeat the values from
Node's own assertion error. The Python and Rust projects report the same input and
values. The scenario for rule 2 catches the bug first, when the test replays it against
your code. Without that scenario, the generated inputs reach
the same case, because `verify` puts 0 and the values next to each constant in every number
field, and the generator draws small and large values for each field independently.

## 9. Ask the oracle directly

Every `verify` run of a compiled feature builds the oracle, `--proof-only` included. It is
an ordinary executable that reads JSON lines, which helps when a generated input is
rejected and you want to see why:

```bash
printf '%s\n' \
  '{"spec":"clamp","input":{"value":15,"low":2,"high":10}}' \
  '{"spec":"01-clamp","input":{"value":1,"low":2,"high":10}}' \
  '{"spec":"clamp","input":{"value":1,"low":2}}' \
  '{"spec":"clamp","input":{"value":1.5,"low":2,"high":10}}' \
  '{"spec":"clamp","input":{"value":1,"low":2,"high":10,"step":1}}' \
  | ./formal/.lake/build/bin/bluffproof-oracle
```

```text
{"result":10}
{"result":2}
{"error":"payload: missing required field 'high'"}
{"error":"non-canonical integer number token containing '.'"}
{"error":"payload: unknown field 'step'"}
```

`formal/Main.lean` accepts both `clamp` and `01-clamp` as the slug.
[Wire protocol](reference/wire-protocol.md) lists every rejection.

## 10. Hand the next change to an agent

`init` installed rules, a `bluffproof` skill and hooks for Claude Code, Codex and
Antigravity. After you add a rule to `specs/01-clamp.feature.md`, a prompt such as this one is
enough:

```text
I added a rule to specs/01-clamp.feature.md. Run bluffproof compile, prove the new rule stub
in formal/Specs/Clamp.lean without sorry, update src/clamp.ts if it disagrees, and finish
with bluffproof verify --require-suites.
```

The hooks make Claude Code and Antigravity ask before they edit the feature, and refuse the
edit in Codex. They deny edits inside the generated blocks, to the formal entrypoints
`formal/Main.lean`, `formal/Specs.lean` and `formal/lakefile.toml`, and to the hook files.
They send the agent back once if it stops before a passing `verify`. Codex's hooks use the matcher
`^(Bash|apply_patch)$`, so a native patch gets the same checks as a shell command.

The stop check compares a fingerprint of the project with the baseline that `SessionStart`
records for that session in `formal/.lake/bluffproof-sessions.json`, so edits the agent
commits mid-session still count. The fingerprint hashes the content and the three execute bits
of every file under the project root apart from build output, `docs/`, files such as
`README.md` and `LICENSE`, and the agent files. For a symbolic link it hashes both the link
target and the content it resolves to.
It also covers suite directories and programs outside the root that `.bluffproof.toml`
names in a suite's `cwd` or `command[0]`. Without a baseline for the session, the agent
stops only after a passing `verify`.
[Coding agents](guides/agents.md) has the details.

## Reading the report

The first line counts spec modules, audited theorems and `example` declarations, and names
the toolchain. The second line groups the five stages.

| Field | Stages |
|---|---|
| `Proofs` | Forbidden Scan, Lake Build, Kernel Check, Axiom Audit |
| `Corpus` | Lake Build, where every `example` is checked, and the replay of every scenario through the built oracle |
| `Parity` | Oracle Parity runs each suite, with its duration, its evidence and its command on its own `[ok]` or `[FAIL]` line |

A failing run adds a `Failed stage:` line and, for a suite failure, a `Counterexample`
section with the input, the oracle's value and your implementation's value. It then names the
failing scenario or rule with its line, what to do next and the file with the full log. The
exit code is 0 on success, 2 for a usage, config or toolchain problem, 11 for a proof, 12 for
a scenario and 13 for a parity failure. [Exit codes](reference/cli.md#exit-codes) lists all of
them, and [JSON reports](reference/json-report.md) has the same answer for scripts.

## Run an example

Each directory under [examples/](../examples) is a standalone project:

| Example | Under test | Harness |
|---|---|---|
| [bdd-access](../examples/bdd-access) | Which API token a signed-in user may create | Generated Rust test, all 6 requests |
| [bdd-rate-limit](../examples/bdd-rate-limit) | A fixed-window rate limiter, from a Gherkin feature | Generated Rust test, 1,000 cases |
| [openspec-shipping](../examples/openspec-shipping) | A shipping quote, from an OpenSpec capability | Generated Rust test, 1,000 cases |
| [typescript-lru-cache](../examples/typescript-lru-cache) | npm `lru-cache` (`LRUCache`) | `fast-check`, 1,000 cases |
| [python-cidr-acl](../examples/python-cidr-acl) | Python `netaddr` (`IPNetwork`) | `hypothesis`, 1,000 cases |
| [rust-semver](../examples/rust-semver) | Rust `semver` (`VersionReq`) | `proptest`, 1,000 cases |

From a checkout of this repository, after `bluffproof toolchain --local` at its root:

```bash
cd examples/bdd-rate-limit
bluffproof verify --require-suites
```

`verify` finds the checkout's `.elan/` from inside the example, so the toolchain is not
installed twice. The TypeScript and Python examples need `npm ci` or a `.venv/` in their
own directories first.

`examples/rust-semver/bluff/lib.rs` is a plausible agent-written replacement for that
example's implementation. Its own 10 unit tests pass, and the oracle catches its `^0.0.z`
bug. [A caught bluff](../examples/rust-semver/README.md#a-caught-bluff) shows how to run
both against it.

## Next

- [Coding agents](guides/agents.md) covers the installed hooks and prompts for new
  features, new rules and counterexamples.
- [Writing a spec](guides/writing-a-spec.md) lists every Gherkin construct in both file
  formats and covers
  hand-written Lean models.
- The [TypeScript](guides/typescript.md), [Python](guides/python.md) and
  [Rust](guides/rust.md) guides write a property test by hand with fast-check, Hypothesis
  or proptest, and cover monorepos and CI.
- [GitHub Action](guides/github-action.md) runs the same check on every pull request.
- [How it works](explanation/how-it-works.md) explains what each stage proves and what it
  does not.
