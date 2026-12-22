# Bluffproof

Bluffproof fuzzes your code against an oracle compiled from a Lean 4 model with
kernel-checked theorems, to catch the bugs that AI-written unit tests miss.

<p align="center">
  <a href="https://github.com/minikin/bluffproof/actions/workflows/ci.yml"><img src="docs/assets/badges/ci.svg" alt="CI"></a>
  <a href="https://crates.io/crates/bluffproof"><img src="docs/assets/badges/crates.svg" alt="crates.io"></a>
  <a href="#quick-start"><img src="docs/assets/badges/languages.svg" alt="languages"></a>
  <a href="LICENSE"><img src="docs/assets/badges/license.svg" alt="license"></a>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/hero-dark.webp">
    <img src="docs/assets/hero-light.webp" alt="Bluffproof on an agent-written semver caret matcher. One terminal shows the agent's own 10 unit tests passing and the next shows bluffproof verify failing Oracle Parity. Below them are the counterexample with its input, expected and actual values, and the Lean rule beside the Rust line that breaks it.">
  </picture>
</p>

A coding agent that writes an implementation and its unit tests from one prompt writes the
same assumptions into both. When the code has a boundary bug, the tests usually skip that
boundary too, and the suite passes. Bluffproof takes the expected value from somewhere
else. A person reviews a short Lean 4 model and its theorems, Lean's kernel checks the
proofs, Lake compiles the model into `bluffproof-oracle`, and your property tests in
TypeScript, Python or Rust compare the implementation with that binary on generated inputs.
There is no runtime library to depend on: the oracle is a process that reads and writes
JSON lines.

## A caught bluff

[examples/rust-semver](examples/rust-semver) checks Cargo's caret matching (`^M.m.p`). Its
`bluff/lib.rs` is what a coding agent writes from "implement `^M.m.p` matching and test
it": the same API without the `semver` crate, and 10 unit tests of its own. In a scratch
copy of the example with that file as `src/lib.rs`, `cargo test --lib` ends with:

```text
test result: ok. 10 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s
```

The same copy under `verify`:

```text
$ bluffproof verify --require-suites
bluffproof verify FAILED: 1/1 specs, 4 theorems, 3 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Rust (901ms): cargo test --locked --workspace
  Duration: 7.3s

Counterexample (Rust suite)
  Input: CaretQuery { requirement: SemverTriple { major: 0, minor: 0, patch: 3 }, candidate: SemverTriple { major: 0, minor: 0, patch: 4 } }
  Expected: Object {"compatible": Bool(false), "ordering": String("lt")}
  Actual: Object {"compatible": Bool(true), "ordering": String("lt")}
```

`Expected` is the Lean oracle and `Actual` is the bluff. It handles `^0.0.z` like
`^0.y.z`, so `^0.0.3` accepts `0.0.4`, where rule 3 of the spec says `^0.0.z` accepts only
`0.0.z`. The agent's `caret_0_0_3_accepts_itself_and_rejects_a_minor_bump` test tries
`0.0.3`, `0.1.0` and `0.0.2`, and never a later patch. `proptest` shrinks the same bug to
`^0.0.0` against `0.0.1`, the case in the image above.
[A caught bluff](examples/rust-semver/README.md#a-caught-bluff) has the commands, and
[caught-bluff-output.txt](docs/assets/hero/caught-bluff-output.txt) is the whole capture.

## Install

Install a pre-built binary from the GitHub release, or build the crate with Rust 1.88 or
newer:

```bash
cargo binstall bluffproof          # pre-built binary from the GitHub release
cargo install --locked bluffproof  # from crates.io
```

A TypeScript or Python project needs no Rust. Each
[release](https://github.com/minikin/bluffproof/releases) carries archives for Linux and
macOS with a `SHA256SUMS` file. These lines pick the archive for your OS and CPU, fetch it
and the checksums, check one against the other, unpack `bluffproof` into `~/.local/bin` and
run it. Every step runs only
when the one before it succeeded, so a failed download never gets checked against files
left over from an earlier attempt.

```bash
tag=v0.1.0
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) target=x86_64-unknown-linux-gnu ;;
  Linux-aarch64 | Linux-arm64) target=aarch64-unknown-linux-gnu ;;
  Darwin-x86_64) target=x86_64-apple-darwin ;;
  Darwin-arm64) target=aarch64-apple-darwin ;;
  *) target= ;;
esac
if command -v sha256sum >/dev/null; then check() { sha256sum -c -; }; else check() { shasum -a 256 -c -; }; fi
archive="bluffproof-$tag-$target.tar.gz"
base="https://github.com/minikin/bluffproof/releases/download/$tag"
[ -n "$target" ] \
  && curl --proto '=https' --tlsv1.2 -fsSLO "$base/$archive" \
  && curl --proto '=https' --tlsv1.2 -fsSLO "$base/SHA256SUMS" \
  && hash=$(awk -v f="$archive" '{ h = substr($0, 1, 64); s = substr($0, 65, 2) } length(h) == 64 && h !~ /[^0-9a-fA-F]/ && (s == "  " || s == " *") && substr($0, 67) == f { print h; n++ } END { exit (n == 1 ? 0 : 1) }' SHA256SUMS) \
  && printf '%s  %s\n' "$hash" "$archive" | check \
  && mkdir -p ~/.local/bin \
  && tar xzf "$archive" -C ~/.local/bin bluffproof \
  && "$HOME/.local/bin/bluffproof" --version
```

Add `~/.local/bin` to `PATH` if a bare `bluffproof` is not found. On Windows, install and run inside WSL2.
[Install](docs/install.md) has the other options, including a build of an unreleased
commit of `main`.

Lean is installed per project, not globally. Once `init` has pinned the version in
`formal/lean-toolchain`, this puts elan and that toolchain in `.elan/` at the project root,
where `verify` finds them without a `PATH` change:

```bash
bluffproof toolchain --local
```

## Quick start

Write the behavior as a Gherkin feature in Cucumber Markdown, `specs/<slug>.feature.md`: each
keyword is a heading and each step a list item, so the feature reads as a normal document on
GitHub. `bluffproof compile` turns it into a Lean model
with a strict JSON decoder, one example per scenario that Lean checks as it builds, one theorem stub per
`Rule:` and a parity test that runs over 1,000 generated inputs against the compiled oracle. You
or your coding agent then write the model, prove the rules and connect the test to the
production code. This is the whole feature from
[examples/bdd-rate-limit](examples/bdd-rate-limit):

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

`Given` sets fields of `SpecInput`, `Then` sets fields of `SpecOutput`, and `When` is free
text. Save the file as `specs/01-rate-limit.feature.md` and, from the directory that holds your
`Cargo.toml`, `package.json` or `pyproject.toml`, run:

```bash
bluffproof init 01-rate-limit --bdd --lang rust   # or --lang ts, --lang python
bluffproof toolchain --local
```

`init` keeps the feature you saved and compiles it. Without one, it writes a one-scenario
`specs/01-rate-limit.feature.md` for you to fill in. Classic Gherkin in
`specs/<slug>.feature` compiles the same way, and a project that uses OpenSpec can
[compile its capabilities in place](docs/guides/openspec.md). `compile` writes these files:

| Path | Contents |
|---|---|
| `formal/Specs/RateLimit.lean` | A stub `evaluate` that is yours, after a generated block with `SpecInput` and `SpecOutput` and before a generated `evalWireJson` block. A third generated block holds one `example` per scenario row, proved by `first \| decide \| (simp [evaluate]; done) \| rfl`. A `rule_<n>_<title>` theorem stub proved by `sorry` follows for each `Rule:`. |
| `formal/Specs/RateLimitCheck.lean` | A `#print axioms` line per theorem, for the Axiom Audit |
| `formal/Main.lean`, `formal/Specs.lean`, `formal/lakefile.toml` | The oracle's dispatch, the imports and the Lake project, kept in their generated form: `compile` rewrites them and `compile --check` rejects extra definitions or routes |
| `tests/01_rate_limit_oracle.rs` | The parity test. It replays every scenario, checks that malformed inputs are rejected, compares over 1,000 generated inputs, including the values next to each constant of the model, over one oracle process and records each comparison in `BLUFFPROOF_PARITY_REPORT` for `verify` to check against the oracle. Every `compile` refreshes its two generated blocks and keeps the `evaluate` adapter between them. |
| `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.claude/`, `.codex/`, `.agents/` | Rules, skills and lifecycle hooks for Claude Code, Codex and Antigravity. `--no-agents` skips them. |

The stubs fail `verify` until the work is done. The Forbidden Scan rejects `sorry`. Spec
Discovery needs a distinct theorem for every `Rule:` and rejects a conclusion such as
`evaluate input = evaluate input`. The Axiom Audit inspects each elaborated theorem and
rejects one that never applies `Specs.RateLimit.evaluate` itself to a universally bound
input, rests on contradictory hypotheses, or still holds with the model's output replaced
by an arbitrary value, helper definitions unfolded. `verify` also builds the oracle and replays every scenario through it. Three edits
remain. The model goes between the types block and the wire block.

```lean
  def evaluate (input : SpecInput) : SpecOutput :=
    let charged := input.used + input.cost
    if charged ≤ input.limit then
      { allowed := true, rejected := false, remaining := input.limit - charged }
    else
      { allowed := false, rejected := true, remaining := input.limit - input.used }
```

Each stub becomes a property of that model. The first rule:

```lean
-- Rule 1: Allow requests within the limit
theorem rule_1_allow_requests_within_the_limit (input : SpecInput) :
    (evaluate input).allowed = true ↔ input.used + input.cost ≤ input.limit := by
  by_cases h : input.used + input.cost ≤ input.limit
  · simp [evaluate, h]
  · simp [evaluate, h]
```

The other two rules are proved the same way, and
[RateLimit.lean](examples/bdd-rate-limit/formal/Specs/RateLimit.lean) in the example has
all three. The last edit replaces the scenario lookup in the test's `evaluate` adapter with
a call to your implementation, such as the example's
[src/lib.rs](examples/bdd-rate-limit/src/lib.rs). In a crate that `init` created that is
`bdd_01_rate_limit::evaluate(limit, used, cost)`, and in the example, whose crate is
`bluffproof-bdd-rate-limit`, it is `bluffproof_bdd_rate_limit::evaluate`. Until then,
`verify` refuses to run the suite with `uses the scaffolded SCENARIOS lookup`. Then the
whole check passes. The test writes one `{"spec","input","actual"}` JSON line per
comparison to `BLUFFPROOF_PARITY_REPORT`, and `verify` asks the oracle for each input again
and checks `actual` against the answer, requiring at least 3,201 matching comparisons: 1,000 generated
inputs, the 8 scenario rows and 2,193 inputs built from the constants of the model. A feature
whose fields are only booleans, enums and objects of those, with at most 1,000
combinations, lists every combination once instead, and that count plus the scenario rows
is the minimum. A repeated input cannot fill in a missing combination.

```text
$ bluffproof verify --require-suites
bluffproof verify PASSED: 1/1 specs, 3 theorems, 8 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Rust (430ms, 3201 suite-reported comparisons matched oracle): cargo test --locked --workspace
  Duration: 1.6s
```

### With a coding agent

`init` and `compile` install rules, a `bluffproof` skill and lifecycle hooks for Claude
Code, Codex and Antigravity. With them, an agent takes the three edits above from one
prompt.

```text
Implement specs/01-rate-limit.feature.md. Write evaluate in formal/Specs/RateLimit.lean,
prove every rule without sorry, implement the limiter in src/lib.rs, connect
tests/01_rate_limit_oracle.rs to it, and finish with bluffproof verify --require-suites.
```

The feature stays yours. Before an agent edits an existing `specs/*.feature.md` or
`specs/*.feature` file, the
hooks ask for your approval in Claude Code and Antigravity and refuse the edit in Codex.
They deny edits inside the generated Lean blocks, to `OracleWire.lean`, to the hook files
and to the verification stamp, and, while `specs/` holds a feature, to `formal/Main.lean`,
`formal/Specs.lean` and `formal/lakefile.toml`, which `compile` owns. Codex's hooks use the matcher `^(Bash|apply_patch)$`, so they
see both its shell and its native `apply_patch` tool, and they replay a patch's hunks on the
Lean module to tell a proof edit from a generated one. When the agent stops before a passing `bluffproof verify` covers its edits, they send
it back once with the command to run. A `SessionStart` hook records a baseline for each
session in `formal/.lake/bluffproof-sessions.json`, so edits the agent commits before
stopping still count, and a session without one stops only after a passing `verify`. That
baseline and the verification stamp hash the content, symbolic link targets and execute
bits of the project's files.
Antigravity's prompt for a feature edit appears even for an action you allowed before.
Codex asks you to review and trust the hooks in `.codex/hooks.json` when you first open
the project and again whenever a hook definition changes.
[Coding agents](docs/guides/agents.md) has the installed files, the hook behavior per agent
and prompts for new features, new rules and counterexamples.

[Getting started](docs/getting-started.md) builds a clamp the same way in TypeScript,
Python or Rust and plants a bug for Oracle Parity to catch.
[Writing a spec](docs/guides/writing-a-spec.md) lists every Gherkin construct that
`compile` accepts, in both formats.

## Quick start by hand

Without `--bdd` or `--from`, `init` scaffolds a prose Markdown spec and a starter Lean model that
you write yourself, which suits a model with recursive state or types that Gherkin bindings
cannot express. You write the rules in `specs/01-clamp.md` and model them in
`formal/Specs/Clamp.lean`. `bluffproof verify` checks the Lean proofs, compiles the model
into `bluffproof-oracle` and runs your usual test command with `BLUFFPROOF_ORACLE_BIN`
set. Your property test generates inputs, sends each one to the oracle as a JSON line,
asserts that your code returns the same reply and reports the output of your code for
`verify` to check itself. The example below specifies
`clamp(value, low, high)`.

From the directory that holds your `package.json`, `pyproject.toml` or `Cargo.toml`:

```bash
bluffproof init --name 01-clamp --lang ts   # or --lang python, or --lang rust
bluffproof toolchain --local                # Lean from formal/lean-toolchain, into .elan/
bluffproof verify --proof-only              # check the Lean side alone
```

`init` never overwrites a file. It creates the spec document, the Lean project, a starter
test for the language you picked and, unless you pass `--no-agents`, the agent files:

```text
specs/01-clamp.md               rules and wire contract, for people to review
formal/Specs/Clamp.lean         the model, its examples and theorems
formal/Specs/ClampCheck.lean    one #print axioms line per theorem
formal/Main.lean                reads JSON lines and routes "01-clamp" to Clamp.evalWireJson
formal/lakefile.toml            plus lean-toolchain, Specs.lean and Specs/OracleWire.lean
tests/01_clamp.oracle.test.ts   with --lang ts
tests/test_01_clamp_oracle.py   with --lang python
tests/01_clamp_oracle.rs        with --lang rust
AGENTS.md, CLAUDE.md, GEMINI.md plus .claude/, .codex/ and .agents/, unless --no-agents
```

The starter model is an identity function, so the first `--proof-only` run passes. Turn
it into a clamp in `formal/Specs/Clamp.lean`: add `low` and `high` to `SpecInput`, and
replace `evaluate`, `evalWireJson`, the `example` and the theorem. `SpecOutput` stays as
scaffolded.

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

`evalWireJson` is what the oracle runs for each `{"spec":"01-clamp","input":<SpecInput>}` line.
It rejects missing or extra keys and numbers above 2^53 - 1 before `evaluate` sees the
input. Point the last line of `formal/Specs/ClampCheck.lean` at the new theorem, so the
Axiom Audit checks it:

```lean
#print axioms Specs.Clamp.result_within_bounds
```

`bluffproof verify --proof-only` passes again with 1 theorem and 1 example. Now write the
implementation and the property test in your language.

### TypeScript

vitest runs the test and fast-check generates the inputs:

```bash
npm install -D vitest fast-check
```

The implementation, in `src/clamp.ts`:

```ts
export function clamp(value: number, low: number, high: number): number {
  return Math.min(Math.max(value, low), high);
}
```

Replace the starter `tests/01_clamp.oracle.test.ts`. Each fast-check run sends a batch of
up to 100 inputs to one oracle process through `spawnSync` and compares every reply:

```ts
import { spawnSync } from "node:child_process";
import { appendFileSync } from "node:fs";
import fc from "fast-check";
import { expect, test } from "vitest";
import { clamp } from "../src/clamp";

type ClampInput = { value: number; low: number; high: number };

const uint = fc.oneof(fc.nat(20), fc.constant(Number.MAX_SAFE_INTEGER), fc.maxSafeNat());
const clampInput = fc.record({ value: uint, low: uint, high: uint });

function askOracle(bin: string, inputs: ClampInput[]): unknown[] {
  const requests = inputs.map((input) => JSON.stringify({ spec: "01-clamp", input }) + "\n");
  const oracle = spawnSync(bin, [], {
    input: requests.join(""),
    encoding: "utf8",
    timeout: 10_000,
  });
  expect(oracle.status, oracle.error?.message ?? oracle.stderr).toBe(0);
  return oracle.stdout.trim().split("\n").map((line) => JSON.parse(line));
}

// `verify` names this file and compares every line in it with the oracle.
function record(input: ClampInput, actual: unknown): void {
  const path = process.env.BLUFFPROOF_PARITY_REPORT;
  if (path) appendFileSync(path, JSON.stringify({ spec: "01-clamp", input, actual }) + "\n");
}

test.skipIf(!process.env.BLUFFPROOF_ORACLE_BIN)("clamp matches the Lean oracle", () => {
  const bin = process.env.BLUFFPROOF_ORACLE_BIN!;
  fc.assert(
    fc.property(fc.array(clampInput, { minLength: 1, maxLength: 100 }), (inputs) => {
      const replies = askOracle(bin, inputs);
      expect(replies).toHaveLength(inputs.length);
      inputs.forEach((input, i) => {
        const actual = { result: clamp(input.value, input.low, input.high) };
        record(input, actual);
        // The trailing newline keeps vitest's "expected X to deeply equal Y" text off the input.
        expect(actual, `counterexample input: ${JSON.stringify(input)}\n`).toEqual(replies[i]);
      });
    }),
    {
      numRuns: 100,
      // fast-check's own failure summary would add its seed and shrink count to the report
      // as extra Input lines, so rethrow the shrunk case's assertion instead.
      reporter: (run) => {
        if (run.failed) throw run.errorInstance ?? new Error(fc.defaultReportMessage(run));
      },
    },
  );
}, 60_000);
```

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] TypeScript (2.1s, 566 suite-reported comparisons matched oracle): ./node_modules/.bin/vitest run
  Duration: 3.3s
```

`verify` found `package.json` at the project root and ran `./node_modules/.bin/vitest run`.
The [TypeScript guide](docs/guides/typescript.md) keeps one oracle process open for 1,000
runs, covers pnpm and tests in a `web/` folder, and shows the CI steps.

### Python

pytest runs the test and Hypothesis generates the inputs. With uv, or with pip in a
virtual environment:

```bash
uv add --dev pytest hypothesis
# or: python3 -m venv .venv && .venv/bin/pip install pytest hypothesis
```

`verify` detects the suite from `pyproject.toml` at the project root, so a pip project
needs one too. Let pytest import from `src/` by adding this to it:

```toml
[tool.pytest.ini_options]
pythonpath = ["src"]
```

The implementation, in `src/clamp.py`:

```python
def clamp(value: int, low: int, high: int) -> int:
    return min(max(value, low), high)
```

Replace the starter `tests/test_01_clamp_oracle.py`. Each Hypothesis example is a list of
up to 100 inputs, sent to one oracle process through `subprocess.run`:

```python
import json
import os
import subprocess

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from clamp import clamp

MAX_SAFE = 9_007_199_254_740_991
ORACLE_BIN = os.environ.get("BLUFFPROOF_ORACLE_BIN")

uint = st.one_of(st.integers(0, 20), st.just(MAX_SAFE), st.integers(0, MAX_SAFE))
clamp_input = st.fixed_dictionaries({"value": uint, "low": uint, "high": uint})


def ask_oracle(inputs):
    requests = "".join(json.dumps({"spec": "01-clamp", "input": item}) + "\n" for item in inputs)
    oracle = subprocess.run([ORACLE_BIN], input=requests, capture_output=True, text=True, check=True)
    return [json.loads(line) for line in oracle.stdout.splitlines()]


def record(item, actual):
    # `verify` names this file and compares every line in it with the oracle.
    path = os.environ.get("BLUFFPROOF_PARITY_REPORT")
    if path:
        row = json.dumps({"spec": "01-clamp", "input": item, "actual": actual})
        with open(path, "a", encoding="utf-8") as report:
            report.write(row + "\n")


def _mismatch(value, expected, actual):
    return f"counterexample input: {value}\nexpected: {expected}\nactual: {actual}"


@pytest.mark.skipif(not ORACLE_BIN, reason="run bluffproof verify to supply the Lean oracle")
@settings(max_examples=100, deadline=None)
@given(st.lists(clamp_input, min_size=1, max_size=100))
def test_clamp_matches_lean_oracle(inputs):
    replies = ask_oracle(inputs)
    assert len(replies) == len(inputs)
    for item, expected in zip(inputs, replies):
        actual = {"result": clamp(item["value"], item["low"], item["high"])}
        record(item, actual)
        assert expected == actual, _mismatch(item, expected, actual)
        assert type(actual["result"]) is int, _mismatch(item, expected, actual)
```

`_mismatch` formats `counterexample input:`, `expected:` and `actual:` so pytest's failure output turns into a clean report block, and `type(actual["result"]) is int` rejects `bool` and `float` values that Python's `==` would equate with integers.

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Python (2.2s, 861 suite-reported comparisons matched oracle): pytest
  Duration: 3.4s
```

`verify` puts `.venv/bin` from the project root on `PATH`, so it finds the `pytest` that
uv or pip installed there without activating anything. The
[Python guide](docs/guides/python.md) keeps one oracle process open for a whole session,
covers `uv run pytest` and a virtual environment below the root, and shows the CI steps.

### Rust

proptest generates the inputs and `serde_json` encodes the requests:

```bash
cargo add --dev proptest serde_json
```

`cargo add` writes `Cargo.lock`. A crate that has no lockfile yet needs
`cargo generate-lockfile` once, because `verify` runs `cargo test --locked --workspace`.

The implementation, in `src/lib.rs` of a crate named `app`:

```rust
pub fn clamp(value: u64, low: u64, high: u64) -> u64 {
    value.max(low).min(high)
}
```

Replace the starter `tests/01_clamp_oracle.rs`. Each proptest case sends a batch of up to
99 inputs to one oracle process:

```rust
use std::ffi::OsStr;
use std::fs::OpenOptions;
use std::io::Write;
use std::process::{Command, Stdio};

use app::clamp;
use proptest::prelude::*;
use serde_json::{Value, json};

const MAX_SAFE: u64 = 9_007_199_254_740_991;

type ClampInput = (u64, u64, u64);

fn uint() -> impl Strategy<Value = u64> {
    prop_oneof![0..=20u64, Just(MAX_SAFE), 0..=MAX_SAFE]
}

fn wire(&(value, low, high): &ClampInput) -> Value {
    json!({"value": value, "low": low, "high": high})
}

fn ask_oracle(bin: &OsStr, inputs: &[ClampInput]) -> Vec<Value> {
    let mut oracle = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start Lean oracle");
    let mut stdin = oracle.stdin.take().expect("oracle stdin");
    for input in inputs {
        let request = json!({"spec": "01-clamp", "input": wire(input)});
        writeln!(stdin, "{request}").expect("write oracle request");
    }
    drop(stdin);
    let output = oracle.wait_with_output().expect("read oracle replies");
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("UTF-8 replies");
    stdout
        .lines()
        .map(|line| serde_json::from_str(line).expect("JSON reply"))
        .collect()
}

/// `verify` names this file and compares every line in it with the oracle.
fn record(input: &Value, actual: &Value) {
    let Some(path) = std::env::var_os("BLUFFPROOF_PARITY_REPORT") else {
        return;
    };
    let row = format!("{}\n", json!({"spec": "01-clamp", "input": input, "actual": actual}));
    OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .and_then(|mut report| report.write_all(row.as_bytes()))
        .expect("write parity report");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(100))]

    #[test]
    fn clamp_matches_lean_oracle(inputs in prop::collection::vec((uint(), uint(), uint()), 1..100)) {
        let Some(bin) = std::env::var_os("BLUFFPROOF_ORACLE_BIN") else {
            return Ok(());
        };
        let replies = ask_oracle(&bin, &inputs);
        prop_assert_eq!(replies.len(), inputs.len());
        for (input, expected) in inputs.iter().zip(&replies) {
            let (value, low, high) = *input;
            let actual = json!({"result": clamp(value, low, high)});
            record(&wire(input), &actual);
            // The trailing newline keeps proptest's " at file:line" suffix off the actual value.
            prop_assert!(
                expected == &actual,
                "counterexample input: {}\nexpected: {expected}\nactual: {actual}\n",
                wire(input)
            );
        }
    }
}
```

```bash
bluffproof verify --require-suites
```

```text
bluffproof verify PASSED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Rust (2.4s, 4939 suite-reported comparisons matched oracle): cargo test --locked --workspace
  Duration: 3.7s
```

The [Rust guide](docs/guides/rust.md) keeps one oracle process open across 1,000 cases and
covers workspaces.

### When the implementation is wrong

`max(min(value, high), low)` reads like a clamp and agrees with the model whenever
`low <= high`. With that line in `src/clamp.py`, the Python suite fails on a case where
`low` is above `high`:

```text
bluffproof verify FAILED: 1/1 specs, 1 theorems, 1 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] Python (1.3s): pytest
  Duration: 2.5s

Counterexample (Python suite)
  Input: {'value': 9007199254740991, 'low': 9007199254740991, 'high': 0}
  Expected: {'result': 0}
  Actual: {'result': 9007199254740991}
```

The report takes `Input` from the `counterexample input:` line of the failure message.
`Expected` and `Actual` come from the `expected:` and `actual:` lines in the Python and
Rust tests, and from vitest's own diff in the TypeScript one. `verify` also asks the oracle
for every input in `BLUFFPROOF_PARITY_REPORT` itself. A suite that exits 0 fails when one
reported output differs, or when it reports fewer than 100 distinct inputs for a spec. That
catches ordinary unit tests, smoke tests, tests that skipped themselves and tests that
swallow a mismatch.

Without a config file, `verify` runs one suite for each manifest at the project root:
`./node_modules/.bin/vitest run`, `pytest` and `cargo test --locked --workspace`. Tests in
subfolders, or another command, need a `.bluffproof.toml`:

```toml
require_suites = true

[suites.web]
command = ["pnpm", "exec", "vitest", "run"]
cwd = "web"

[suites.api]
command = ["uv", "run", "pytest"]
cwd = "api"
```

[Hand-written Lean modules](docs/guides/writing-a-spec.md#hand-written-lean-modules)
covers these Lean files in depth, and [Configuration file](docs/reference/config.md) lists
every field.

## Reading the report

The first line counts spec modules, public theorems and `example` declarations, and names
the toolchain. The `Proofs | Corpus | Parity` line groups the five stages.

| Field | Stages |
|---|---|
| `Proofs` | Forbidden Scan, Lake Build, Kernel Check, Axiom Audit |
| `Corpus` | Lake Build, where every `example` is checked, and for Gherkin features the replay of every scenario through the built oracle |
| `Parity` | Oracle Parity, with each suite on its own `[ok]` or `[FAIL]` line. A passing line counts the reported comparisons that matched the oracle. |

`verify` stops at the first stage that fails and names it on a `Failed stage:` line. A
failing suite adds a `Counterexample` section with the input, the oracle's value as
`Expected` and your implementation's as `Actual`.

A suite must report at least 100 distinct inputs for each hand-written spec it covers. For a
compiled feature the bar is one non-error reply and one matching comparison for every scenario row, guided input and generated input. A
boolean and enum domain of at most 1,000 combinations generates every combination; every
other domain generates 1,000 inputs, plus inputs around the constants of the model.
[Some mistakes can still pass](docs/explanation/how-it-works.md#mistakes-parity-can-miss). `verify` points the oracle variable at a shim
that records calls and replies, so ordinary unit tests or error-only runs that exit 0 fail
Oracle Parity.
`--require-suites` covers two other cases. It fails a run in which no suite is selected, which
otherwise passes on the Lean stages alone. It also fails a run whose `BLUFFPROOF_ORACLE_BIN`
override is not the oracle that run built.

| Exit code | Meaning |
|---|---|
| `0` | Success |
| `1` | A stage or suite failed, `--require-suites` found no suite, or a report file could not be written |
| `2` | Invalid arguments, an invalid or unreadable config file, a report path that is a verification input, or `lake` not found |

`--format` renders the report as `human`, `json`, `markdown` or `pr-comment`. `--output`
and `--json-output` also write it to files, and `--github-output "$GITHUB_OUTPUT"` appends
`status`, `failed-stage`, `specs`, `theorems` and the other step outputs.
[Command line](docs/reference/cli.md) documents every flag and the JSON fields.

## GitHub Action

Two steps run verification on every push and pull request:

```yaml
      - uses: actions/checkout@v4
      - uses: minikin/bluffproof@v1
```

`@v1` follows compatible releases. `@v0.1.0` or a release commit SHA stays on one build.

The Action installs the CLI and the Lean toolchain pinned in `formal/lean-toolchain`,
caches `~/.elan` and `formal/.lake`, and runs `bluffproof verify`. Every verification run
writes its report to the job summary. On pull requests, `comment` defaults to `on-failure`:
clean passes stay quiet, failures post a sticky comment (including setup failures before
`verify` produces a report), and a later passing push updates that existing comment to
passed. Grant `pull-requests: write` on pull request jobs so failure comments can be
posted.

`require-suites` defaults to `"true"` on `@v1`, so a workflow whose suites are missing or
misdetected fails without any `with:` block. The Action does not install your test runner.
`ubuntu-latest` ships `cargo`, so a Rust project needs only these two steps, and a
TypeScript or Python project adds its setup steps before the Bluffproof one.
[GitHub Action](docs/guides/github-action.md) has the whole workflow file, the inputs, the
outputs and recipes.

## What is proven, and what is tested

<p align="center"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/architecture-dark.webp"><img src="docs/assets/architecture-light.webp" alt="Architecture of Bluffproof: human-reviewed Markdown specs and Lean 4 models pass four kernel-checked proof gates to compile bluffproof-oracle, which communicates via newline-delimited JSON and the BLUFFPROOF_ORACLE_BIN shim with differential property tests in Rust, TypeScript and Python, leaving the trust boundary explicit."></picture></p>

The Lean stages establish that each model's theorems hold under Lean's kernel and the
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`,
`axiom`, `opaque`, `unsafe`, `@[implemented_by]` or `@[extern]` in the path. The paired
`formal/Specs/<Name>Check.lean` lists every public theorem for the Axiom Audit, which also
checks the private ones.

Your implementation is tested, not proven: Oracle Parity covers the inputs your generators
produce, compared with the outputs that your test reports. `formal/Main.lean` and
`formal/Specs/OracleWire.lean` carry no theorems, so the JSON decoding in them is trusted,
along with Lean's compiler and runtime and the `leanchecker` binary. So is the spec: a
theorem proves what it states, and a person has to read the statement to know it states
the right thing.
[How it works](docs/explanation/how-it-works.md) describes each stage and what it rejects.

## Examples and the reference corpus

Each example is a standalone project that checks a published open-source package against
its own spec. Start a real spec from the one in your language. Each keeps one oracle
process open, shapes its generators around the spec's edge cases, and checks that the
oracle and the implementation both reject invalid input.

| Example | Package under test | Spec | Harness |
|---|---|---|---|
| [examples/typescript-lru-cache](examples/typescript-lru-cache) | npm `lru-cache` (`LRUCache`) | Bounded LRU eviction over `set`, `get`, `peek` and `delete` | `fast-check` and vitest, 1,000 cases |
| [examples/python-cidr-acl](examples/python-cidr-acl) | Python `netaddr` (`IPNetwork`) | IPv4 CIDR allow and deny rules | `hypothesis` and pytest, 1,000 cases |
| [examples/rust-semver](examples/rust-semver) | Rust `semver` (`VersionReq`) | Cargo caret matching, `^M.m.p` | `proptest`, 1,000 cases |

[examples/bdd-rate-limit](examples/bdd-rate-limit) starts from the Gherkin feature in the
Quick start and checks the fixed-window limiter in its `src/lib.rs`. It commits the
compiled Lean module, the generated Rust parity test and the agent files that `compile`
installs.

[examples/openspec-shipping](examples/openspec-shipping) does the same from an OpenSpec
capability, with no `specs/` directory.

The repository root is Bluffproof's own test corpus and a library of specs to copy. It
holds **36 specs, 316 theorems and 139 examples** (`example` declarations) for rate
limiters, encoders, clocks, consensus steps, CRDTs, caches and schedulers, and every spec
has Rust, TypeScript and Python implementations fuzzed against its compiled model. CI runs
all of it on every change. None of these specs ship inside the `bluffproof` binary:
`verify` checks only the specs under your project's own `formal/`.
[specs/README.md](specs/README.md) indexes them.

## Documentation

- [Install](docs/install.md), [getting started](docs/getting-started.md) and
  [troubleshooting](docs/troubleshooting.md).
- Language guides: [TypeScript](docs/guides/typescript.md),
  [Python](docs/guides/python.md) and [Rust](docs/guides/rust.md).
- Guides: [writing a spec](docs/guides/writing-a-spec.md),
  [OpenSpec projects](docs/guides/openspec.md),
  [coding agents](docs/guides/agents.md), [the GitHub Action](docs/guides/github-action.md).
- Reference: [command line](docs/reference/cli.md),
  [configuration file](docs/reference/config.md),
  [wire protocol](docs/reference/wire-protocol.md), [spec corpus](specs/README.md).
- [How it works](docs/explanation/how-it-works.md): the stages and the trusted base.
- [Contributing](CONTRIBUTING.md), and the table of contents in
  [docs/SUMMARY.md](docs/SUMMARY.md).

## License

MIT. See the [LICENSE](LICENSE) file.
