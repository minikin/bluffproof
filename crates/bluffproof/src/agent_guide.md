# Bluffproof: guide for coding agents

Read this before running anything.
`bluffproof guide` prints the version that fits the installed binary.

## What it does

You write the rules of one function in plain language, and a small second implementation of them
in Lean 4, the **model**. Lean proves that the model follows every rule for every input.
`bluffproof verify` then runs the real code and the model on 1,000 or more inputs, including the
values around each limit, and reports the smallest input on which they differ.

It finds disagreements. It does not prove the real code correct.

## When not to use it

Say so and stop when:

- the result depends on time, network, files or randomness that you cannot pass in as a value. For
  state that changes between calls, use
  [`@stateful`](https://raw.githubusercontent.com/minikin/bluffproof/main/docs/guides/stateful.md)
- the inputs or outputs are decimals. Money in cents and percentages as whole numbers are fine
- the rules cannot be stated more simply than the code, or nobody can approve them
- the code is not Rust, TypeScript, JavaScript, Python or Go, or runs on Windows without WSL2

Often a pure core can be split out: keep the clock outside and pass the value in.

## Two promises you keep

1. **The human owns the rules.** You draft them and show them in plain language, with the
   questions you cannot answer. Wait for a yes before editing, and before any later change.
   If nobody can answer, leave the draft, say it is not approved, and stop.
2. **You never weaken anything to get a pass.** When code and rules disagree, do not touch the
   rule, the scenarios, the theorem statements or the adapter to hide it. Report it.

## Where to start

| You find | Do |
|---|---|
| No `formal/` directory | Steps 1 to 8, in the directory that holds the code's `Cargo.toml`, `package.json`, `pyproject.toml` or `go.mod` |
| `formal/` and `specs/*.feature.md` | The project uses Bluffproof. Run `bluffproof doctor` and `bluffproof compile --check`. For a new function, start at step 2 with a new slug. For a changed rule, get approval, edit the feature, run `bluffproof compile`, and go on at step 4. To rename a feature, keep `@slug(<old-slug>)` and never delete or move generated files |
| A Gherkin feature elsewhere | `bluffproof init --from <file>`, after the human agrees it is current. Values must have the form that step 2 shows |
| An `openspec/` directory | [Compile its requirements in place](https://raw.githubusercontent.com/minikin/bluffproof/main/docs/guides/openspec.md). Steps 4 to 8 stay the same |

## Step 1: install

Check `bluffproof --version` first. If missing, run the first matching command:

```bash
cargo binstall bluffproof            # Rust with cargo-binstall
cargo install --locked bluffproof    # Rust 1.88 or later
```

Without Rust, download `bluffproof-<tag>-<target>.tar.gz` and `SHA256SUMS`
from <https://github.com/minikin/bluffproof/releases>, check the SHA-256, and put the binary on
`PATH`. If `bluffproof guide` is unknown, the release is older than this text: install with
`cargo install --locked --git https://github.com/minikin/bluffproof bluffproof`.

Lean comes in step 3, from a download of about 3 GB on disk. Without network, the human must
provide the binary and an elan directory with Lean, named in `BLUFFPROOF_ELAN_HOME`.
Never replace a missing tool with a claim that it passed.

## Step 2: draft the rules and get a yes

Read the code, its callers, tests and documentation. Write the rules from what the function is
**meant** to do. Where the code does something else, or something is unclear, ask. Rules copied
from the code would copy its mistakes, and nothing would find them.

Write `specs/01-withdrawal.feature.md`. This example runs through all steps:

```markdown
`@slug(01-withdrawal)`
# Feature: Withdrawal

## Rule: A frozen account pays nothing and keeps its balance

### Scenario: Frozen

- Given balance is 50, amount is 20 and frozen is true
- When the withdrawal is requested
- Then paid is false and left is 50

## Rule: An open account pays any amount up to its whole balance

### Scenario: Part of the balance

- Given balance is 50, amount is 20 and frozen is false
- When the withdrawal is requested
- Then paid is true and left is 30

## Rule: An open account refuses more than its balance

### Scenario: Too much

- Given balance is 50, amount is 80 and frozen is false
- When the withdrawal is requested
- Then paid is false and left is 50
```

- `Given` holds the inputs, `Then` the outputs, `When` is only text. Every scenario has the same
  inputs and the same outputs. Names are `camelCase`.
- Rules cover every input between them, and say which one wins where two apply.
- Say "at least", "more than" or "up to and including", never just "over" or "between".
- Work out every `Then` by hand from the rules. Add a scenario at each limit.
- Values are `true`, `false`, whole numbers from 0, one plain word, or text in double quotes, as in
  `reason is "over the limit"`. A table under a step starts with `| field | value |`. Start no
  description line with `Given`, `When` or `Then`. Tags add more, each on its own line
  above `# Feature:`: `` `@enum(outcome: paid, refused)` `` for `outcome is paid`,
  `` `@int(delta)` `` for `delta is -5`, `` `@optional(reason)` `` for `reason is null`.
  [Full syntax](https://raw.githubusercontent.com/minikin/bluffproof/main/docs/reference/gherkin.md)
- Lists and objects go in a JSON block under a step with some text. Its keys are the input names:

  ````markdown
  - Given the cart
    ```json
    {"items": [{"price": 1250, "quantity": 2}], "coupon": 300}
    ```
  ````
- **Every number is tried up to 9007199254740991.** Propose a rule for each sized parameter, `u8`
  as much as `i32`, such as "A balance above 4294967295 is out of range" with an
  `outcome is outOfRange`. Limit inputs that are multiplied or added up, so that results stay
  below 9007199254740991. If no caller can pass more, ask the human for
  `` `@range(balance, 0..4294967295)` `` instead. Nothing outside is compared, so never add one
  to get a pass.

Now show the human the rules, not the file, each with an example at its limit:

> 1. A frozen account pays nothing and keeps its balance. *Balance 50, asks 20: 50 left.*
> 2. An open account pays any amount up to and including its balance. *Balance 50, asks 50: 0 left.*
> 3. An open account refuses more than its balance. *Balance 50, asks 51: refused, 50 left.*
>
> Question: is a withdrawal of 0 allowed? By rule 2 it is.
>
> Are these the rules you want? I prove and test exactly these.

**End your turn here.** After the yes, check the file against the approved rules once more: from
step 3 on, a hook asks the human about every change to it.

## Step 3: generate the project

```bash
bluffproof init 01-withdrawal --bdd --lang python   # or ts, rust, or go
bluffproof toolchain --local                        # slow the first time: allow 15 minutes
bluffproof doctor
printf '.elan/\nformal/.lake/\n' >> .gitignore
```

`init` keeps your feature and lists the files it created and the type of every field. A number shown
as `String` is a mistake in the feature. `doctor` must end with `Ready.` From here
on, change generated files with your file editing tool. The hooks refuse shell scripts that write
them, because they cannot see what a script changes.

## Step 4: write the model

In `formal/Specs/Withdrawal.lean`, replace only the placeholder `def evaluate`. Never edit between
`-- BEGIN GENERATED` and `-- END GENERATED`. Write it from the approved rules, not from the code:

```lean
def evaluate (input : SpecInput) : SpecOutput :=
  if input.frozen then { left := input.balance, paid := false }
  else if input.amount ≤ input.balance then
    { left := input.balance - input.amount, paid := true }
  else { left := input.balance, paid := false }
```

You may add helper `def`s above it. Whole numbers are `Nat`: `3 - 5` is `0`, `7 / 2` is `3` and
`7 / 0` is `0`. An enum value is `.gold`, an optional one is `none` or `some 5`.

## Step 5: state and prove each rule

Replace each generated stub, keeping its name and the `-- Rule` comment above it:

```lean
-- Rule 1: A frozen account pays nothing and keeps its balance
theorem rule_1_a_frozen_account_pays_nothing_and_keeps_its_balance (input : SpecInput)
    (h : input.frozen = true) :
    (evaluate input).paid = false ∧ (evaluate input).left = input.balance := by
  simp [evaluate, h]

-- Rule 2: An open account pays any amount up to its whole balance
theorem rule_2_an_open_account_pays_any_amount_up_to_its_whole_balance (input : SpecInput)
    (h : input.frozen = false) (hle : input.amount ≤ input.balance) :
    (evaluate input).paid = true ∧
      (evaluate input).left + input.amount = input.balance := by
  simp [evaluate, h, hle]

-- Rule 3: An open account refuses more than its balance
theorem rule_3_an_open_account_refuses_more_than_its_balance (input : SpecInput)
    (h : input.frozen = false) (hgt : input.amount > input.balance) :
    (evaluate input).paid = false ∧ (evaluate input).left = input.balance := by
  grind [evaluate]
```

The conditions of the rule become hypotheses, and its promise becomes the conclusion. State the
whole promise, for every output it names. Ask: could a wrong model still satisfy this?

Leave each proof as `sorry` and run `bluffproof prove --spec Withdrawal` first. It writes the
proofs it finds, or shows an input when a rule is false. Then fix the model or ask the human about
the rule. Never change the theorem to fit. Finding none is no evidence. `prove` verifies nothing.

For the rest, try these, with your helpers next to `evaluate`:

| Try | For |
|---|---|
| `simp [evaluate, h]` | A hypothesis `h` that decides the branch. Leave out unused names: warnings fail the build |
| `cases h : input.tier <;> simp [evaluate, h]` | One case per enum value |
| `induction` on a list, in a `private theorem` | Recursive helpers |

`sorry`, `axiom`, `admit`, `partial`, `unsafe`, `native_decide`, `set_option`, macros, `#eval` and
Mathlib are rejected. So is almost every command but plain `def`, `theorem`, `structure` and
`inductive`: no `notation`, `variable` or `local`. Do not reuse a Lean name such as `min` or `max`,
and keep the type `SpecInput → SpecOutput` of `evaluate`.

```bash
bluffproof verify --proof-only --spec Withdrawal
```

It worked when it prints `PASSED`. Never check with `lake`.

## Step 6: connect the real code

The generated test has an `evaluate` function between its two generated blocks, the **adapter**.
Replace it with a call to the production function, and put the import right above it, not at the top
of the file. Convert the values, call, convert back, and nothing more. No rule, default or `try`
belongs here: nothing checks it. Tell the human what else you added.

Python, in `tests/test_01_withdrawal_oracle.py`. The project root and `src/` are importable:

```python
from withdrawal import withdraw


def evaluate(value):
    paid, left = withdraw(value["balance"], value["amount"], value["frozen"])
    return {"paid": paid, "left": left}
```

TypeScript, in `tests/01_withdrawal.oracle.test.ts`, with the file extension in the import:

```ts
import { withdraw } from '../src/withdrawal.ts';

function evaluate(input: Json): Json {
  const { balance, amount, frozen } = input as { balance: number; amount: number; frozen: boolean };
  const { paid, left } = withdraw(balance, amount, frozen);
  return { paid, left };
}
```

Rust, in `tests/01_withdrawal_oracle.rs`. The function must be public:

```rust
fn evaluate(input: &Json) -> Json {
    let Json::Object(fields) = input else { panic!("an object") };
    let nat = |name: &str| match &fields[name] {
        Json::Nat(value) => *value,
        other => panic!("{name}: {other:?}"),
    };
    let frozen = fields["frozen"] == Json::Bool(true);
    let (paid, left) = my_crate::withdraw(nat("balance"), nat("amount"), frozen);
    Json::Object(BTreeMap::from([
        ("paid".into(), Json::Bool(paid)),
        ("left".into(), Json::Nat(left)),
    ]))
}
```

Go, in `tests/01_withdrawal_oracle/adapter_test.go`: return `Output{Paid: paid, Left: left}`.

## Step 7: compare

```bash
bluffproof verify --require-suites
```

`PASSED` with an `[ok]` line that counts the comparisons means done. Local runs reuse unchanged passing
suites. Pass `--fresh` for fresh sampling. In a script, add `--format json`
and accept only `"decision": "passed"`. Exit code 0 can also mean `not_checked`: no code was
compared. If the code refuses to pay
the whole balance (`<` where rule 2 needs `<=`), it prints this:

```text
Counterexample (Python suite)
  Input: {"amount":50,"balance":50,"frozen":false}
  Expected: {"left":0,"paid":true}
  Actual: {"left":50,"paid":false}
```

`Expected` is the model, `Actual` is the code. Check the input against the approved rules by hand:

- The code breaks a rule: a real bug. Show the input to the human and fix the code, unless
  they asked you not to change it.
- The model breaks a rule: fix the model. Strengthen the theorem that was too weak.
- The rules do not settle it: ask the human.

Then run the command again. Keep the inputs it saved in `specs/corpus/`.

`No rule or scenario excludes these faults` shows two answers. Decide the same way. Do not change the
feature.

## Step 8: check yourself and report

Break the production code, see `verify` fail, and undo it. After your last edit, run
`bluffproof verify --require-suites` again, then write your report. If the
human wants a commit, include `specs/`, `formal/`, `tests/` and the agent files. [CI setup](https://raw.githubusercontent.com/minikin/bluffproof/main/docs/guides/github-action.md)

Tell the human, in plain words and without Lean:

- **Found:** each input on which the code was wrong, and what you changed.
- **Proved:** the model follows the rules they approved, for every input.
- **Tested:** the code agreed with the model on the number of inputs in the `[ok]` line. This is
  strong evidence, not a proof.
- **Trusted:** the rules are what they want, and the adapter calls the real code. Name both files,
  so they can look. Name everything you left out or assumed.

## When something fails

| Message | Fix |
|---|---|
| `is out of sync` | Run `bluffproof compile` |
| `If you mean that exact text, quote it` | Write one exact value, or put text in double quotes |
| `NAME:`, `INSTANCE:` or `is not allowed in a project's Lean file` | Do what the message says |
| ``missing `#print axioms`` | Run `bluffproof compile`, or mark a helper `private` |
| `missing a distinct public theorem for Rule` | Restore the theorem's name or the `-- Rule <n>: <title>` comment above it |
| `has a tautological conclusion`, `VACUOUS_THM` | Restate the empty part that the message names |
| `unused variable` or another Lean warning | Remove what it names |
| `omega could not prove the goal` | Split the `if` first, or the statement is false. It does not multiply two variables |
| `Lean cannot compute scenario` | Put `attribute [simp] f` above the examples for recursive `f` |
| A failing `example` | The model gets that scenario wrong. If the scenario contradicts an approved rule, show the human the corrected one and ask |
| `uses the scaffolded SCENARIOS lookup` | Step 6 is missing |
| `Expected` shows an `error` | The model's result is above 9007199254740991 or outside its `@range`. Agree on a rule that limits the inputs |
| `no differential test suites were selected` | Run in the directory with the manifest and `tests/`. `bluffproof doctor` lists the suites |
| `The process ended with signal: 9` | Run one `verify` at a time |
| `cannot create the lock file` (Cargo) | Run `cargo generate-lockfile`. The Rust suite uses `--locked` |
| A hook asks or refuses | It protects the rules and generated files. Do what its message says, not a workaround. If a feature edit is refused although the human agreed, ask them to make that edit |

[More messages](https://raw.githubusercontent.com/minikin/bluffproof/main/docs/troubleshooting.md).
If you are stuck, say what failed and stop. A clear failure is useful to the human.
