# Parity evidence

A test suite that exits 0 proves little by itself: it may have skipped the parity test, or
never started the oracle. So `verify` counts what each suite did and fails a suite that did not
show enough. This page has the exact rules. The [glossary](glossary.md) explains the terms.

## How the evidence is collected

`verify` runs each suite with `BLUFFPROOF_ORACLE_BIN` pointing at a small shell shim in a
temporary directory. The shim runs the real oracle and records every request and reply. It
exits as the oracle exits, so a suite sees a crash as a crash.

The test also appends one JSON line per comparison to the file that `BLUFFPROOF_PARITY_REPORT`
names. The generated tests and the starter tests from `init` do this already:

```json
{"spec":"01-clamp","harness":"rust","input":{"high":10,"low":2,"value":15},"actual":{"result":10}}
```

A Go test, and any other test that speaks the [adapter protocol](adapter-protocol.md), needs neither
the shim nor this file. [Adapters](#adapters) says what `verify` does for them.

`actual` is what your `evaluate` adapter returned. `harness` is `rust`, `typescript` or
`python`, and only the generated tests set it.

A generated test also writes a line before its first comparison and one as its last step, with
the number of comparisons and the value of `BLUFFPROOF_PARITY_RUN`, which is new for each suite in
each run. A test that started and did not finish fails its suite with `did not finish, although the
suite exited 0`. Code under test that calls `exit(0)` partway therefore cannot pass, and the message
names the input it stopped at.

`verify` does not rely on the assertions in the test, its exit status or the shim's records. After
the suite ends, it starts the oracle it built, without the shim, and asks for every distinct input
that the suite reported. Then:

- A line whose `actual` differs from the answer fails the suite as a counterexample, even when the
  test exited 0. Integers are compared digit by digit, so a value that lost precision in a 64-bit
  float does not pass.
- A recorded reply that differs from the answer fails, and so does an oracle that changed while the
  suites ran.
- For a Gherkin feature or an OpenSpec capability, each line must also match a non-error reply that
  the shim recorded for the same spec and input, and each reply counts once. A line without one
  fails with `BLUFFPROOF_PARITY_REPORT has no matching oracle reply`.

For an input that your code rejects, a hand-written test reports `"actual":{"error":"<message>"}`. It
agrees when the oracle rejects the input too. The messages are not compared, and the line does not
count toward the minimum. A request that is not valid JSON cannot be reported, so assert that
rejection in the test only.

`verify` can check that the reported value matches the oracle. It cannot check that the value
came from your production code: a test that reports the oracle's own reply as `actual` passes, and
so does code under test that asks the oracle and writes the report itself, because it runs in the
same process as the test. The adapter is trusted, so read it in review.

### Adapters

`verify` sends the inputs to an [adapter](adapter-protocol.md) itself and compares each output as it
arrives. So the counts below hold by construction, and what is left to check is that the outputs
come from the test:

- The adapter must answer every input, one at a time. Each case has a number that cannot be guessed,
  so an answer sent early, late or twice fails.
- Only one connection can answer for a spec, and it must send the hash of the fields that the feature
  has now.
- The adapter never sees the expected output, also not in the message about a failure.
- The suite fails when anything in it asks the oracle about a spec that an adapter answers for.
- The adapter must repeat a token that `verify` gives only to the running suite.
- A spec with a generated Go test, for which no adapter connects, fails the suite. So does a suite that
  exits with an error after a good session, and a process that keeps the connection open after the
  suite has ended.

`verify` cannot see which test is behind a connection. An adapter names its language and its spec
itself, so another test that the suite's command starts can answer in place of the generated one.
Read the [command](config.md) in review as well.

A session that agrees on every input is recorded with the `comparisonMode` `runner`. As with every other
test, code that is written to deceive can start the built oracle under its own path and copy
the answers. Read the adapter in review.

## What a suite must show

Every suite must exit 0, and start the oracle through the shim or connect an adapter. The minimum
depends on the spec.

### Gherkin features and OpenSpec capabilities

For each feature that the suite covers:

| Inputs of the feature | Required comparisons | Which inputs |
|---|---|---|
| Only booleans, enums and objects of those, with at most 1,000 combinations | One per combination, plus one per scenario row | Every combination and every scenario row. A repeated input cannot stand in for a missing one. |
| Anything else | 1,000 generated, plus one per scenario row, saved failing input and [guided input](#which-inputs-are-compared) | Every scenario row, every saved failing input, every guided input, and at least 200 distinct inputs |

- A `@stateful` feature needs the second row, with whole sequences as inputs. The sequences must also
  hold every command, every pair of commands one after the other for up to 16 commands, and at least
  100 of them must have 10 commands or more. Only an adapter can compare them, so report lines of
  the suite do not count.
- Each kind counts on its own, so many guided inputs do not make up for generated ones that are
  missing.
- There must be as many non-error oracle replies to requests that name the full slug, such as
  `01-clamp`. Replies on the short name `clamp` can back a comparison but do not count here.
- A feature with fewer than 400 possible inputs needs half of them as distinct inputs, or all
  of them when there are 64 or fewer.
- A suite with a `spec` key covers that feature only. Without `--suite`, the suites together
  must cover every selected feature. Under `--spec`, a `--suite` run must still cover the
  selected features.
- Every generated parity test needs a suite that runs it. A `[suites]` table that names only a
  Python suite fails while `tests/01_clamp_oracle.rs` exists. Add a suite for it, or delete the
  test if the project has no implementation in that language. `--suite` skips this check.
- Cargo does not run a test file that `autotests = false` turns off, or whose name a `[[test]]` entry
  gives to another file. `verify` fails when `Cargo.toml` does that to a generated parity test. The
  report lines of a suite do not show which file wrote them. In a project that others can change,
  compare the test and build configuration with [`check-approved`](cli.md#check-approved) first.
- The adapter must call your code. While code outside the two generated blocks still names
  `SCENARIOS`, the placeholder lookup, `verify` stops before any suite runs. It also stops when that
  code uses `Oracle` or `ORACLE_BIN`, because the adapter could then return the model's own answer.
  Keep other tests that ask the oracle in a file of their own.

### Hand-written specs

For each hand-written spec that it covers, the suite needs at least 100 non-error oracle replies and
at least 100 distinct reported inputs that the oracle accepts and answers with the same output. A test
that stops early, or sends one input 100 times, does not reach it. A helper module that another spec
imports and that has no `evalWireJson` needs no comparisons.

There is no lower minimum for a spec with few possible inputs, because `verify` cannot tell from a
Lean model how many there are. Write such a spec as a [feature](../guides/writing-a-spec.md).

Replies count only on routes that
[lead to the `evalWireJson` of a spec](stages.md#oracle-routes). A suite without a `spec` key must reach the
minimum for every selected hand-written spec, and every selected spec needs a suite.

### No suite at all

Without `--require-suites`, a run that finds no suite passes on the Lean stages alone and leaves
your code unchecked. With the flag, or `require_suites = true` in
[`.bluffproof.toml`](config.md), it fails. The flag also fails a run whose `BLUFFPROOF_ORACLE_BIN`
names another program than the oracle that the run built.

## Which inputs are compared

A random sample rarely lands on the one value where `>` and `≥` differ. For each feature that is
sampled, `verify` therefore reads constants from five places:

- the compiled model: `evaluate` and every definition of the project that it uses, in any
  module. A closed sum or product such as `10 * 60` counts as 600, and as 10 and 60.
- the statements of the theorems in the module and in the project modules it imports. Proofs
  do not count.
- the numbers and strings in the scenario rows
- the numbers in the rule titles
- the production code that the parity adapter reaches. See
  [Constants from the code](#constants-from-the-code).

Constants in Lean itself do not count.

From these constants and the scenario rows `verify` builds the **guided inputs**. They are the
same in every run, and a suite fails if it leaves one out:

- Each number with a [`@range`](gherkin.md#number-ranges) is at both ends of it, and next to them on
  the inside. No input has a number outside its range.
- Each number `c` gives `c - 1`, `c` and `c + 1` in each number field, and so does `c / v`
  for every other constant `v`, so `input.minutes * 60 ≥ 3600` is compared at 59, 60 and 61
  minutes. When 100 is a constant, every whole number up to 100 is tried as well.
- A number field is set equal to another field, to the sum and the difference of two others,
  to the sum of all others, and to the values next to those.
- Pairs of number fields are set so that their product, their sum or their difference is a
  constant, or so that one is a percentage of the other, also with the largest numbers JSON
  carries exactly, where floating-point code rounds the wrong way.
- Strings are the constants, also in the other case, with a space or a letter added at
  either end and without their first or last character; and text that programs often change:
  surrounding white space, CRLF, NUL, a byte order mark, and letters that Unicode
  normalization replaces.
- Each number up to 10,000 gives strings of `c - 1`, `c` and `c + 1` characters, made of `a`,
  of `é`, of an emoji and of `e` with a combining accent, so that code counting bytes or
  UTF-16 units differs. Each number up to 5,000 gives arrays of those lengths.
- In arrays, one element is changed so that the sum of a field lands on each constant and next
  to it, or so that it equals its neighbour or is one off. The order is reversed and an
  element repeated.
- Each value of an enum, a boolean or a null is combined with the values above in every other
  field, and so are two number or string fields at a time.

Every kind has its own limit. A feature with a few fields gets between a hundred and 6,000
guided inputs, and none gets more than 23,000. When a kind has more, the first scenario row and the simplest changes come first,
and pairs of fields are spread evenly over all of them. Inputs above 1,000 bytes stop at 8 MB
per feature. With more than 16 constants, combinations use those of the model and the rules.
Sums, products and other relations between fields use the first eight number fields by name.

### Constants from the code

A branch such as `if minutes == 777` on a number that no rule names is found when 777 is an input.
So `verify` reads the whole numbers and the short strings in the code behind each adapter, and puts
each of them, and the numbers next to it, into every field of the right type, one field at a time:

- It starts at the parity test, without the generated blocks, and follows the imports that lead to
  files of the project: relative ones in TypeScript and JavaScript; modules in the project, in
  `src/` or next to the file in Python; and in Rust the modules of the project's own library, of its
  `path` dependencies and of theirs, also those declared with `workspace = true`. Rust modules that
  no path names, such as one with only an `impl`, are read last.
- It reads at most 64 files and 2 MB for each language of a feature and 64 MB in a run, none above
  512 KB, and at most 64 manifests. It looks for at most 5,000 file names, and uses the first 32
  names of a longer path. It never follows a link or leaves the project. It does not follow
  `#[path]` or `include!`. The report counts all of these as files left out.
- It does not see path aliases of `tsconfig.json` or an import whose path is computed, and cannot
  count them.
- The first 100 numbers and 50 strings count, those closest to the adapter first. A product such as
  `24 * 60` counts too, and so do the numbers in `f"{...}"` and `` `${...}` ``. Strings have at most
  64 characters, and one with an inserted expression does not count.
- They give at most 3,000 inputs. Each constant gets a turn before one is tried in a second field,
  and the exact constants come before the numbers next to them.
- These inputs come on top of the others and replace none of them.

Go code and code behind another [adapter](adapter-protocol.md) is not read. Name such a number in a
scenario or a rule, or save an input with it.

The code is read in each run, so a changed constant needs no `compile`. A file that cannot be read
is skipped and never fails a run. The report says how many constants and inputs there were, and
what a limit left out: files, constants that are in no input, and constants that were not tried in
every field, or without the numbers next to them. `codeConstants` in the JSON report has the numbers
for each spec, and also counts the constants that no field can hold and the longer strings.
**Combinations are not tried:** a
branch on two constants of the code at once, such as `minutes == 777 && unit == "x"`, is found only
by chance.

`verify` writes the guided inputs to a JSON file that `BLUFFPROOF_PARITY_INPUTS` names for the suite:

```json
{"01-clamp":{"inputs":[{"high":10,"low":0,"value":9}],"nats":[9,10,11],"strings":[]}}
```

`inputs` are the inputs to compare first, and `nats` and `strings` are values for the test's
own generator to favour. The file has one line per feature. If the constants cannot be read,
Oracle Parity fails. A generated test that runs outside `verify`, or whose feature `--spec`
left out, uses the constants of the feature file instead.

After the guided inputs, the generated test draws 1,000 more, with proptest, fast-check or
Hypothesis when the project depends on it. Numbers are drawn by size first, so small,
medium and large ones are equally likely, or taken from the constants and from other fields
of the same input. Half of the draws use a fixed seed and half a seed that is new in each run.
A failure prints that seed, and `BLUFFPROOF_PARITY_SEED=<seed>` repeats the run. When an
[adapter](#adapters) failed, the next run on the same computer uses the seed again and says so in a
warning, but not with `--fresh` or when `CI` is set.

For a `@stateful` feature, `verify` builds
[sequences of commands](../guides/stateful.md#5-verify) instead. The constants from the code go into
the setup and the arguments of the scenarios, and a number up to 256 also says how often a command is
repeated.

## Mistakes parity can miss

A passing run means that no compared input showed a difference. We measure what that is worth
by planting mistakes in correct implementations and running `verify`. The set has 43 mistakes
in Rust, TypeScript or Python code for four features and 17 in TypeScript code for eleven
others:

| Planted mistake | Found |
|---|---|
| `>` for `≥`, off by one, wrong or missing sign, at constants of the model | always |
| Lengths up to the caps above, also counted in bytes or UTF-16 units | always |
| Sums of a list, order, duplicates and neighbours in a list | always |
| Case, white space, CRLF, NUL and Unicode normalization | always |
| A boundary that is wrong for one enum value, or for two or three fields at constants at once | always |
| Products, percentages computed with floating point, 32-bit overflow | always |
| One value that no rule mentions, such as `amount == 777`, written as a number in the code | always, within the limits of [Constants from the code](#constants-from-the-code) |
| Two such values at once | only by chance |
| Large numbers with a rare remainder, such as `used % 512 == 77` above a million | only by chance |

These kinds can still pass, so look for them in review:

- a special case for a value or a text that is in neither the model, the theorems nor the
  feature, when the code computes it, reads it from data, or needs another such value with it
- anything outside a [`@range`](gherkin.md#number-ranges). The report lists every range
- a rare pattern in large numbers or long text, such as one remainder in many
- a mistake that needs four or more fields at certain values at once, or three when the model
  has many constants
- strings above 10,000 characters and arrays above 5,000 items, unless a sum or a neighbour
  shows the mistake earlier
- constants that `verify` cannot read as a number, for example one computed from an input
- anything outside the result of `evaluate`: time, files, network, other threads, state kept
  between calls, and how much time or memory the code takes. Describe state between calls as a
  [sequence of commands](../guides/stateful.md)
- code that is written to deceive the test. It runs in the test's process, so it can ask the
  oracle itself and copy the answers. The record that a test finished stops accidents and
  simple tricks, not that.

## Strength score

A suite can pass because its inputs miss the interesting cases. So after a pass, `verify` makes
small faults in copies of the model, one at a time, and asks for each: would an input that the
suite compared have shown the difference?

```text
Strength: 11 of 12 faults noticed
  Not noticed: `input.grams ≥ 30000` became `input.grams > 30000`
    in Specs.Freight.evaluate, formal/Specs/Freight.lean:22
    Caught by {"grams":30000}: the model gives {"fee":0}, the fault {"fee":7}
    Add this input to the suite.
```

If your code had this fault, the suite would still have passed. The input that catches it is not
a guess: `verify` ran the model and the changed model on it and asked the built oracle again.

These are the faults:

| Part of the model | Fault |
|---|---|
| `≤`, `<`, `≥`, `>`, `=`, `≠`, `==`, `!=` | The neighbouring or opposite comparison |
| `compare a b` and other functions that give an `Ordering` | Equal values count as less, or as greater |
| `isLE`, `isGE`, `Nat.ble` and the like | The neighbouring or opposite one |
| `Ordering.then`, `Ordering.swap` | The first value alone |
| `∧`, `∨`, `&&`, `\|\|`, `List.any`, `List.all` | The other one |
| A condition | Always true, always false |
| `+`, `-`, `*`, `/`, `%`, `min`, `max` | Another operation |
| A number | One more, one less |
| A text, a character, an enum value, `some` | Another text, character or value, `none` |
| `{ s with field := value }` | The field keeps its old value |
| A case of a `match` | The result of another case, with simple values for variables that only that case has |

Every definition and instance of the project that `evaluate` uses is changed, not those of Lean and
not what a `deriving` clause writes. For a `@stateful` feature these are `init`, `observe`, the
functions of the commands and what they use, but not `step`, `runFrom` and `evaluate`, which
`compile` writes. An input is then a whole sequence. Where a type has `≤` and no `<`, the neighbour of
`a ≤ b` is `a ≤ b ∧ ¬b ≤ a`. A number that is part of a type, such as the 3 in
`Vector Nat 3`, is not changed, because no program can get it wrong. A condition of the project such
as `Good n` is changed where the model decides it. Up to 100 faults are tried for each spec, spread evenly over
the model.

A change can break a proof next to it, as in `if h : n < 5 then ...`. `verify` runs such a copy
without its proofs, so the fault is tried like any other. Where the code of Lean relies on such a proof,
as an index into a list does, the copy first checks that it still holds. If it does not, the
changed model has no answer, and the fault shows as
`{"error":"a value is outside of its bounds"}`. This happens where the copy makes such a value, so a
fault that breaks a bound counts as noticed even if the rest of the model does not use that value.

A type can repeat a condition of the model: in `Fin.last (if a ≤ 3 then 0 else 7)` it is also a part
of the type of the result. The same goes for any other expression, such as the size in `Fin (size n)`.
`verify` then changes all copies in the definition together, also those in its own type and in the
types that the calls of the definition repeat.

A fault counts as **noticed** when the changed model gives another answer than the model on an
input that the suite compared, and as **missed** when only another input shows the difference. All
others are **undecided**, and the percentage leaves them out. The report says so for those that
do not fit: `11 of 12 faults noticed, 2 undecided; 3 more could not be tried and do not count`.

| `reason` | Meaning |
|---|---|
| `noInput` | No tried input shows a difference. The change may mean the same, or `verify` did not find the input that shows it. |
| `didNotFinish` | The changed model took more than 20 times the steps of the model on an input, mostly in a loop, and no other input shows a difference |
| `doesNotFit` | The change does not fit the types around it, so `verify` did not try it. It could still be a mistake in an implementation. |
| `rejected` | The changed model breaks a proof, and it is not safe to run it without that proof |
| `crashed` | The changed model crashed or needed too much memory |
| `notBuilt` | Lean could not compile the changed model |

`verify` could not test the last three, which count as not noticed for a [threshold](#threshold). After 11 crashes in one spec it does not try the rest, which
counts in `notRun` without an entry in the list. The report names five of each kind. Conditions that
became always true or always false come first among the undecided ones: maybe no input ever tried
that condition both ways. No fault is lost: the noticed, the missed, the undecided and those not
tried make up all faults of the model. Where a suite compares all inputs, faults that change no
answer are in `harmless` of the JSON report.

```text
  Not tested, rejected by Lean: `i < rates.size` became `i ≤ rates.size`
    in Specs.Freight.evaluate, formal/Specs/Freight.lean:22
  Undecided: the condition `input.grams = 700` became always false
    in Specs.Freight.evaluate, formal/Specs/Freight.lean:24
  Undecided and left out: 1 without an input that shows a difference
```

To find an input that shows a fault, `verify` changes the compared inputs, and looks for the limit of
each condition between two inputs where the condition differs. It can overlook a limit when all
inputs it tried lie on one side of it, or when it matters only in a small range of numbers. An input
outside a [`@range`](gherkin.md#number-ranges) never counts, because the oracle refuses it.

With several suites, each has its own score, and a fault is listed when any of them misses it. The
report lists five faults of each kind, and the [JSON report](json-report.md#strength-score) all of them.

A full score says little when there was little to notice. A model without a condition or a constant has
few places for a fault, or none. With fewer than three decided faults, one more line says so. It is no
warning:

```text
  0 faults change an answer of Specs.Total: the score says nothing about this spec
```

### Threshold

A lower score is information. To make it a requirement, set a threshold:

```toml
[strength]
min_percent = 90
```

Each suite then has to reach it for each feature. Half of the generated inputs change from run to
run, so the percentage uses only what every run finds out:

- **The inputs that every run compares** are the scenarios, the saved inputs and the inputs built from
  the constants of the model and of the code, or all combinations where `verify` compares all of them.
- **The faults that every run decides** are those that such an input shows, or that `verify` shows
  with an input it builds from them.

The percentage is the number of faults that a suite notices with an input that every run compares,
divided by the number of faults that every run decides and of those that `verify` could not test,
without the fraction. In the JSON report it is `noticedEveryRun * 100 / (decidedEveryRun + notRun)`. The two numbers in `11 of 12 faults noticed` are `noticed`
and `noticed + missed`. They count the inputs of this run too, so they can differ a little.

A fault that `verify` could not test counts as not noticed: nothing says that the suite would notice it. The
other undecided faults are not in the percentage. Many of them change nothing that an input could
show, so with them even a perfect suite could miss the threshold. Faults that were not tried because
the model has more than 100 are not in it either. So 100 percent does not mean that every
fault is noticed. The first line of the score says how many are left out:

```text
Strength: 6 of 6 faults noticed, 2 undecided; 13 more could not be tried and do not count
  Every run notices at least 100% of the faults that count (`min_percent = 90`)
```

A threshold also fails with the code `BP306` when a part of the model has faults that do not fit or
that could not be tested, and no fault of the same part was compared. No score says anything about
a mistake there. A part is any expression that faults change: a condition, arithmetic, a case of a
`match` or a constant. These rules say what counts:

- A fault was compared when an input showed it, noticed or missed, or when it ran on all inputs there
  are. An undecided fault does not count: it can be in code that changes nothing.
- A fault inside an expression is one of that expression, too.
- A fault in a function such as `isFree` is also one of the condition `isFree (n + 1)`, but not of its
  argument `n + 1`.
- Two parts that say the same, here or in another definition, count as one.

The message names the part and what to do about it:

- For a condition, call a definition of its own that returns `Bool`:

  ```lean
  def isFree (total : Nat) : Bool := decide (total ≥ 300)
  ```

- For a value, give it a name and use that in the types, too:

  ```lean
  def slotCount (days : Nat) : Nat := days * 2
  def slots (days : Nat) : Vector Nat (slotCount days) := Vector.ofFn fun day => day.val
  ```

- For a case of a `match` whose type says which case it is, there is no such way. No result of another
  case fits there. Write the `match` so that all cases give the same type, or leave out
  `min_percent`. A list that has its length in its type is an example.

With a threshold, a spec without a percentage fails the run with the code `BP306`, whatever the
cause: there is no score, no suite compared the spec, or no fault was decided. The message names the
spec and the cause.

A hand-written spec cannot have a threshold. Its test chooses its own inputs, and `verify` cannot
know which of them come again. The same code could pass once and fail once. So `verify` refuses
`min_percent` with exit code 2 when a hand-written spec is among the selected ones. In a project with
both kinds, put the threshold in a second configuration file and check the features with it, for
example `bluffproof verify --config ci/strength.toml --spec Shipping`.

### Limits that no input reaches

A model can refuse after 300 calls while no tested sequence is that long. Then an implementation
without the limit passes, and the faults around it are only undecided, like those that change
nothing. So `verify` also looks whether an input gets to each place of the model: whether each
condition was true and false, and each case of a `match` was taken. The report names a fixed limit
that no input reached:

```text
  Not tested by any input: `300 ≤ state.hits` was never true
    in Specs.Quota.onHit, formal/Specs/Quota.lean:52
```

With a threshold this is a `BP306` too. Add a [saved input](#saved-failing-inputs) or a scenario that
gets there, or make the limit a value of the input or the setup, so that a scenario can choose a small
one. For a list of more than about 100 items, save the input: Lean cannot check such a scenario unless
you raise `maxRecDepth`. If no input can get there, remove the condition.

This counts for a comparison with a number that does not depend on the input. The number is above 1, and
the comparison is in a stateful model, or in `evaluate` and not about the result of another definition.
Every other place that no input reached can be right, such as the case of an empty list that never comes
up. The report names it, but it fails nothing. Only the inputs that every run compares count, and those
that `verify` finds from them.

### What the score says nothing about

`verify` changes operators, comparisons, conditions, cases, constants and the like. It has no fault
for most functions of Lean, such as `Nat.gcd a b`. If no fault inside or around such a call was
compared, the report names it. This is information and fails nothing:

```text
  Not changed: `Nat.gcd input.a input.b`
    in Specs.Fee.evaluate, formal/Specs/Fee.lean:21
  Not reached, which can be right: `items.isEmpty` was never true
    in Specs.Fee.total, formal/Specs/Fee.lean:14
```

One call stands for all calls of the same function in a definition. Constructors, conversions between
types of numbers and lists, instances and `pure` are not in the list, because they only pass values on.

These limits remain, and the report shows them only as undecided faults or not at all:

- A compared fault around a call can be a coarse one. For `if isOlder a b then`, with a function of
  Lean that `verify` has no fault for, always true and always false are the only faults.
- A fault at the exact limit can be undecided while other faults of the same condition were noticed.
  Then nothing compared the two sides of the limit. Look at the undecided faults of a condition
  before you rely on a high percentage.
- A fault that does not fit is in the report. It fails a threshold only if no other fault of the same
  part was compared.

### When there is no score

The run has no score:

- with `--proof-only`, after a failure, and with `enabled = false`
- for a spec that no suite compared
- when `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN` names a program other than the oracle of this run
- when the model takes more than 100,000 steps for an input that every run compares
- when the program that computes it crashes or reaches a limit: 30 seconds without a sign of
  progress, 2 minutes for one spec, 3 GiB of memory. The report says which.

An input that only this run compared costs no score. When the model takes too long for it, the
score goes on without it.

Without a threshold, none of this changes the result of the run.

The program runs in up to four processes, one for each core, and in fewer when the computer has less
than 3 GiB of memory for each. Their number changes no score. On Linux the limit counts the memory of
the process without the files it maps. macOS tells only both together, and leaves out what it has
compressed. There `verify` takes off 2 GiB for the files of Lean, so the limit is approximate.

What a full score does not show: that the code is right, that the rules are right, or that other
faults would be noticed. A fault in your code that resembles no small change in the model, such as
a special case for one value, is not among them.

### Answers that the rules leave open

A proof shows that the model follows its theorems. It does not show that a theorem says all that its
rule says. For the rule "A longer stay costs 2 per started hour, at most 20", the theorem `fee ≤ 20`
also holds for a model that charges nothing for a whole day. So `verify` also puts each fault that
every run decides into the theorems and scenarios of the module, and evaluates them. When none of
them is false for the faulty model, the report shows it:

```text
Strength: 28 of 28 faults noticed
  No rule or scenario excludes these faults. All were tried together, as far as the tried inputs show:
    `input.minutes + 59` became `input.minutes + 58`
      in Specs.Parking.evaluate, formal/Specs/Parking.lean:24
      For {"minutes":61,"resident":true}: the model gives {"fee":2}, the fault {"fee":1}
      Together, rule "A longer stay costs 2 per started hour, at most 20" (line 67) and 1 more allow both answers.
    Is the second answer wrong? Then a rule or its proof is too weak: tell your agent which answer is right.
    Is it fine? Then there is nothing to do. The owner of the feature decides this, not an agent.
```

The model may be right all the same. The warning says that nothing but the model decides this answer,
so a wrong model would have been proven too. When both answers are fine, leave it.

A fault has one of these results, which the [JSON report](json-report.md#strength-score) counts:

| Result | Meaning |
|---|---|
| `contradicted` | A theorem or scenario is false for the faulty model. This is certain. |
| `accepted` | None is false for any tried values, and each one that the fault can reach was evaluated completely for the input that shows it. Only this result gives a warning. |
| `unclear` | None is false, but one that could be was not evaluated, or only in part. The report lists these statements in `unread` with the cause, and the text below says when that happens. Or the faulty model gives no answer for one of the values: it does not end within the limit of steps, or it ends the program. |
| `untried` | It was not checked. It has no input that every run compares or that `verify` builds from those, or the score left it out, or its change does not fit the types around it, or the time ran out. |

The report names a theorem only when some other value of a changed field would make it false for this
input. So `input.total ≤ 5000 ∨ (evaluate input).review = true` is not named for a total of 5000: it
allows any answer there. `verify` tries up to 60 other values for each field. When it finds no such
theorem, the report says so. When that search does not end, the report names every theorem that says
something about the input.

A fault that changes a condition in several places at once is one fault here too. With
[`@range`](gherkin.md#number-ranges), the shown input always lies in the range. The theorems hold for every
number, so one that speaks about numbers outside can still contradict a fault.

The values come from up to about 400 inputs, half of them the shortest, from the answers to them, and
from the constants of the model. A fault that is `unclear` in any case is tried with a quarter of them. Of the accepted faults that change the same fields, the report shows
the one with the shortest input. The text lists up to two for each spec and four in all. One more line
counts the faults without an answer:

```text
  Not known whether the rules exclude 5 faults: 2 unclear, 3 untried. --format json has the causes.
```

`verify` warns only when it is certain that the public theorems allow the second answer. It must know
all that each of them says about the input that shows the fault. The variables of a theorem can be:

- the input, or its fields, as in `(evaluate { a, b }).sum = a + b`. Patterns such as
  `{ input with resident := false }`, `item :: rest` and `some limit` work too.
- a value with few choices, such as a `Bool`.
- an item or a place of a list, with a condition such as `item ∈ input.items`,
  `place < input.items.length` or `input.items[place]? = some item`. With `input.items[place]? = none`
  there is no end to the places. Where it says the same, use `place = input.items.length`.
- a value that a condition gives, such as `evaluate input = output` or `member = { guest with member := true }`.

A theorem with any other variable, such as `k` in `input.total = 37 * k + r → ...`, can still contradict
a fault. When it does not, the fault is `unclear`, because the right value may not have been tried. With
`input.total / 37` in place of `k`, there is an answer.

A theorem can also compare the answers for several inputs, as in
`evaluate input = evaluate { a := input.b, b := input.a }`. `verify` then takes the input that shows the
fault for each of these calls in turn, and does the same for up to 7 further inputs that the theorems lead
to. It has to find the variables from the input, which works for the patterns above. When it cannot, or
when there are more inputs, the fault is `unclear` unless a theorem contradicts it.

These kinds of rules stay undecided in this way, also when they are too weak. A fault that they do
not contradict is `unclear`:

| Kind | Example |
|---|---|
| A step by a fixed amount | `(evaluate { total := input.total + 100 }).fee = (evaluate input).fee + 2` |
| A place after the end of a list | `input.items[place]? = none → ...` |
| `∃` or `match` around the answer | `∃ fee, (evaluate input).fee = some fee ∧ fee ≤ 20` |
| An order between inputs | `a.total ≤ b.total → (evaluate a).fee ≤ (evaluate b).fee` |
| Any limit | `9 ≤ limit → (evaluate input).fee ≤ limit` |
| Inputs that agree in a field | `member.total = guest.total → (evaluate member).fee ≤ (evaluate guest).fee` |
| A second input from a function | `(evaluate (promote guest)).fee = 0`. Write `{ guest with member := true }` instead |
| A list of inputs | `∀ order ∈ orders, (evaluate order).fee ≤ 20` |

The same holds for a fault in a definition that `evaluate` uses, when a public theorem is about this
definition. Private theorems do not count as rules. When only they say what the definition does, `verify`
cannot tell whether the rules are too weak, and the fault is `unclear`.

So no warning does not mean that every rule is strong enough. `unread` names the statements that Lean
could not evaluate. It can be empty, for example when a statement calls `evaluate` through a helper.

Lean cannot evaluate a statement about all numbers inside a conclusion, such as `∀ n, f n ≤ f (n + 1)`,
or one with `∃` without a list to search. A theorem whose conditions no tried value meets is in
`unread` too. A statement that reads an array with the help of a proof is not evaluated for a fault that
breaks a proof, because it could read outside of the array. The check changes only what the score
changes, so it says nothing about logic outside of its faults, or about a spec without a score.

Like the score, the check counts steps, so a busy computer does not change its result. Two limits of
time remain for what steps do not count, such as a loop in a function that only a theorem uses: 5
seconds for one evaluation and 20 seconds for a spec. A fault that needed more counts as `untried`,
never as another result, and the report says so:

```text
  Not checked whether the rules of Specs.Parking exclude 3 faults: the time ran out. Another run may check them.
```

The check does not look at the rules of a [`@stateful`](../guides/stateful.md) feature. They are about
each state that commands can lead to, and most of a state shows in no answer. So a fault that breaks a
rule only through the state could look as if no rule excluded it. The report has one line for each such
feature, and never a warning:

```text
  Not checked whether the rules of Specs.Lease exclude the faults: this check does not look at the rules of a @stateful feature
```

The result of the check is a warning. It fails no run, is not part of `min_percent`, and changes neither the evidence nor
the proof cache. `[strength] enabled = false` turns it off together with the score. A fault that
ends the program costs only itself. When a statement does so for the proven model, or faults of
the spec end more than 10 processes in the score and this check together, the score stays and the
report says that the rules were not checked.

### What it costs

On the examples of this repository, with one spec each, the score adds 1 to 2 seconds to a run, and
about 4 seconds when nothing is cached. The 36 specs in `specs/`, each compared by three suites,
take about 30 seconds more on four cores. Checking the rules adds about 15 percent to the
computing time of the score on these specs. Turn both off with `[strength] enabled = false` where that is
too long.

## Saved failing inputs

When an input fails, the test shrinks the input itself, field by field, until no simpler one
fails, so a bug that starts at 5,000 is reported at exactly 5,000 in every language. An
`evaluate` that panics or throws counts as a failure too. In TypeScript and Python each call
gets its own copy of the input, and the message says so when a failing `evaluate` changed it.

The test appends the shrunk input to the file that `BLUFFPROOF_PARITY_FAILURES` names. After the
suite has ended, `verify` adds it to `specs/corpus/<slug>.jsonl`, one input per line, without
duplicates. Only a failed run adds a line, so saving never changes the inputs of a run that
passes. A line that does not fit the feature fails `verify`, and so does a file whose feature is
gone. A feature whose combinations are all compared in every run has no such file.

[Work with failing inputs](../guides/failing-inputs.md) shows what to do with one.

## How the report finds a counterexample

When a suite fails, the report reads the suite's output and looks for the counterexample. Of several,
it shows the one with the shortest input, or the input that a generated test shrank to. The `human` format prints it under `Counterexample (<name> suite)` as `Input`,
`Expected` and `Actual` lines. The `markdown` and `pr-comment` formats render it as a
**Counterexample** block holding a `diff` code block. Lines are classified as follows.

| Diff prefix | Source line |
|---|---|
| `-` (expected, the oracle) | Starts with `expected`, `left:`, `want:` or `oracle:`. After a `- Expected` legend or an `@@` hunk header, any line starting with `- `. |
| `+` (actual, the implementation) | Starts with `actual`, `received`, `right:`, `got:` or `implementation:`. After the same legend, any line starting with `+ `. |
| `!` (witness) | Contains `counterexample`, `minimal failing input`, `falsifying example`, `failed after`, `shrunk`, `seed:` or `reproduce_failure`, plus up to six indented lines after it. |

The report treats the left or expected side as the oracle. Write assertions so that the
oracle value lands there:

| Framework | Assertion | What the report shows |
|---|---|---|
| Rust | `assert_eq!(oracle, implementation)` | `left:` becomes `-`, `right:` becomes `+` |
| vitest | `expect(implementation).toStrictEqual(oracle)` | vitest prints the oracle under `- Expected` and the implementation under `+ Received` |
| Any | A failure message whose lines start with `counterexample input:`, `expected:` and `actual:` | The first line becomes the witness, the other two become `-` and `+` |
| Any | Print a one-line JSON object with `expected` and `actual` keys | Each key becomes one diff line |

The [Python](../guides/python.md) and [Rust](../guides/rust.md) guides use the
`counterexample input:` form. The [TypeScript](../guides/typescript.md) guide uses the vitest
form and starts the assertion message with `counterexample input:`.

A JSON line is the most portable form. The report reads the first key it finds from
`expected`, `oracle`, `want` for the expected side and from `actual`, `received`, `got`,
`implementation` for the actual side, and adds `spec`, `seed`, `input`, `request` and
`case` as witness lines. This line:

```json
{"spec":"TokenBucket","input":{"capacity":5},"expected":{"allowed":true},"actual":{"allowed":false}}
```

renders as:

```diff
! spec: "TokenBucket"
! input: {"capacity":5}
- expected: {"allowed":true}
+ actual: {"allowed":false}
```

The block keeps at most 16 evidence lines of up to 240 bytes each. The raw log excerpt
follows it in a collapsed section.
