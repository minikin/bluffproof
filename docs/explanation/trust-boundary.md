# Trust boundary

This page lists what a `PASSED` from `bluffproof verify --require-suites` rests on: what Lean's
kernel checked, what Bluffproof's own code checked, what was only tested, and what you trust
without a check.

In one sentence: the theorems hold for the model, and your code agreed with the model on the
inputs that were tried.

## Checked by Lean's kernel

- **Every theorem holds as stated**, for every input it covers. The proofs may use only Lean's
  three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.
- **Every scenario holds for the model**, as an `example` in the generated Lean code.

Lean checks these during the build. Then `leanchecker`, from the pinned toolchain, gives every
compiled module that the project builds to the kernel again: spec modules, helper modules,
`Main.lean` and dependencies.

The kernel checks what a theorem says, not whether it says enough.

## Checked by Bluffproof

A bug in one of these checks could let a false pass through. They are ordinary code, not proofs.

- **No escape hatches in the source.** A scan rejects `sorry`, `axiom`, `unsafe`, macros and
  other ways to run code or skip a proof. Then Lean's own parser reads each file and refuses every
  command that is not on a [short list](../reference/stages.md#forbidden-scan).
- **The text means what it says.** Statements are elaborated again and compared with the compiled
  theorems, and `100`, `≤`, `min` and `true` keep Lean's meaning. No declaration or function variable may
  share a name with something of Lean that a reader could take it for. Functions, types, instances and
  coercions that the project declares for its own types mean what their definitions say, so read
  those too: with `instance : LE Money`, the project decides what `≤` means for money.
- **No escape hatches in the compiled modules.** The audit is a separate Lean program that
  imports only the toolchain and reads the compiled modules as data. No project code runs in
  it, so a spec cannot change what the audit reports about it. Two further checks do load the
  project, because they need its lemmas. They run in a second process and can only add
  failures.
- **Only known build settings.** `verify` reads `formal/lakefile.toml` against a list of allowed
  settings. It rejects `lakefile.lean`, Git dependencies and toolchains that are not official
  Lean releases.
- **A theorem for each rule**, and generated code that matches the feature.
- **Empty theorems, as far as the check finds them.** For Gherkin features and OpenSpec
  capabilities, a theorem fails if it never applies the model, speaks only about inputs that are
  written out, assumes something impossible, would hold for any model at all, or repeats the
  statement of another rule. [Below](#empty-theorems-a-reviewer-must-find) is what this does not find.
- **Rules about more than a few states, as far as the check finds that.** In a `@stateful` feature,
  a theorem must be about a variable state or about command sequences that can go on. `verify` accepts the
  [forms that it knows](../guides/stateful.md#3-prove-the-rules). A rule of such a form can still say
  little. The strength score does not show that, because it measures the compared inputs, not the rules.
- **Oracle routing.** The oracle must send each spec name to that spec's own model.

### Empty theorems a reviewer must find

A theorem says nothing about the model when it would hold for any function in the place of
`evaluate`. No program can decide that for every statement. `verify` refuses a theorem when it finds a
proof of this kind:

- the project's own proof, when it never uses the definition of `evaluate`
- a proof that Lean's automation finds within a fixed limit of work. It sees through the project's
  non-recursive definitions and structures, and tries every value of small enums. It knows the
  equations of recursive functions, up to 12 of the project's own theorems about them, and simple facts
  about products and quotients.

So these forms are refused: assumptions that exclude each other, a conclusion that lists every value
of an enum, a structure with trivial fields, equal inputs with equal results, the model under another
name, the rule itself as an assumption, and an `if` whose condition never holds. When the proof uses the
definition without need and the automation finds no proof of its own, such a theorem passes. That
happens with:

- **text**: a fact about any string or character, such as `(evaluate input).name.toLower.length` equal
  to the length of the name, or a condition on a text that no text meets
- **recursive functions and list functions** when the fact needs induction, or a step that no theorem
  of the project states
- **products of variables** when the fact needs more than comparing one factor at a time, such
  as `2 * a * b ≤ a * a + b * b`
- **a theorem that needs more work than the limit**, such as one with a list of hundreds of values.

`verify` does not look for the following, because each does say something about the model. Look for
them when you read the statements:

- **An assumption that the model never meets**, such as `(h : (evaluate input).outcome = .refused)`
  next to conditions under which the model accepts. The conclusion can then be anything.
- **An assumption that no real input meets**, such as a limit above 2^53 - 1, or a value that your
  system never sends. No scenario of the rule meets such an assumption, so compare the two.
- **An assumption that no reachable state meets**, in a `@stateful` feature. `verify` does not notice a
  rule whose condition no reachable state meets, such as `state.count > setup.limit` when the count
  never passes the limit. To check a rule, add a scenario that meets its condition.
- **A fixed value for each field** in place of a condition, or inputs from a list that a function
  computes.
- **A copy of the model**, such as `evaluate input = compute input` where `evaluate` is defined as
  `compute`. It holds whatever `compute` does.
- **A weaker rule**: a result that is `accepted` or `review` where the rule says `accepted`, or a
  condition that the rule does not have. After a pass, `verify` warns about
  [some of these](../reference/evidence.md#answers-that-the-rules-leave-open). No warning does not
  mean that there are none.
- **A theorem for another rule** than the one it is named after, and two rules that say the same in
  different words.
- **A part without content** next to one with content: `0 ≤ total ∧ total ≤ amount` passes for its
  second part.

In a [hand-written spec](../guides/handwritten-specs.md), `verify` refuses only conclusions that hold
by their form, such as `x = x`. Everything in this section is up to the reviewer there.

## Tested on some inputs

- **The compiled oracle** gives the right answer for each scenario. That the compiled program
  equals the proven function on other inputs rests on Lean's compiler.
- **Your code**, for a Gherkin feature or an OpenSpec capability, gives the oracle's answer on the
  scenarios, the saved failing inputs, inputs
  built around the constants of the model and of the code, and at least 1,000 generated inputs. `verify` makes the
  comparison itself: it asks the oracle again for every input that the test reported.
- **All combinations** are compared when the inputs are only booleans, enums and numbers with
  a small range, with at most 1,000 combinations. Only then does no untried input remain.

- **Sequences of commands**, for a `@stateful` feature: the scenarios, the saved failing sequences,
  every command and pair of commands for up to 16 commands, repeated commands, and 1,000 random
  sequences of up to 50 commands. A mistake that needs a longer sequence, two objects at the same
  time, or two threads can pass.
- **Nothing outside a [`@range`](../reference/gherkin.md#number-ranges)** is compared, also when all
  combinations are. The report lists every range. The theorems still hold for every number.

A bug that appears only at a value unrelated to any constant in the model or the code can pass, and
so can one that needs two constants of the code at once.
[Mistakes parity can miss](../reference/evidence.md#mistakes-parity-can-miss) lists what we measured
and what to look for in review.

The [strength score](../reference/evidence.md#strength-score) shows how sharp the inputs were: how
many small faults in the model they would notice. No check depends on it, unless the project sets a
[threshold](../reference/evidence.md#threshold). To compute it, `verify`
runs the project's compiled model once more, after all checks have passed, in a process of its own.
That process refuses compiled modules that could run code while they are loaded, as the audit does.
It is not a sandbox either.

For a **hand-written spec**, `verify` compares in the same way, but requires only 100 distinct
inputs. Whether they reach the interesting cases shows only in the strength score. Read the generator in
review.

## Trusted without a check

| What | If it is wrong |
|---|---|
| The rules, scenarios and theorem statements | You prove the wrong thing |
| The command of each suite | It decides which adapter answers. With a filter such as `-run`, that can be another test than the generated one, which calls other code |
| The adapter in the parity test | It can report answers that your production code never gave, or repeat the oracle's own |
| The start of the adapter in a `@stateful` feature, which has to create or clear all state | Something left of one sequence can hide or cause a difference in another. `verify` repeats only some sequences to find that |
| JSON decoding and routing in `OracleWire.lean` and `Main.lean`, beyond the replayed scenarios | The oracle answers a different question |
| Lean's kernel, compiler, runtime, `leanchecker`, Lake and the C toolchain | A proof or the oracle is wrong |
| The `bluffproof` binary, the GitHub Action, elan and the Lean download | Any result |
| Restored build caches, see [below](#build-caches) | The proofs and the oracle may not be those of your sources |
| The computer that runs `verify`, and everything else on it | Any result |

`BLUFFPROOF_ORACLE_BIN` replaces the built oracle with another program. `verify` prints a
warning and records it in the report. With `--require-suites`, it accepts only a program with the same
bytes as the oracle it built.

## What a dishonest author can do

Bluffproof is made to catch mistakes, including confident ones by a coding agent. It is not made
to contain an author who wants to fake a pass.

**`verify` is not a sandbox.** Your test suites run with your permissions. Code that runs in a
suite can write the files that `verify` reads as evidence. Most other commands run nothing from the
project. [Commands on code you have not reviewed](../../SECURITY.md#commands-on-code-you-have-not-reviewed)
lists them.

**The agent hooks are a guard rail, not a sandbox.** They stop an agent from editing generated
code by accident and remind it to verify. A determined agent can get around them, for example
with a script whose contents the hook cannot see. [Agent hooks](../reference/hooks.md) lists what
they check.

**A weaker spec passes.** Delete a rule and its theorem, and `verify` has nothing left to
complain about. It checks the code against the spec it finds, not against the one you approved.

The control for all three is a person who reads the change. `bluffproof diff` makes that short:
it lists removed and changed rules, scenarios, theorem statements, suites and settings since the
base branch. It compares text and does not judge meaning. It does not look at test files or at
the CI workflow, so read those too. [Review spec changes](../guides/review-spec-changes.md)
shows how.

When nobody reads the change before the check runs, compare with a commit that somebody did read:
`bluffproof check-approved --commit <full-hash>` fails when a spec, a proof or a parity test differs
from it, and `bluffproof verify --fresh` ignores build files that were left in the project. The
agent must be stopped first, and `bluffproof` must come from a place it cannot write to. Neither
command reads the production code or the programs that run your tests.
[Coding agents in a pipeline](../guides/agent-pipelines.md) lists what remains.

## Build caches

Lake reuses what it built before. `verify` links the oracle again in every run that builds, and compares each other
file in the build directory with the hash that Lake recorded when it wrote the file. That finds a
file that was replaced or damaged. It does not find one that was replaced together with its record:
Lake would have to build everything again to notice. So someone who can write to `formal/.lake` can still leave
a compiled module or object file there that does not match your sources, and the oracle would be
linked from it. `leanchecker` rejects an invalid proof in it, but it cannot see that a valid proof
belongs to a different source.

Lean stores a file that starts with `module` in three parts, `.olean`, `.olean.server` and
`.olean.private`. `leanchecker` reads the proofs from the last part that exists, also beside a file
that is no `module`, where Lean ignores the other parts. An empty part would hide a wrong proof from
it. So the Axiom Audit, which runs first, refuses a part that does not belong to its module. It
decides that from the compiled module, not from Lake's record.

`leanchecker` also leaves some things in a compiled module unchecked, because Lean never writes them
in another way: a declaration under another name than its own, a quotient type besides that of Lean,
and what an inductive type says about its indices and its recursion. Each could make a false
statement provable, so the Axiom Audit compares them.

A commit cannot bring such files along: `verify` refuses a build directory in which Git tracks
anything. It cannot tell where the files came from when you unpack the project from an archive
without `.git`, or when a CI cache restores them.

When you do not trust whoever could write the directory, run `bluffproof verify --fresh`, which
builds in a new directory and does not read `formal/.lake`. In CI, [turn the proof cache off](../guides/github-action.md#caching).

The proof cache of `verify` is a different one. It is outside the project, `verify` checks the files
it names, and CI does not use it. Every program that runs as you can still write a false entry, and
an unconfined coding agent is such a program. `--fresh` and `--no-cache` ignore it.
[How the cache works](how-it-works.md#proof-cache) has the details.

The results for single modules and Bluffproof's own [compiled checks](how-it-works.md#compiled-checks)
are kept next to it, under the same conditions: whoever can write as you can replace them together with
their hash, and CI, `--fresh` and `--no-cache` do not use them.

## Check it yourself

1. Read each rule and the statement of its theorem in `formal/Specs/`. You can skip the proofs.
2. Read the `evaluate` adapter in the parity test. It should only call the production code. Check
   that the suite's command in `.bluffproof.toml`, if there is one, runs this test and no copy of it.
3. Run `bluffproof verify --fresh --require-suites`.
4. Break your code on purpose and check that `verify` fails.
