# How it works

Tests are only as good as the answers they expect. When one author writes the code and its
tests, a wrong assumption lands in both and the tests pass. This is common when a coding agent
writes both from one prompt.

Bluffproof takes the expected answers from somewhere else: a short model in Lean 4. You prove
that the model follows your rules, and a person reviews the rules. Lean compiles the model into
a program, the **oracle**. Your tests then ask the oracle for the right answer to each input.

```mermaid
flowchart TD
  F["Feature: rules and scenarios"] -->|bluffproof compile| L["Lean types and test, generated"]
  L --> M["You write the model and the proofs"]
  M --> S["Forbidden Scan and Spec Discovery"]
  S --> B["Lake Build"]
  B --> K["Kernel Check"]
  K --> A["Axiom Audit"]
  A --> R["Scenario replay on the built oracle"]
  R --> P{"Oracle Parity: same answers?"}
  C["Your code"] --> D["Adapter you write"] --> P
  P -->|yes| OK["PASSED"]
  P -->|no| X["Counterexample"]
```

A hand-written spec follows the same path without `bluffproof compile` and scenario replay.

<a id="forbidden-scan"></a><a id="spec-discovery"></a><a id="lake-build"></a><a id="kernel-check"></a><a id="axiom-audit"></a><a id="lake-configuration"></a><a id="scenario-replay"></a>

## Why there are several Lean checks

`lake build` alone is not enough to trust a proof. Each check closes a gap that the one before
it leaves open:

1. **Forbidden Scan** reads the source. Lean accepts `sorry` with a warning, and a macro or an
   `axiom` can make a false statement look proven. The scan rejects those words. It also
   accepts only a known list of Lake settings, because a setting can swap the compiled code.
2. **Spec Discovery** compares the Lean files with the feature: every rule needs a theorem, and
   the generated parts must be unchanged.
3. **Lake Build** compiles everything. Each scenario is an `example` that must hold.
4. **Kernel Check** gives every compiled module of the project to Lean's kernel again, without
   the rest of the compiler.
5. **Axiom Audit** reads the compiled modules as data. It sees what the source scan cannot, such
   as a declaration made by a macro, and it rejects theorems that say nothing about the model.

[Verification stages](../reference/stages.md) has the exact rules of each check.

## Why the oracle is replayed

The proofs are about the function `evaluate`. Your tests talk to a compiled program that reads
JSON, picks a spec by name and prints JSON. Those parts have no proofs. For each feature,
`verify` therefore sends every scenario to the built program and compares the answers before
any of your tests run. Reports call this check `Corpus`.

<a id="oracle-parity"></a><a id="which-inputs-are-compared"></a><a id="failure-evidence"></a>

## How your code is compared

Your test suite starts the oracle, sends it inputs, and calls your code with the same inputs
through a small **adapter** that you write. A suite that exits 0 has not proven that it did any
of this, so `verify` records what the oracle was asked, reads what the test reported, and
compares the two itself for Gherkin features and OpenSpec capabilities.

Random inputs rarely hit the one value where `>` and `>=` differ. So `verify` reads the constants
in the model and in the theorems and has the test try the values on both sides of each. It adds
your scenarios, the failing inputs of earlier runs, and 1,000 generated inputs. When all fields
are booleans or enums and there are at most 1,000 combinations, it tries all of them.

[Parity evidence](../reference/evidence.md) has the minimums and the full input rules.

<!-- pending: strength score, stateful testing -->

## One oracle process per suite

On an Apple Silicon laptop, starting `bluffproof-oracle` for a single `interval-merge` request
takes about 18 ms, while 1,000 requests to one running process take about 30 ms in total. So
the tests in this repository start the oracle once and send one line per input. The
[wire protocol](../reference/wire-protocol.md) guarantees one reply line per request line.

<a id="what-is-proven-and-what-is-tested"></a>

## What this adds up to

The model is proven to follow the theorems. Your code is tested against the model. Those are two
different kinds of evidence, and [Trust boundary](trust-boundary.md) lists what each one covers.
