---
name: bluffproof
description: Write rules in plain language, prove a Lean model of them, and compare the real code with it. Use when adding or changing behavior that Bluffproof verifies.
---
<!-- BEGIN BLUFFPROOF -->

## Verify with Bluffproof

Read `bluffproof guide` first. It has the feature syntax, proofs that work, adapters and a table of error messages. This is the short version.

### 1. The human owns the rules

- Draft a new `.feature.md` under `specs/`, show the rules in plain language with an example at each limit, and wait for approval before you prove anything.
- Get explicit approval before you change an existing feature or an OpenSpec requirement that Bluffproof compiles. `bluffproof diff --base <ref>` lists what a branch removed, changed or loosened.

### 2. Compile

Run `bluffproof compile` after every change to a feature. It never changes a model or proof you wrote. When your code no longer fits the feature, it exits 1 and names the lines to change.

Never edit lines between `-- BEGIN GENERATED` and `-- END GENERATED`, `formal/Specs/OracleWire.lean` or the `*Check.lean` file of a feature.

### 3. Model and prove

Edit `formal/Specs/<SpecName>.lean` with your file editing tool, not with a script:

1. Write a total `def evaluate` from the approved rules, not from the code.
2. Replace every `sorry` stub with a theorem that states the whole rule about `evaluate`.
3. Run `bluffproof verify --proof-only --spec <SpecName>` until it passes. It checks one spec and does not run your code.

### 4. Compare the real code and finish

1. Make the `evaluate` function of the generated test call the production function. Convert values there and nothing else.
2. Run `bluffproof verify --require-suites`, without `--spec` or `--proof-only`, after your final edit.
3. When it prints a counterexample, check the input against the approved rules and fix the side that breaks them. Never relax a rule, theorem, adapter or test. If the rules do not settle it, ask the human.
4. Report what was proved for the model, how many inputs were compared, and what the human has to trust.

<!-- END BLUFFPROOF -->
