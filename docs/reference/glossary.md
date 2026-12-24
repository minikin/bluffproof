# Glossary

| Word | Meaning |
|---|---|
| **Spec** | What the code must do, written for people and checked by Bluffproof. It is a Gherkin feature, an OpenSpec capability or a hand-written spec. |
| **Gherkin feature** | A spec in `specs/<slug>.feature.md` or `specs/<slug>.feature`, with rules and scenarios. `bluffproof compile` generates the Lean types and the test from it. |
| **Hand-written spec** | A prose document in `specs/<slug>.md` with a Lean module that you write in full. `compile` never touches it. |
| **Rule** | A statement about every input. Each rule of a feature needs its own theorem. |
| **Scenario** | One example of a rule, with concrete inputs and outputs |
| **Slug** | The short name of a spec, such as `01-shipping`. The module name and the test name come from it. |
| **Model** | Your rules as a Lean function, `evaluate`, from an input to an output |
| **Theorem** | A statement about the model that Lean checks for every input it covers |
| **Proof** | The Lean code that shows why a theorem holds. `sorry` marks a missing one. |
| **Kernel** | The small part of Lean that decides whether a proof is valid |
| **Axiom** | An assumption that Lean accepts without a proof. Bluffproof allows only Lean's three standard ones: `propext`, `Classical.choice` and `Quot.sound`. |
| **Vacuous theorem** | A theorem that is true but says nothing about the model, such as `evaluate input = evaluate input` |
| **Oracle** | The program that Lean builds from the model, `bluffproof-oracle`. It reads an input and prints the expected output. |
| **Parity** | Your code and the oracle give the same output for the same input |
| **Suite** | One test command that `verify` runs, such as `cargo test` or `pytest` |
| **Parity test** | The test in a suite that compares your code with the oracle |
| **Adapter** | The function in the parity test that calls your code, `evaluate(input)`. You write it, so Bluffproof trusts it. A test that gets its inputs from `verify` over the [adapter protocol](adapter-protocol.md) is called an adapter too. |
| **Counterexample** | An input for which your code and the oracle give different outputs |
| **Shrinking** | Making a counterexample as simple as possible before it is reported |
| **Guided input** | An input that `verify` builds from the constants of the model, such as 99, 100 and 101 for a limit of 100 |
| **Saved failing input** | A shrunk counterexample in `specs/corpus/<slug>.jsonl`. Every later run compares it first. |
| **Strength score** | How many small faults in the model the inputs that a suite compared would notice, such as 11 of 12 |
| **Scenario replay** | The check that sends each scenario to the built oracle. Reports call it `Corpus`. |
| **Spec library** | The 36 specs in the [specs/](../../specs/README.md) directory of this repository, there to copy from |
| **Verification stamp** | The file a passing `verify` writes, so that the agent hooks know which state was checked |
