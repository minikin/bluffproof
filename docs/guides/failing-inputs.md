# Work with failing inputs

When your code and the oracle disagree, the report shows the simplest input that still fails:

```text
Counterexample (TypeScript suite)
  Input: {"total":100}
  Expected: {"fee":0}
  Actual: {"fee":7}
```

`Expected` is the oracle. `Actual` is your code.

## Decide which side is wrong

Read the rule in the spec, not the code. Then:

- **The code is wrong.** Fix it and run `bluffproof verify --require-suites` again.
- **The model is wrong.** Fix `evaluate`. Its theorems may need new proofs. Do not weaken a
  theorem so that a wrong implementation passes.
- **The rule is unclear.** Ask the person who owns the spec. Add a scenario with this input.

## Keep the input

`verify` adds the shrunk input to `specs/corpus/<slug>.jsonl`. Commit that file. Later runs
compare its lines before anything else, in every language. `verify` never removes a line.

After you rename or remove a field, old lines no longer fit the feature, and `verify` names the
file and the line. Correct or delete those lines.

A feature with so few inputs that every run compares all of them has no such file.

## Repeat a run

Half of the generated inputs change from run to run. A failing test prints its seed. To repeat
that run, set it:

```bash
BLUFFPROOF_PARITY_SEED=3695454625 bluffproof verify --require-suites
```

For Go and other [adapters](../reference/adapter-protocol.md), the next run on the same computer
repeats the seed by itself, until the feature passes. Set it only to repeat a failure from another
computer, for example from CI.

## Ask the oracle directly

Every `verify` run of a Gherkin feature builds the oracle, with `--proof-only` too. It reads one
JSON request per line:

```bash
printf '%s\n' \
  '{"spec":"01-shipping","input":{"total":100}}' \
  '{"spec":"01-shipping","input":{"total":99}}' \
  '{"spec":"01-shipping","input":{"total":1.5}}' \
  | ./formal/.lake/build/bin/bluffproof-oracle
```

```text
{"fee":0}
{"fee":7}
{"error":"non-canonical integer number token containing '.'"}
```

[Wire protocol](../reference/wire-protocol.md) explains the errors.
[Parity evidence](../reference/evidence.md) says which inputs are compared.
