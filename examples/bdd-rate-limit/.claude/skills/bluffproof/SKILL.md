---
name: bluffproof
description: Compile Gherkin specs, prove the Lean model, and verify implementation parity.
---
<!-- BEGIN BLUFFPROOF -->

## Verify with Bluffproof

Use this workflow when adding or changing verified behavior in a repository managed by Bluffproof.

### 1. Keep specifications human-owned

- Ask for explicit approval before editing an existing `.feature.md` or `.feature` file under `specs/`. Creating a new file under `specs/` is allowed without extra approval.
- Use Markdown with Gherkin in `.feature.md` files. Write sections as headings, put steps in a bullet list, and wrap tags in backticks. Use tables or JSON code fences for attachments.
- Use classic Gherkin in `.feature` files. Attach inputs and outputs with `Given` and `Then` clauses, DataTables, or JSON DocStrings (`"""json`). In both formats, put `@slug(<slug>)` or `@enum(<field>: a, b)` tags above the feature heading.
- Keep integers non-negative within `0 .. 9007199254740991`, and use `camelCase` keys.

### 2. Compile Lean scaffolding and parity harnesses

Run the compiler from the repository root after adding or updating a feature file.

```bash
bluffproof compile
```

Never edit `formal/Specs/OracleWire.lean` or lines inside `-- BEGIN GENERATED ... -- END GENERATED` blocks in `formal/Specs/*.lean`. Regenerate them with `bluffproof compile`.

### 3. Implement the Lean model and prove every rule

Edit only `def evaluate` and the `theorem` section of `formal/Specs/<SpecName>.lean`:

1. Write a total `evaluate` function without `partial`, `sorry`, `admit`, `axiom`, `native_decide`, or `set_option`.
2. Replace every `sorry` stub with a non-vacuous theorem about `evaluate` for each `Rule:` in the feature file.
3. Re-run `bluffproof compile` if you add public theorems so `formal/Specs/<SpecName>Check.lean` includes them in `#print axioms`.
4. Run `bluffproof verify --proof-only` until Forbidden Scan, Spec Discovery, Lake Build, Kernel Check, and Axiom Audit pass.

### 4. Wire parity tests and verify before stopping

1. Connect the generated test under `tests/` (`proptest`, `fast-check`, or `hypothesis`) to your production implementation, keeping the Lean oracle as the expected side across every input of a boolean and enum domain of at most 1,000 values, or across 1,000 or more generated inputs otherwise, plus the wire-rejection checks.
2. Run `bluffproof verify --require-suites` after your final edit so `formal/.lake/bluffproof-verified.json` records a fresh passing verification stamp.
3. When a counterexample appears, fix the implementation divergence rather than relaxing the oracle or tests, or ask the user before revising `specs/`.

<!-- END BLUFFPROOF -->
