<!-- BEGIN BLUFFPROOF -->

## Bluffproof rules

See `.claude/rules/bluffproof.md` for the project rules.

- Before your first change here, read `bluffproof guide`. It explains every step.
- Get human approval before changing an existing feature in `specs/`. Never weaken a rule, scenario, theorem or adapter to get a pass.
- Run `bluffproof compile` after changing a feature. Edit the model and proofs outside the generated regions.
- Prove each rule as a property of the model. Remove every `sorry` and run `bluffproof verify --proof-only`.
- While proving one spec, run `bluffproof verify --proof-only --spec <Name>` for a faster check. It does not replace the full verify.
- Connect the parity harness to the production implementation. After your last edit, run `bluffproof verify --require-suites`.

<!-- END BLUFFPROOF -->
