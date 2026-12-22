<!-- BEGIN BLUFFPROOF -->

## Bluffproof rules

- Get human approval before changing an existing feature in `specs/`.
- Run `bluffproof compile` after changing a feature. Edit the model and proofs outside the generated regions.
- Prove each rule as a property of the model. Remove every `sorry` and run `bluffproof verify --proof-only`.
- While proving one spec, run `bluffproof verify --proof-only --spec <Name>` for a faster check. It does not replace the full verify.
- Connect the parity harness to the production implementation and run `bluffproof verify --require-suites`.

<!-- END BLUFFPROOF -->

## Contributions

Use Conventional Commits for commit subjects and pull request titles. See [Contributing](CONTRIBUTING.md#pull-requests).
