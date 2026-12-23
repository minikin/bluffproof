<!-- BEGIN BLUFFPROOF -->

## Bluffproof rules

- Before your first change here, read `bluffproof guide`. It explains every step.
- Get human approval before changing an existing feature in `specs/`. Never weaken a rule, scenario, theorem or adapter to get a pass.
- Run `bluffproof compile` after changing a feature. Edit the model and proofs outside the generated regions.
- Prove each rule as a property of the model. Remove every `sorry` and run `bluffproof verify --proof-only`.
- While proving one spec, run `bluffproof verify --proof-only --spec <Name>` for a faster check. It does not replace the full verify.
- Connect the parity harness to the production implementation. After your last edit, run `bluffproof verify --require-suites`.

<!-- END BLUFFPROOF -->

## Working on Bluffproof itself

The rules above are for people who use the tool. This section is for changes to the tool.

A false pass is the worst bug it can have. When you are unsure whether something may pass, fail.
Write the failing test first. Never weaken or delete a test to get green.

| Task | Command |
|---|---|
| Set up Lean | `cargo run --locked -p bluffproof -- toolchain --local` |
| Build the command | `cargo build --locked -p bluffproof`, then use `target/debug/bluffproof` |
| Run one unit test | `cargo test --locked -p bluffproof --bins <name>` |
| Run one test file | `cargo test --locked -p bluffproof --test docs` |
| Run every command test | `CI=true cargo test --locked -p bluffproof` |
| Format and lint | `cargo fmt` and `cargo clippy --workspace --all-targets --all-features --locked -- -D warnings` |
| Everything CI checks | `just check` and `just verify-examples` |

Without `CI=true`, tests that need Lean are skipped when it is missing.

- `crates/bluffproof/src/` holds the command. [Contributing](CONTRIBUTING.md#finding-your-way-around)
  says what each module does.
- `specs/`, `formal/`, `src/`, `ts/` and `py/` are the spec library that the tool is tested on. Do
  not change a spec there, or an example's feature, without the approval of a maintainer.
- Generated blocks change only through `bluffproof compile`, and agent files through
  `bluffproof agents`, in this repository and in `examples/bdd-rate-limit`.
- When a command, flag, message or generated text changes, update `docs/`, the
  [guide for agents](crates/bluffproof/src/agent_guide.md) and `CHANGELOG.md` with it.
  Tests compare the first two with the command.

Use Conventional Commits for commit subjects and pull request titles. See
[Contributing](CONTRIBUTING.md#pull-requests).
