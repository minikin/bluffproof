# Bluffproof

**Catch the bugs that your AI agent's tests miss.**

When one agent writes both the code and its tests, a wrong assumption ends up in both, and the tests
pass. Bluffproof takes the expected answers from somewhere else: a small model of your rules, with
mathematical proofs that hold for every input and are checked by
[Lean 4](https://lean-lang.org/).

You approve the rules in plain language, written in
[Gherkin](https://cucumber.io/docs/gherkin/reference/) or
[OpenSpec](https://github.com/Fission-AI/OpenSpec). Bluffproof then tests your Rust, TypeScript, Python
or Go code against the model and shows you an input where they differ. The rules are proved, your code
is tested.

You do not need to learn Lean. Your coding agent writes the model and the proofs, and Lean checks every
proof itself, so a wrong proof is rejected no matter who wrote it. Your part is to check that the rules
say what you mean.

<p align="center">
  <a href="https://github.com/minikin/bluffproof/actions/workflows/ci.yml"><img src="docs/assets/badges/ci.svg" alt="CI"></a>
  <a href="https://crates.io/crates/bluffproof"><img src="docs/assets/badges/crates.svg" alt="crates.io"></a>
  <a href="#start-in-your-project"><img src="docs/assets/badges/languages.svg" alt="languages"></a>
  <a href="LICENSE"><img src="docs/assets/badges/license.svg" alt="license"></a>
</p>

## See it catch a bug

A shop ships orders of at least 100 for free. Smaller orders pay 7. Bluffproof reads such rules from
[Gherkin](https://cucumber.io/docs/gherkin/reference/) ([supported syntax](docs/reference/gherkin.md)) or from an
[OpenSpec](https://github.com/Fission-AI/OpenSpec) project ([guide](docs/guides/openspec.md)). This is the
whole spec, Gherkin written as Markdown:

```markdown
`@slug(01-shipping)`
# Feature: Shipping fee

## Rule: Orders of at least 100 ship free

### Scenario: A large order

- Given total is 250
- When the fee is computed
- Then fee is 0

## Rule: Smaller orders pay 7

### Scenario: A small order

- Given total is 40
- When the fee is computed
- Then fee is 7
```

This is the code. It passes both scenarios, and it is wrong:

```ts
export function shippingFee(total: number): number {
  return total > 100 ? 0 : 7;
}
```

Bluffproof reports the one order that is charged by mistake (output shortened):

```text
$ bluffproof verify --require-suites
bluffproof verify FAILED: 1/1 specs, 2 theorems, 2 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  [FAIL] TypeScript (726ms): node --test tests/01_shipping.oracle.test.ts
  Duration: 27.5s

Counterexample (TypeScript suite)
  Input: {"total":100}
  Expected: {"fee":0}
  Actual: {"fee":7}
```

`Expected` comes from the model. `Actual` comes from your code. Nobody wrote a test for 100:
Bluffproof read the number from the Lean model and tried 99, 100 and 101. The
[tutorial](docs/getting-started.md) builds this project from an empty directory.

The same mistake is easy to miss when one author, a person or a coding agent, writes both the
code and its tests: a wrong assumption ends up in both. In
[examples/rust-semver](examples/rust-semver/README.md#a-caught-bluff), the code has 10 passing
unit tests of its own and still matches versions that it must reject.

## Give this to your coding agent

You do not need to know Lean, and you do not need to read the rest of this page. Replace the part in
angle brackets and paste this into Claude Code, Codex, Cursor or any other coding agent:

```text
Set up Bluffproof for <the function or module>.

First read its guide for agents: run `bluffproof guide` if it is installed, otherwise read
https://raw.githubusercontent.com/minikin/bluffproof/main/crates/bluffproof/src/agent_guide.md

Show me the rules in plain language and wait for my approval before you prove anything.
If my code breaks an approved rule, show me the input and fix the code, not the rule.
At the end, tell me what was proved, what was tested and what I have to trust.
```

Your part is to read the rules and say yes, or correct them. Everything else rests on them, and no
tool can check that they are what you meant.

## What a pass means

| Claim | How it is checked | Limit |
|---|---|---|
| Your theorems hold for the model, for every input | Lean's kernel | Only what each theorem states. Read them. |
| No proof is skipped or assumed | A source scan and an audit of the compiled modules | Lean's three standard axioms are allowed |
| The scenarios match the model | Lean checks each one, then the built oracle replays them | Only the scenarios you wrote |
| Your code gives the model's answers | Your test suite, on generated inputs and on the values next to each constant in the model | Only the inputs tried |
| The inputs would notice a small mistake | After a pass, `verify` breaks the model on purpose and counts how many faults the inputs notice | A score, not a proof. It fails a run only if you set a threshold. |
| Your theorems exclude a small mistake | After a pass, `verify` looks for faults in the model that no theorem excludes, and shows an input | A warning, which fails no run. It cannot judge every rule. |
| The test calls your real code | Not checked | You write the adapter, the few lines that call your code |
| The rules are what you meant | Not checked | A person reviews the spec and the theorems |

[Trust boundary](docs/explanation/trust-boundary.md) has the full list of what is checked,
tested and trusted, and what an author who wants to cheat could do. The
[glossary](docs/reference/glossary.md) explains oracle, parity, adapter, axiom and model.

## When not to use it

- The behavior depends on time, network, files or threads that you cannot pass in as input. State that
  changes from call to call works, as a [sequence of commands](docs/guides/stateful.md).
- The inputs or outputs are decimals, or integers above 2^53 - 1. Amounts work as whole minor units,
  such as cents. Negative numbers and `null` work, [with a tag](docs/reference/gherkin.md#signed-integers).
- You cannot state the rules more simply than the code. Then the model only repeats the code.
- You need a proof about the production code itself. Use a verifier for your language.
- Nobody will review the spec and the theorems.
- The code is not Rust, TypeScript, Python or Go, and you do not want to write a small
  [adapter](docs/reference/adapter-protocol.md) for your test framework.
- You work on native Windows. Use WSL2.

## Install

Pick one. The first is the easiest.

**Ready-made binary**, if you have [cargo-binstall](https://github.com/cargo-bins/cargo-binstall):

```bash
cargo binstall bluffproof
```

**Build the latest release yourself**, with Rust 1.88 or later:

```bash
cargo install --locked bluffproof
```

**Build what is in `main` now**, if you want changes that are not released yet:

```bash
cargo install --locked --git https://github.com/minikin/bluffproof bluffproof
```

Without Rust, download a release archive for Linux or macOS and check its SHA-256, as
[Install](docs/install.md) shows. These pages describe the `main` branch,
which can be ahead of the latest release. The [changelog](CHANGELOG.md) lists the differences.

## Start in your project

You do not need to clone this repository. Run this in the root of your project, here for TypeScript:

```bash
bluffproof init 01-shipping --bdd --lang ts
bluffproof toolchain --local
bluffproof doctor
```

`init` writes a first spec, its Lean files and a test. Use `--lang rust`, `--lang python` or
`--lang go` for the other languages. `toolchain` downloads Lean, which is large: version 4.36.0 takes
3.1 GB on disk on Linux x86_64. The last line of `doctor` is `Ready.` or says what is missing.

Then give the [prompt](#give-this-to-your-coding-agent) to an agent, or follow the
[tutorial](docs/getting-started.md), which shows every step with every line to copy. In short: write
the rules in `specs/<slug>.feature.md`, write the model and its proofs, connect the test to your code,
and run `bluffproof verify --require-suites`. A project that uses
[OpenSpec](https://github.com/Fission-AI/OpenSpec) can
[compile its requirements in place](docs/guides/openspec.md).

## Try a finished example

This is optional. It shows a complete project that passes, before you write your own. The example is a
folder of this repository, so you clone the repository to get its files. Nothing is installed from the
clone: you use the `bluffproof` that you installed above. You also need Rust, because the example is
written in it.

```bash
git clone --depth 1 --branch v1 https://github.com/minikin/bluffproof
cd bluffproof/examples/bdd-access
bluffproof toolchain --local
bluffproof verify --require-suites
```

`--branch v1` takes the example that belongs to the newest release. Leave it out if you installed
from `main`.

The output, shortened:

```text
bluffproof verify PASSED: 1/1 specs, 2 theorems, 4 examples (leanprover/lean4:v4.36.0)
  Proofs: passed | Corpus: passed | Parity: passed
  [ok] Rust (2.0s, 10 suite-reported comparisons matched oracle): cargo test --locked --workspace
  Duration: 25.3s
```

`verify` also warns that the Lean toolchain is inside the project. That is expected after
`toolchain --local`.

The example decides who may create an API token. In `src/lib.rs`, change `"write" => confirmed`
to `"write" => true` and run `verify` again. It fails with the request that should have been
refused. The report also says that the proofs passed before and were not checked again
([proof cache](docs/explanation/how-it-works.md#proof-cache)).

```text
Counterexample (Rust suite)
  Input: {"confirmed":false,"scope":"write"}
  Expected: {"issued":false}
  Actual: {"issued":true}
```

## Day to day

`init` and `compile` install rules, a skill and hooks for Claude Code, Codex and Antigravity, so an
agent that opens the project later knows the workflow. `--no-agents` skips them.

| Need | Command |
|---|---|
| Explain the workflow to an agent | `bluffproof guide` |
| Check the setup | `bluffproof doctor` |
| Update generated files after a feature edit | `bluffproof compile` |
| Fail when generated files are out of date | `bluffproof compile --check` |
| Find proofs, or an input on which a rule is false | `bluffproof prove --spec Shipping` |
| Check one spec quickly while editing it | `bluffproof verify --proof-only --spec Shipping` |
| Full check, required before you finish | `bluffproof verify --require-suites` |
| The same result as JSON | `bluffproof verify --require-suites --format json` |
| Spec changes since a branch point | `bluffproof diff --base origin/main` |
| Fail when a spec, proof or oracle test differs from an approved commit | `bluffproof check-approved --commit <full-hash>` |
| Which packages of a repository need a check | `bluffproof plan --base <verified-commit>` |

A script should read `decision` in the JSON report: only `passed` means that your code was compared.
Exit code `0` can also mean that nothing was. [JSON reports](docs/reference/json-report.md) and
[exit codes](docs/reference/cli.md#exit-codes) list every result.

The hooks prevent accidents. They are not a sandbox: see
[Coding agents](docs/guides/agents.md).

## In CI

```yaml
steps:
  - uses: actions/checkout@v4
  - uses: minikin/bluffproof@v1
```

`@v1` is the newest release and moves with each new 0.x or 1.x release.
`@v0.2.2` or a release commit SHA stays on one build. The Action installs the CLI and Lean, not
your test runner. On a pull request, it also lists removed and changed rules.
[GitHub Action](docs/guides/github-action.md) has the whole workflow file and shows how to run `main`.

## Examples and spec library

[examples/](examples) holds eleven standalone projects. Each one is complete and passes.

These read their rules from an [OpenSpec](https://github.com/Fission-AI/OpenSpec) project:

| Example | Language | What it shows |
|---|---|---|
| [Shop refunds](examples/openspec-refunds) | TypeScript | A proposed change, checked before it is archived |
| [Subscription billing](examples/openspec-subscription) | Python | Rules over a sequence of events: trial, failed payment, cancellation |
| [Document permissions](examples/openspec-permissions) | Go | A rule that holds for every request: a suspended account is always denied |
| [Shipping quote](examples/openspec-shipping) | Rust | The smallest one to start from |

These start from a [Gherkin](https://cucumber.io/docs/gherkin/reference/) feature:
[bdd-access](examples/bdd-access) and [bdd-rate-limit](examples/bdd-rate-limit) in Rust,
[go-rate-limit](examples/go-rate-limit) in Go, and [python-lease](examples/python-lease), which
describes a sequence of commands in Python.

These check a published package against a hand-written spec:
[typescript-lru-cache](examples/typescript-lru-cache), [python-cidr-acl](examples/python-cidr-acl)
and [rust-semver](examples/rust-semver).

The repository also holds a [spec library](specs/README.md) to copy from: 36 specs, 330 theorems
and 139 examples, each spec with Rust, TypeScript and Python implementations.

## Documentation

- **For agents:** [guide](crates/bluffproof/src/agent_guide.md), [llms.txt](llms.txt)
- **Learn:** [tutorial](docs/getting-started.md)
- **Do:** [write a spec](docs/guides/writing-a-spec.md),
  [use OpenSpec](docs/guides/openspec.md),
  [review spec changes](docs/guides/review-spec-changes.md),
  [work with failing inputs](docs/guides/failing-inputs.md),
  [work with coding agents](docs/guides/agents.md),
  [check an agent in a pipeline](docs/guides/agent-pipelines.md), [troubleshoot](docs/troubleshooting.md)
- **Look up:** [command line](docs/reference/cli.md), [configuration](docs/reference/config.md),
  [JSON reports](docs/reference/json-report.md), [Gherkin](docs/reference/gherkin.md), [glossary](docs/reference/glossary.md)
- **Understand:** [how it works](docs/explanation/how-it-works.md),
  [trust boundary](docs/explanation/trust-boundary.md)
- **Everything else:** [table of contents](docs/SUMMARY.md),
  [contributing](CONTRIBUTING.md), [security](SECURITY.md)

## License

MIT. See the [LICENSE](LICENSE) file.
