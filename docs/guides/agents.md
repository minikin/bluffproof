# Coding agents

A coding agent can write the model, the proofs and the adapter. You keep the part it cannot do
for you: deciding what the rules are. This page shows how to set that up for Claude Code, Codex
and Antigravity, and gives an agent the exact commands.

To start in a new project, paste the prompt from the
[README](../../README.md#give-this-to-your-coding-agent). It sends the agent to
[one guide](../../crates/bluffproof/src/agent_guide.md) that covers installation, rules, proofs,
adapters and error messages. `bluffproof guide` prints the same text without a network.

## Who does what

| Step | Who |
|---|---|
| Write or approve `specs/<slug>.feature.md` | You |
| `bluffproof compile`, `evaluate`, proofs, adapter, production code | The agent |
| `bluffproof verify --require-suites` | The agent, and CI |
| Read the theorem statements, the adapter and the [spec changes](review-spec-changes.md) | You |

## Commands for the agent

```bash
bluffproof doctor                                      # is everything installed
bluffproof compile                                     # after each feature change
bluffproof prove --spec RateLimit                      # proofs for `sorry`, or an input that breaks a rule
bluffproof verify --proof-only --spec RateLimit        # fast check of one spec while proving it
bluffproof verify --require-suites                     # required before finishing
bluffproof verify --require-suites --format json       # the same result, for a program to read
bluffproof compile --check                             # changes nothing, exit 10 when out of date
```

`prove` is no check at all. When it calls a rule false, the agent fixes the model or asks you about
the rule, and does not change the theorem.

The fast check is never the last one: it does not run your code. Tell an agent or a script to read
`decision` in the JSON, not the exit code alone. Only `passed` means that the code was compared.
`not_checked` also exits 0. `diagnostics` and `nextAction` say what to fix. See
[JSON reports](../reference/json-report.md).

## Install the rules and hooks

`bluffproof init` and `bluffproof compile` install them. `--no-agents` skips them. On their own:

```bash
bluffproof agents          # write the files that are missing or out of date
bluffproof agents --check  # exit 10 and name each file that is missing or out of date
```

Commit the files, so that every clone gets the same hooks. Install the `bluffproof` CLI on every
machine where an agent works: without it, the hooks allow everything. Codex runs the hooks only
after you review and trust them, and asks again when a definition changes.

The agent gets these rules, in `AGENTS.md`, `CLAUDE.md` and `GEMINI.md`, and a `bluffproof` skill
with the steps in more detail:

```markdown
- Before your first change here, read `bluffproof guide`. It explains every step.
- Get human approval before changing an existing feature in `specs/`. Never weaken a rule, scenario, theorem or adapter to get a pass.
- Run `bluffproof compile` after changing a feature. Edit the model and proofs outside the generated regions.
- Prove each rule as a property of the model. Remove every `sorry` and run `bluffproof verify --proof-only`.
- While proving one spec, run `bluffproof verify --proof-only --spec <Name>` for a faster check. It does not replace the full verify.
- Connect the parity harness to the production implementation. After your last edit, run `bluffproof verify --require-suites`.
```

Bluffproof changes only the text between its own markers in those files.
[Managed files](../reference/hooks.md#managed-files) lists every file.

## What the hooks do

| When the agent | The hook |
|---|---|
| Edits an existing feature, a saved failing input or `.bluffproof.toml` | Asks you. Codex cannot ask, so it refuses. |
| Edits a generated block, the Lean project files or the hook files | Refuses, and says what to do instead |
| Runs a command that the hook cannot read and that could reach a protected file | Asks you. Codex refuses. |
| Edits a feature or a Lean file | Reminds it to compile or verify |
| Changes a feature or deletes a saved failing input through a script or a build tool | Sends it back once to show you the diff |
| Stops without a passing `verify` for its edits | Sends it back once with the command to run |

A new feature file needs no approval.

**The hooks are a guard rail, not a sandbox.** They stop accidents. An agent that can run commands
as you can get around them. Review the pull request and run `verify` in CI.
[Agent hooks](../reference/hooks.md) has the exact behavior.

To check in a pipeline that an agent changed nothing it is checked with, see
[Coding agents in a pipeline](agent-pipelines.md).

### Approve feature edits for a session

Set this in the shell that starts the agent. It has no effect when the agent sets it:

```bash
export BLUFFPROOF_ALLOW_SPEC_EDIT=1
claude
```

Unset it when the spec change is done.

### Too many questions

If the hook asks about commands that you consider harmless, let it allow the ones it cannot read:

```toml
[hook]
unsure = "allow"
```

Proven writes to protected files are still refused, and feature edits still ask.
[Details](../reference/hooks.md#allowing-commands-the-hook-cannot-model)

<a id="the-verification-stamp"></a><a id="lifecycle-events"></a><a id="how-a-hook-runs"></a><a id="managed-files"></a>

## Prompts

The installed rules and skill describe the workflow, so a prompt only has to name the feature, the
files and the finish line.

### A new verified feature

Write the feature yourself, or ask the agent for a draft and review it before anything
else. A new file under `specs/` needs no approval. Then:

```text
I added specs/02-token-refill.feature.md. Run bluffproof compile, write evaluate in
formal/Specs/TokenRefill.lean outside the generated blocks, and prove every rule stub as a
property of evaluate without sorry. Implement the refill in src/token_refill.rs, connect
tests/02_token_refill_oracle.rs to it, and finish with bluffproof verify --require-suites.
```

A `sorry` left behind fails the Forbidden Scan. A stub such as
`evaluate input = evaluate input` fails Spec Discovery as tautological, and the Axiom
Audit rejects a theorem that never uses the model or assumes something impossible. An
agent that tries to stop before a passing `verify` is sent back by the Stop hook with the
command to run.

### A new rule in an existing feature

Edit the feature yourself, since the hooks make the agent ask before it touches it. Then:

```text
I added the rule "Refund the cost of a cancelled request" to
specs/01-rate-limit.feature.md. Run bluffproof compile, prove the new rule stub in
formal/Specs/RateLimit.lean, and update src/lib.rs until
bluffproof verify --require-suites passes. Do not touch the other theorems.
```

`compile` appends one stub per new `Rule:` title and keeps your model and proofs. When one of
them no longer fits the feature, it exits 10 and names the line to change. It also
refreshes the generated blocks of the parity test, which carry the new scenarios, fields
and invalid inputs, and leaves your `evaluate` adapter as it is. When the rule adds or
renames a field, the adapter needs the same change.

### A counterexample

Paste the `Counterexample` section of the report and keep the oracle on the expected
side:

```text
bluffproof verify --require-suites failed Oracle Parity:

Counterexample (Rust suite)
  Input: {"cost":2,"limit":10,"used":8}
  Expected: {"allowed":true,"rejected":false,"remaining":0}
  Actual: {"allowed":false,"rejected":true,"remaining":2}

Expected is the Lean oracle. Fix src/lib.rs so it agrees, without changing specs/,
the Lean model or the theorems. If you think the feature is wrong, stop and tell me why.
Finish with bluffproof verify --require-suites.
```

If the input deserves its own scenario, the agent proposes it and you add it to the
feature.

## In CI

```bash
bluffproof compile --check
bluffproof agents --check
bluffproof verify --require-suites
```

These fail when a feature changed without a compile, when someone edited the agent files, and
when the code disagrees with the model. The [GitHub Action](github-action.md) runs the last one
and lists the spec changes of a pull request.
