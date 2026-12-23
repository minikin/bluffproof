# Coding agents

Bluffproof installs project rules, a `bluffproof` skill and lifecycle hooks for Claude Code,
Codex and Antigravity. The rules and the skill describe the workflow, and the hooks guard
it. Claude Code and Antigravity have to ask you before they change an existing feature, and
Codex is refused. Edits to generated Lean and to the hook files are denied. An agent that
tries to stop before a passing `bluffproof verify` covers its edits is sent back once with
the command to run. So is an agent whose script, build tool or patch changed a feature
without your approval.

The hooks are a guard rail, not a sandbox. An agent that can run commands as you can also
change what the hooks read. Reviewing changes to `specs/` and `.bluffproof.toml` in the pull
request, and running `bluffproof verify` in CI, stay the real control.

The workflow is the one in [Writing a spec](writing-a-spec.md). You own the
`specs/*.feature.md` and `specs/*.feature` files. The agent runs `bluffproof compile`, writes `evaluate`, proves
each `Rule:` as a theorem about it, connects the generated parity test to the production
code and runs `bluffproof verify --require-suites` until it passes.

## Install the agent files

`bluffproof init` and `bluffproof compile` install the files after every successful run.
`--no-agents` skips them. Bluffproof preserves text outside its marked section in
`AGENTS.md`, `CLAUDE.md` and `GEMINI.md`.

```bash
bluffproof init 01-rate-limit --bdd --lang ts --no-agents
bluffproof compile --no-agents
```

`bluffproof agents` installs or refreshes them on their own, and `--check` reports drift
without writing anything, which suits CI:

```bash
bluffproof agents          # write the files that are missing or out of date, and say how many
bluffproof agents --check  # exit 10 and name each file that is missing or out of date
```

In a project with only a hand-written `CLAUDE.md`, `--check` prints:

```text
error: AGENTS.md is missing or out of date
CLAUDE.md is missing or out of date
GEMINI.md is missing or out of date
.claude/rules/bluffproof.md is missing or out of date
.agents/skills/bluffproof/SKILL.md is missing or out of date
.claude/skills/bluffproof/SKILL.md is missing or out of date
.claude/settings.json is missing or out of date
.codex/hooks.json is missing or out of date
.agents/hooks.json is missing or out of date
.agents/hooks/bluffproof-hook.sh is missing or out of date
Run `bluffproof agents`.
```

`agents` uses the same project root as `init`, described in
[Command line](../reference/cli.md#project-root). Commit the files, so that every clone of
the repository gets the same hooks. Codex runs the hooks in `.codex/hooks.json` only after
you review and trust them, which it asks for when you first open the project and again
whenever a hook definition changes, for example after an upgrade of Bluffproof changes
what `bluffproof agents` writes.

## Managed files

| File | For | Contents |
|---|---|---|
| `AGENTS.md` | Codex, and other agents that read `AGENTS.md` | The five project rules |
| `CLAUDE.md` | Claude Code | The five rules and a pointer to `.claude/rules/bluffproof.md` |
| `.claude/rules/bluffproof.md` | Claude Code | The five rules |
| `GEMINI.md` | Antigravity | The five rules |
| `.agents/skills/bluffproof/SKILL.md` | Codex, Antigravity | The `bluffproof` skill, with frontmatter |
| `.claude/skills/bluffproof/SKILL.md` | Claude Code | The same skill |
| `.agents/hooks/bluffproof-hook.sh` | All three | The hook wrapper, installed with mode `0755` |
| `.claude/settings.json` | Claude Code | `SessionStart`, `PreToolUse`, `PostToolUse` and `Stop` entries under `hooks` |
| `.codex/hooks.json` | Codex | The same four events under `hooks` |
| `.agents/hooks.json` | Antigravity | The same four events under `bluffproof` |

The five rules:

```markdown
- Get human approval before changing an existing feature in `specs/`.
- Run `bluffproof compile` after changing a feature. Edit the model and proofs outside the generated regions.
- Prove each rule as a property of the model. Remove every `sorry` and run `bluffproof verify --proof-only`.
- While proving one spec, run `bluffproof verify --proof-only --spec <Name>` for a faster check. It does not replace the full verify.
- Connect the parity harness to the production implementation and run `bluffproof verify --require-suites`.
```

When `.bluffproof.toml` has an `[openspec]` table, `bluffproof agents` adds two rules about
[OpenSpec specs](openspec.md) to these files and to the skill.

The skill expands them into four steps. It keeps specs human-owned, compiles after every
feature change, has the agent write a total `evaluate` and a non-vacuous theorem per rule
without `partial`, `sorry`, `axiom` or `native_decide`, and ends with a passing
`bluffproof verify --require-suites`. On a counterexample it tells the agent to fix the
implementation, or to ask you before it revises `specs/`.

### The fast inner loop

While an agent works on one spec, a full `verify` after each edit is slow. This run skips the
parity suites and audits only the named spec:

```bash
bluffproof verify --proof-only --spec RateLimit
```

The rules, the skill and the `PostToolUse` hint all name it. It is a check between edits and
never the last one: it runs no implementation, and its stamp does not satisfy the `Stop` hook
in a project with parity suites. `bluffproof verify --require-suites` is still required.

### What a rerun changes

Bluffproof owns only the text between `<!-- BEGIN BLUFFPROOF -->` and
`<!-- END BLUFFPROOF -->` in the Markdown files.

- A missing file is created with that block, plus frontmatter for `SKILL.md`.
- An existing file without the markers gets the block appended after a blank line.
- A file with one ordered pair of markers gets the block replaced. The text before and
  after it stays.
- Any other layout stops the run, for example
  `AGENTS.md: expected a single ordered pair of Bluffproof markers`.

The JSON files are merged event by event. Bluffproof removes every hook whose command runs
`bluffproof-hook.sh`, keeps every other hook and setting, and adds its current command
back to the group with the same `matcher`, or to a new group. A group that the removal
leaves empty is dropped. A file that changes is written back as pretty-printed JSON with
sorted keys, and a second `bluffproof agents` run writes nothing.

## How a hook runs

Each agent calls the wrapper with its own name and the event:

| Agent | Config | Command |
|---|---|---|
| Claude Code | `.claude/settings.json` | `"$CLAUDE_PROJECT_DIR"/.agents/hooks/bluffproof-hook.sh claude <Event>` |
| Codex | `.codex/hooks.json` | A `sh -c` script that walks up from `$PWD` to the directory holding `.agents/hooks/bluffproof-hook.sh` and runs it with `codex <Event>` |
| Antigravity | `.agents/hooks.json` | `./hooks/bluffproof-hook.sh antigravity <Event>`, relative to `.agents/` |

The wrapper runs `bluffproof hook --agent <agent> --event <Event>` with the agent's JSON
payload on stdin. In your project it tries two commands in order:

1. `$BLUFFPROOF_BIN`, when set
2. `bluffproof` on `PATH`

It never runs a binary from your project's `target/` directory. Inside Bluffproof's own
Cargo workspace, identified by `crates/bluffproof/Cargo.toml` beside `.agents/`, it tries
`$BLUFFPROOF_BIN`, then `target/release/bluffproof`, then `target/debug/bluffproof`, then
`bluffproof` on `PATH`, so a contributor's fresh build answers the hooks.

The wrapper probes each candidate with `<bin> hook --help` and moves on to the next one
when the command is missing, fails, or is an older release without the `hook` subcommand.
A `BLUFFPROOF_BIN` that points at such a binary falls through the same way. If no
candidate answers, the wrapper discards the payload and returns the allow response for the
event.

`hook` finds the project from the payload's `cwd`, or `workspacePaths[0]` for Antigravity,
by walking up to the nearest directory with `formal/lakefile.toml`, a regular `specs/`
directory that holds at least one regular `.feature` or `.feature.md` file, or `.git`.
When that directory has neither `formal/lakefile.toml` nor `specs/`, `SessionStart`,
`PostToolUse` and `Stop` are allowed. `PreToolUse` still runs when
`.agents/hooks/bluffproof-hook.sh` exists in that directory or an ancestor of the working
directory.

## Lifecycle events

Each config registers four events. In Claude Code and Codex every event is a list of
groups with an optional `matcher`. Antigravity's `.agents/hooks.json` keeps its events
under a top-level `bluffproof` object, uses matcher groups for `PreToolUse` and
`PostToolUse`, and lists `SessionStart` and `Stop` handlers directly:

```json
{
  "bluffproof": {
    "PreToolUse": [
      {
        "hooks": [{"command": "./hooks/bluffproof-hook.sh antigravity PreToolUse", "type": "command"}],
        "matcher": "edit_file|write_file|run_command"
      }
    ],
    "Stop": [{"command": "./hooks/bluffproof-hook.sh antigravity Stop", "type": "command"}]
  }
}
```

The matchers decide which tool calls reach `PreToolUse` and `PostToolUse`:

| Event | Claude Code | Codex | Antigravity |
|---|---|---|---|
| `SessionStart` | Every session | Every session | Every session |
| `PreToolUse` | `Edit\|Write\|MultiEdit\|Bash` | `^(Bash\|apply_patch)$` | `edit_file\|write_file\|run_command` |
| `PostToolUse` | `Edit\|Write\|MultiEdit\|Bash` | `^(Bash\|apply_patch)$` | `edit_file\|write_file` |
| `Stop` | Every stop | Every stop | Every stop |

The Codex matcher `^(Bash|apply_patch)$` sends both its shell commands and its native
`apply_patch` file edits through `PreToolUse` and `PostToolUse`, so a patch is checked
before it lands, as described under [PreToolUse](#pretooluse).

### SessionStart

`SessionStart` records a baseline fingerprint for the session in
`formal/.lake/bluffproof-sessions.json` and replies `{}`. The file maps each session to its
own baseline. The key is the payload's `session_id`, `sessionId`, `conversation_id`,
`conversationId`, `thread_id` or `threadId`, the first one present, or `default` without
any. Concurrent `SessionStart` hooks take turns through the lock directory
`formal/.lake/bluffproof-sessions.lock`.

A session's baseline is written once, when the session is first seen. A later
`SessionStart` for the same session, with a `source` of `resume`, `compact`, `clear` or
`fork`, leaves it alone, and so does a second session starting next to it. Only a
`startup` event for that session refreshes the baseline, and only while a complete,
passing verification stamp matches the current files.

`SessionStart` also records the state of the protected files, described under
[Changes nobody approved](#changes-nobody-approved).

The `Stop` hook compares the project against the session's baseline, so an agent that
edits files and commits them during the session is still sent back to run `verify`, even
though the commit left nothing changed.

### PreToolUse

A file tool call names its target in `file_path`, `path`, `TargetFile`, `Path` or
`AbsolutePath`. A shell call carries `command` or `CommandLine`. A Codex `apply_patch` call
carries the patch text, in the native payload as `tool_name: "apply_patch"` with the patch
in `tool_input.command`, and its `*** Update File:`, `*** Add File:`, `*** Delete File:`
and `*** Move to:` lines name the targets. `PreToolUse` and `PostToolUse` read the native
payload the same way. The decision depends on the target.

| Target | File tool edit or `apply_patch` | Shell command |
|---|---|---|
| An existing `specs/*.feature.md`, `specs/*.feature` or `specs/corpus/*.jsonl` | Ask in Claude Code, force a prompt in Antigravity, deny in Codex | The same |
| An existing `spec.md` of a capability listed under [`[openspec]`](openspec.md), or its delta in a listed change | Ask, or deny in Codex | The same, and for `openspec archive` of a change that is not listed but touches a listed capability |
| A new `specs/*.feature.md` or `specs/*.feature` | Allow | Allow |
| A `formal/Specs/*.lean` file with generated markers | Deny when a generated block changes, allow `*** Delete File:` for an orphan with no matching feature in `specs/`, allow otherwise | Deny, except `rm`, `unlink`, `shred` and `git rm` on an orphan with no matching feature in `specs/` |
| `formal/Specs/OracleWire.lean` | Deny | Deny |
| `formal/Main.lean`, `formal/Specs.lean`, `formal/lakefile.toml`, while `specs/` holds a feature | Deny | Deny |
| A hook or stamp file, listed below | Deny | Deny |
| `git commit --no-verify`, `git commit -n`, `git -c core.hooksPath=<path> ...`, `git config core.hooksPath <path>` | | Deny |

These paths, relative to the project root (and any nested subdirectory copy of the five hook
files), count as hook or stamp files:

- `.agents/hooks/bluffproof-hook.sh`, `.agents/hooks.json`, `.claude/settings.json`,
  `.claude/settings.local.json` and `.codex/hooks.json`
- `target/debug/bluffproof` and `target/release/bluffproof`
- `formal/.lake/bluffproof-verified.json`, `formal/.lake/bluffproof-sessions.json`,
  `formal/.lake/bluffproof-sessions.lock` and `formal/.lake/bluffproof-session.json`, the
  single-session file of earlier releases
- everything in `formal/.lake/bluffproof-guard/`

They and the OracleWire module stay protected even when they do not exist yet, so an agent
cannot create its own hook settings, forge a stamp, or drop a binary where the wrapper
would run it. Protected paths match case-insensitively, so `.claude/Settings.local.json`
and `FORMAL/Specs/oraclewire.lean` are protected too, as they would be on a
case-insensitive volume. Antigravity gets `"decision": "force_ask"` for a feature edit, which prompts
you even when the action was approved with "Always Allow" earlier.

For a file tool edit of a Lean module, the hook applies `old_string` and `new_string` (or
`Target` and `Replacement`, or the full `content`) to the current file and compares every
`-- BEGIN GENERATED` to `-- END GENERATED` block before and after. An edit to `evaluate`
or a theorem passes. An edit to `SpecInput`, `evalWireJson` or a generated `example` is
denied, and so is a full rewrite that drops the markers.

A Codex `apply_patch` call gets the same check, whether Codex runs it natively or through
its shell. For each `*** Update File:` section on a module with markers, the hook replays
the `@@` hunks on the current file and compares the generated blocks. A clean edit to
`evaluate` or a proof passes. The patch is denied, with exit code 2, when a hunk changes a
generated block or does not apply, when it adds or moves such a module, when it deletes a module
that still has a matching feature in `specs/`, or when it updates the same module twice.

Any other shell write to a Lean module with markers is denied, because the hook cannot
simulate it. The agent edits the model with its file tool or `apply_patch` instead.

A shell command gets one of three answers:

- **Deny** when the hook proves the command writes or removes a protected file from the
  table above.
- **Ask** when the command does something the hook does not model and could reach a
  protected file. Claude Code asks you, Antigravity forces a prompt, and Codex denies, since
  it has no prompt.
- **Allow** otherwise.

A command could reach a protected file when it mentions one of `formal`, `specs`, `.lean`,
`.feature`, `OracleWire`, `lakefile`, `.agents`, `.claude`, `.codex`, `hooks` or
`settings`, in any case, or when it runs inside `formal/`, `specs/`, `.agents/`, `.claude/`
or `.codex/`. `bluffproof` and `target` count only in a variable assignment, as a
redirection target, or as an operand of a command that writes or runs something: after an
unresolved `eval "$X"`, `rm -rf target` and `./target/debug/bluffproof compile` ask, while
`grep bluffproof README.md` and `cargo build --target x86_64-apple-darwin` are allowed. So
`out=$(mktemp); cargo test > "$out"` is allowed, while
`f=formal/Specs/OracleWire.lean; rm "$f"` asks.

The check follows `cd`, `pushd` and the end of a `( ... )` subshell. A `cd` in a pipeline or
in the background changes nothing. Once the directory is unknown, a relative path that looks
protected, a glob or `.` asks. Absolute paths are still checked exactly. It expands `~`, `~+`,
`$PWD`, variables from the hook's own environment (`$VAR`, `${VAR:-fallback}` and
`${VAR-fallback}`), and globs with `*` and `?` in any path component, such as
`formal/*/OracleWire.lean`. A variable the command assigns itself, including `HOME`, is
unknown rather than read from the environment. A directory operand counts as a write to
every protected file below it only for a recursive program: `rm -r`, `mv` of the directory,
the `git` path commands and `chmod -R` (which asks rather than denies). A directory
destination of `cp`, `mv`, `install` or `ln` checks the file that lands in it, so
`cp /tmp/x formal/Specs/` is allowed. A recursive copy, `cp -r`, `cp -R`, `cp -a`, `ditto`,
`rsync -r` or `rsync -a`, or a `mv` of a directory, maps every file under the source onto
the destination. `cp -r /tmp/src/Specs formal/` is denied when
`/tmp/src/Specs/OracleWire.lean` exists, and `cp -R /tmp/overlay/. .` is denied when
`/tmp/overlay/.claude/settings.local.json` exists, even though the project has no such file
yet. A source ending in `/.` copies its contents into the destination itself. A source the
hook cannot resolve asks. So does a source that does not exist yet, as in
`git clone <url> /tmp/t && cp -R /tmp/t/. .`, when the destination holds a protected tree,
such as the project root, `formal/` or `.claude/`. A copy of a missing source into any
other directory is allowed.

Directory walks skip `node_modules`, `.git`, `.lake/build`, `.lake/packages` and the build
output under `target/debug` and `target/release`, and they skip directories outside the
project. An ancestor of the project, such as `..`, walks only the project. All walks in one
command share a budget of 20,000 entries, so `rm -rf node_modules dist` stays fast.

The hook reads the code in `bash -c`, `sh -c` and the other shells' `-c` strings, in
`eval` arguments and in `bash <<< '...'` like any other command, including nested ones, so
`bash -c 'rm formal/Specs/OracleWire.lean'` and `eval "cd formal/Specs; rm OracleWire.lean"`
are denied. Code it cannot read exactly asks when the command could reach a protected
file: `bash -c "$X"`, `bash -c 'rm "$1"' _ file`, an ANSI-C `$'...'` escape, a variable the
command assigns before the shell runs, or nesting deeper than the hook follows. A shell
that reads its script from a pipe or a process substitution, as in
`curl -fsSL <url> | sh`, `echo ls | bash /dev/stdin` or `bash <(curl <url>)`, always asks.

Heredoc bodies fed to a shell are checked as commands up to four levels deep, and a deeper
body is still read line by line. So are bodies fed to `docker`, `xargs`, or a function or
alias the command defines. An interpreter that reads its program from the heredoc, as in
`python3 - <<'EOF'`, `python3 /dev/stdin <<'EOF'`, `python3 <<'EOF'` or `node <<'EOF'`, has the body checked like
`python3 -c` code, so a write to a protected file is denied. When the interpreter runs a named
script, as in `python3 tool.py <<'EOF'`, the body is that script's input, and the command asks.
A body fed to `ssh` runs on another host, so it asks too. A body fed to `git` or to a program that only reads
it, such as `cat`, `grep` or `jq`, is data and never runs, so
`git commit -F - <<'EOF' ... EOF` is allowed whatever the message says. That holds inside a
substitution too, so `git commit -m "$(cat <<'EOF' ... EOF)"` and
`gh pr create --body "$(cat <<'EOF' ... EOF)"` are allowed. A body fed to any other program,
such as `mytool <<'EOF'`, never leads to a deny, but asks when it could reach a protected
file. An unquoted body is still checked for `$(...)`.

It reads these writes:

- `>`, `>>`, `>|`, `&>` and `<>` redirections, with or without a file descriptor number
- the destination of `cp`, `install` and `ln`, and the sources of `mv`
- every path argument of `tee`, `rm`, `unlink`, `shred`, `touch`, `truncate`, `sponge`,
  `chmod`, `chown` and `chgrp`
- in-place `sed -i`, `perl -pi`, `ruby -i` and `awk -i inplace`, `dd of=` and the files
  given to `ex`, `vi`, `vim` and other editors
- `curl -o`, `-D` and `-c`, and `wget -O`, `-o` and `-a`, including clusters such as
  `curl -sSo FILE` and attached values such as `-oFILE`
- the destination of `rsync`, its sources under `--remove-source-files`, and the files
  named by `--log-file`, `--write-batch` and `--only-write-batch`
- the archive `tar -c` writes, and the sources `tar --remove-files` deletes
- the files `patch` changes and its `-o` output
- the files `gzip`, `gunzip`, `pigz` and `unpigz` replace, and the files `trash` removes
- the paths of `git restore`, `git checkout`, `git checkout-index`, `git rm`, `git mv` and
  `git diff --output`, after `git -C`
- inline Python, Node, Ruby, Perl and awk scripts with a literal path in code that writes,
  renames or deletes files
- an `apply_patch` body run through the shell, checked like a native patch

A quoted option value, such as `'--output=formal/Specs/OracleWire.lean'` or
`"--log-file"=<path>`, is unquoted before the check, and so is `'-o<path>'`. A protected path
that these programs only read is allowed, as in `tar -cf /tmp/x.tar formal`.

Git subcommands that only read, or change the index, refs, objects or remotes, such as
`status`, `log`, `diff`, `add`, `commit`, `fetch`, `push`, `branch` and `tag`, are allowed.
`git checkout -b`, `git switch -c`, `git stash list`, `git reset` without `--hard` and
`git restore --staged` are allowed too, since they leave the working tree alone. A
subcommand that rewrites the whole tree asks when it runs on the project:
`pull`, `merge`, `rebase`, `cherry-pick`, `revert`, `checkout <branch>`, `switch <branch>`,
`reset --hard`, `stash`, `stash pop`, `clean`, `apply`, `am`, `read-tree -u`,
`submodule update` and `sparse-checkout`. `git worktree add` asks, and
`git worktree move` asks unless its destination is outside the project. Any other
subcommand, and a `-c`, `GIT_PAGER` or `GIT_EXTERNAL_DIFF` setting that runs a program,
asks.

These are not modelled, so they ask when the command could reach a protected file:

- `cd -`, `cd ~-`, `$OLDPWD`, `popd`, a `cd` with an unresolved or globbed target, a `cd`
  under `CDPATH`, and a `cd` inside `if`, a loop, `case`, a function body or after `||`.
  After `false && cd dir`, the directory is unknown once that list ends.
- `source` and `.` of a file, `env -S`, `xargs`, `parallel`, `find -delete` and
  `find -exec`
- a program named by an expansion, such as `$cmd file` or `{rm,file}`
- a write target with an unresolved variable or command substitution, a bracket or brace
  glob, an ANSI-C `$'...'` escape such as `\x57`, or a walk past the command's budget
- interpreter code that writes files without a literal path, such as a heredoc Python script,
  and `python3 -c`, `node -e` or `perl -e` code that names a protected file, even to read it
- `ln` to a protected file or tree
- `tar -x`, `unzip`, `cpio -i`, `7z x` and `jar xf` into the project, `patch -p1 < fix.diff`, where the diff names the files, and
  `rsync` from a remote host into the project. `tar -x` with `-P` or `--absolute-names`
  asks wherever it extracts, since the archive can name any absolute path.
- `curl -O`, `curl -J`, `curl --output-dir` and `wget` without `-O`, where the server or the
  URL names the file
- a program the hook does not know, such as `mytool formal`, with a protected file or a
  directory in `formal/`, `specs/`, `.agents/`, `.claude/` or `.codex/` among its arguments.
  Programs that only read, such as `cat`, `grep`, `ls`, `diff`, `lake` and `lean`, are
  exempt.

Reading a feature, such as `cat specs/01-rate-limit.feature.md`, is allowed, and so is
`bluffproof compile`.

### Allowing commands the hook cannot model

`unsure = "allow"` in the project's `.bluffproof.toml` turns every ask from the list above,
from inline shells and from pipes into a shell into an allow:

```toml
[hook]
unsure = "allow"
```

The default is `"ask"`. Proven writes to protected files are still denied, and edits to
existing features still ask. Any change to `.bluffproof.toml`, through a file tool or a
shell command, asks whatever the setting says, and so does an unmodelled command that names
the file, so the setting cannot approve its own change. A `.bluffproof.toml` that fails to
load keeps the hook asking. Codex turns an ask into a denial, so there the setting turns
those denials into allows.

### Approving feature edits for a session

`BLUFFPROOF_ALLOW_SPEC_EDIT=1` lets the agent edit existing features without a prompt, in
file tools and shell commands alike. The hook reads it only from its own environment,
which it inherits from the agent process, so you set it in the shell that starts the agent:

```bash
export BLUFFPROOF_ALLOW_SPEC_EDIT=1
claude
```

Setting the variable inside an agent's command, as a prefix or with `export`, has no
effect, because the agent could write that itself. The variable applies to features only.
Generated Lean, `OracleWire.lean` and the hook and stamp files stay protected. Unset it
once the spec change is done.

### Replies

Each agent reads the decision in its own format.

| Agent | Allow | Ask | Deny |
|---|---|---|---|
| Claude Code | `{}` | `{"hookSpecificOutput":{"hookEventName":"PreToolUse","permissionDecision":"ask","permissionDecisionReason":"<reason>"}}` | The same with `"deny"` |
| Codex | `{}` | | Exit code 2, with the reason on stderr |
| Antigravity | `{"decision":"allow"}` | `{"decision":"force_ask","reason":"<reason>"}` | `{"decision":"deny","reason":"<reason>"}` |

The reasons tell the agent what to do instead:

| Target | Reason |
|---|---|
| A feature | ``Update the feature with human approval, then run `bluffproof compile`.`` |
| A generated block | ``Edit the feature and run `bluffproof compile` to update generated Lean. Edit the model and proofs outside the generated regions.`` |
| `OracleWire.lean` | `Keep the shared OracleWire module intact.` |
| A formal entrypoint | `Keep generated formal entrypoints intact; run 'bluffproof compile' instead.` |
| A hook or stamp file | `Keep the Bluffproof lifecycle hook installed.` |
| A git hook bypass | `Keep the Bluffproof lifecycle hook installed and enabled.` |

### PostToolUse

After a Claude Code edit or shell command, or a Codex shell command or `apply_patch` call, the hook adds a
next step to the agent's context:

| Edited | Added context |
|---|---|
| A `specs/*.feature.md` or `specs/*.feature` file | `Updated feature spec. Run 'bluffproof compile' to sync formal/Specs/ before proving or verifying.` |
| A `formal/Specs/*.lean` file, `OracleWire.lean` included | `Updated Lean spec. Run 'bluffproof verify --proof-only' to verify the proofs. While you work on one spec, add '--spec <Name>' to check it alone.` |
| A formal entrypoint while `specs/` holds a feature | `Keep generated formal entrypoints intact; run 'bluffproof compile' instead.` |

Antigravity always gets `{}`, which leaves the tool output as it was.

### Changes nobody approved

`PreToolUse` reads a command before it runs. It cannot see what `python3 fix.py`, `sh fix.sh`,
`make`, `just`, `npm run`, `find -exec sed` or `git apply` will write, and it allows most of
them. So `PostToolUse` and `Stop` look at the files themselves. They compare these with the
session's record in `formal/.lake/bluffproof-guard/`:

- every existing feature in `specs/`, for a change, a deletion or a rename
- the saved failing inputs in `specs/corpus/*.jsonl`, for a deleted file or a line that is gone.
  A failed `verify` adds lines, so new ones are accepted.
- every verified [OpenSpec](openspec.md) spec, for a change or a deletion. Archiving a listed
  change is accepted when the verified requirements stay the same.
- `.bluffproof.toml`, for those and for its creation
- the Bluffproof entries and `disableAllHooks` in the four hook settings files, and the hook
  wrapper. Other settings, such as saved permissions, may change.

Generated Lean is not compared, because `verify` checks it against the features.

An edit you approved in the prompt counts as approved, in every open session of the project.
So does every feature edit under `BLUFFPROOF_ALLOW_SPEC_EDIT=1`, a new feature, a file that is
back to its approved content, and hook files that match what `bluffproof agents` writes.
Approving a prompt that says Bluffproof cannot tell which files a command changes does not
approve a feature edit.

For any other change, `PostToolUse` tells the agent once to show you the diff, and `Stop` sends
the agent back once with the same request. Claude Code and Codex also get a `systemMessage`
for you, which names the files. Codex and Antigravity differ as they do for `verify`: exit code
2, and `"decision":"continue"`. A file that keeps changing while the agent continues is
reported and does not block a second time.

The hook cannot tell your own edit, or a `git checkout`, `git pull` or `git merge`, from the
agent's. Such a change is raised once too, and the message tells the agent to carry on when it
was yours.

When the session's record is missing or damaged, the hook says so to the agent and to you, and
starts a new one from the current files. Earlier changes are then unchecked, so review
`git diff`. The `Stop` hook sends the agent back for this when the session's baseline shows
that there was a record. Records that no session wrote for 30 days are deleted. When `formal`,
`formal/.lake` or the record directory is a symbolic link, the hook writes and deletes nothing
there and warns on stderr. Replace the link with a real directory.

### Stop

The hook first raises [changes nobody approved](#changes-nobody-approved). Then it lets the
agent stop when one of these holds:

- The agent is already continuing because of an earlier block. Claude Code and Codex
  send `stop_hook_active: true`. Antigravity sends `continuationActive: true` or a
  `terminationReason` other than `NO_TOOL_CALL`. This guard stops a block loop.
- `formal/.lake/bluffproof-verified.json` holds a complete stamp whose fingerprint matches
  the current inputs. When the project has parity suites, the stamp must also come from a
  run with suites, `"mode": "require_suites"`.
- The inputs are byte for byte the files of the current commit, with no new file beside them
  that Git does not ignore, and they still match the session's `SessionStart` baseline. A session without a baseline passes this check only while the
  hook wrapper is not installed. With `.agents/hooks/bluffproof-hook.sh` in place, such a
  session can stop only on a matching stamp. The hook reads the files itself instead of
  running `git status`, which can start programs that the repository configures. So a file that Git
  changes on checkout, with Git LFS, a filter or CRLF conversion, counts as changed, and such a
  project needs one `verify` per session.

Otherwise it sends the agent back with the reason
``Run `bluffproof verify --require-suites` before stopping.``, or `--proof-only` in place
of `--require-suites` when the project has no parity suite. The loop guard lets the next
stop through whatever the result, so the hook is a reminder to verify, not a lock.

The hook runs on every event, also in a repository you have just cloned, so it looks at no more than
200,000 files and directories and reads no more than 2 GiB. Above that it cannot tell whether the
files are verified, and the reason says so. Put generated data in a directory the
[stamp skips](#the-verification-stamp), such as `target/`.

| Agent | Stop allowed | Stop blocked |
|---|---|---|
| Claude Code | `{}` | `{"decision":"block","reason":"<reason>"}` |
| Codex | `{}` | Exit code 2, with the reason on stderr |
| Antigravity | `{"decision":"stop"}` | `{"decision":"continue","reason":"<reason>"}` |

### The verification stamp

A passing `bluffproof verify` writes `formal/.lake/bluffproof-verified.json`:

```json
{"complete":true,"fingerprint":"fnv128:2d804cc90fe768db02bd52a5f7c1f33a","mode":"require_suites","schema_version":1,"timestamp":1796392060,"verifier":{"rules":6,"version":"0.1.0"}}
```

`mode` is `require_suites` when suites ran and `proof_only` when the project has none.
`--proof-only` writes no stamp while the project has parity suites. A passing run narrowed
by `--spec`, `--suite` or `--config` treats the stamp in two ways:

- When the file already holds a complete stamp whose fingerprint matches the current
  files, the narrowed run leaves it as it is, so the Stop hook still accepts it.
- Otherwise it writes a stamp with `"complete": false`, which does not satisfy the Stop
  hook.

A run whose Oracle Parity used `BLUFFPROOF_ORACLE_BIN` or `LEAN_ORACLE_BIN` writes a
complete stamp only when the override binary has the same bytes as the oracle the run
built. Otherwise its stamp has `"complete": false`.

`verify` opens the stamp file before it renders the result. When the stamp cannot be
written, for example because `formal/.lake/bluffproof-verified.json` is a directory, the
run fails with `Failed stage: Stamp` rather than reporting `PASSED`.

The fingerprint walks the whole project root, so helper scripts at the root and flat
Python packages count as much as `src/`. It also walks two kinds of path outside the root
that `.bluffproof.toml` names: the `cwd` of every suite, and the program in `command[0]`
when it is a path rather than a bare name such as `cargo`. With `--config <path>`, it reads
that file instead of `.bluffproof.toml`, resolves the suite paths from its directory, and
hashes the file itself when it lies outside the root. For every file it hashes the relative
path, the content and, on Unix, the three execute bits (`mode & 0o111`), so `chmod +x`, or
a change from `0755` to `0655`, counts as an edit. For a symbolic link it hashes the link target as written and, when that
resolves to a file, the content and mode of the file it points to, so a link that leaves
the project still counts. The content of a linked directory counts too. Each directory is walked
once, at its own path when it is in the project, however many links lead to it. A link to a place outside
the project with more than 5,000 files and directories or 128 MiB, such as a data set, counts only
with its target as written, and so do further links once those before them led to 50,000 files.
`verify` names each of these links in a warning: after a change behind one, run `verify` again
yourself.

When a run will write a stamp, `verify` fingerprints the project before its first stage
and again after the last one.
Before that first fingerprint, it writes an empty `formal/lake-manifest.json` when the file
is missing and `formal/lakefile.toml` requires no packages, so that a first run does not
see the manifest that Lake would create as a changed input. The report files named by
`--output`, `--json-output` and `--github-output` are left out of the before and after
comparison, so writing them inside the project does not fail the run. With a package
`buildDir` outside `formal/.lake`, the files Lake writes there are left out too, since every
Lake build rewrites them: module outputs whose `.lean` source exists, their trace and hash
records, and the executables and libraries the lakefile declares. Any other file there, such
as a data file a suite reads, stays an input, even when it is named like a Lake output. A
`buildDir` that holds Lake sources fails the run with
``the package buildDir `<dir>` holds Lake sources, so verification cannot tell build outputs from source edits. Point buildDir at a directory without sources.``
The stamp records the fingerprint taken after the reports were written.

The walk skips:

- any file or directory named `.lake`, `target`, `.git`, `.jj`, `__pycache__`,
  `.pytest_cache`, `.hypothesis`, `node_modules`, `.venv`, `.elan`, `.claude`, `.codex`,
  `.agents`, `README.md`, `CONTRIBUTING.md`, `AGENTS.md`, `CLAUDE.md`, `GEMINI.md` or
  `LICENSE`, at any depth
- `docs/` at the project root

Any later edit to an input makes the stamp stale, and so does an upgrade of Bluffproof that
changes what verification checks, since the stamp records the verifier that wrote it. When an
input changes while `verify` runs, the run fails with
``verification inputs changed during verification. Run `bluffproof verify` again.``, followed
by `Changed:` and up to five of the changed files.

`formal/.lake/` is Lake's build directory, so the stamp, the session baselines and their
lock stay out of version control whenever `.lake/` is ignored.

## Prompts

The rules and the skill carry the workflow, so a prompt names the feature, the files and
the finish line.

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

These commands fail when a feature changed without a compile or when someone edited the
managed agent files by hand:

```bash
bluffproof compile --check
bluffproof agents --check
bluffproof verify --require-suites
```

[examples/bdd-rate-limit](../../examples/bdd-rate-limit) runs exactly these, and commits
every file that `compile` and `agents` write.
