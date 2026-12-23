# Install

`bluffproof` is one executable. It also needs Lean 4 for the proofs, and your project's own
test runner for the parity suites. In CI, the [GitHub Action](guides/github-action.md)
installs both the CLI and Lean.

With the CLI installed as [the next section](#the-cli) describes, three commands from your
project root take a TypeScript project from nothing to a checked setup:

```bash
bluffproof init 01-clamp --bdd --lang ts    # a .feature.md, its Lean module, agent files
bluffproof toolchain --local                # elan and the pinned Lean, into .elan/
bluffproof doctor                           # last line is Ready. or Not ready: <reason>
```

Use `--lang python` or `--lang rust` for those projects. [Getting started](getting-started.md)
continues from here.

## The CLI

**Pre-built binary.** `cargo-binstall` downloads the release archive for your platform:

```bash
cargo binstall bluffproof
```

**From source**, with Rust 1.88 or later:

```bash
cargo install --locked bluffproof
cargo install --locked --git https://github.com/minikin/bluffproof --tag v0.1.0 bluffproof
```

**Release archive**, which needs no Rust toolchain. Each `v*` release carries archives for
four Unix targets and a `SHA256SUMS` file.

| Target | Archive |
|---|---|
| Linux x86_64 (glibc) | `bluffproof-<tag>-x86_64-unknown-linux-gnu.tar.gz` |
| Linux aarch64 (glibc) | `bluffproof-<tag>-aarch64-unknown-linux-gnu.tar.gz` |
| macOS Intel | `bluffproof-<tag>-x86_64-apple-darwin.tar.gz` |
| macOS Apple Silicon | `bluffproof-<tag>-aarch64-apple-darwin.tar.gz` |

On Windows, run Bluffproof inside WSL2 using the Linux target. Native Windows shells are
not supported.

Releases newer than 0.1.0 also carry a build provenance attestation for each archive. With
the [GitHub CLI](https://cli.github.com), check that the release workflow of this
repository built the file you downloaded:

```bash
gh attestation verify <archive>.tar.gz --repo minikin/bluffproof \
  --signer-workflow minikin/bluffproof/.github/workflows/release.yml
```

`SHA256SUMS` comes from the same place as the archive, so it detects a damaged download,
not a replaced one. The attestation is signed separately.

For release `v0.1.0`, this picks the target from `uname`, downloads its archive and
`SHA256SUMS`, checks the archive against its line in `SHA256SUMS` with `sha256sum` or
`shasum`, unpacks the `bluffproof` binary and runs it. On any other OS or CPU, the chain
stops before the download. Each
command runs only after the previous one succeeded, so a failed download stops the chain
before stale files from an earlier attempt can be checked:

```bash
tag=v0.1.0
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) target=x86_64-unknown-linux-gnu ;;
  Linux-aarch64 | Linux-arm64) target=aarch64-unknown-linux-gnu ;;
  Darwin-x86_64) target=x86_64-apple-darwin ;;
  Darwin-arm64) target=aarch64-apple-darwin ;;
  *) target= ;;
esac
if command -v sha256sum >/dev/null; then check() { sha256sum -c -; }; else check() { shasum -a 256 -c -; }; fi
archive="bluffproof-$tag-$target.tar.gz"
base="https://github.com/minikin/bluffproof/releases/download/$tag"
[ -n "$target" ] \
  && curl --proto '=https' --tlsv1.2 -fsSLO "$base/$archive" \
  && curl --proto '=https' --tlsv1.2 -fsSLO "$base/SHA256SUMS" \
  && hash=$(awk -v f="$archive" '{ h = substr($0, 1, 64); s = substr($0, 65, 2) } length(h) == 64 && h !~ /[^0-9a-fA-F]/ && (s == "  " || s == " *") && substr($0, 67) == f { print h; n++ } END { exit (n == 1 ? 0 : 1) }' SHA256SUMS) \
  && printf '%s  %s\n' "$hash" "$archive" | check \
  && mkdir -p ~/.local/bin \
  && tar xzf "$archive" -C ~/.local/bin bluffproof \
  && "$HOME/.local/bin/bluffproof" --version
```

When a bare `bluffproof` is not found afterwards, add `~/.local/bin` to `PATH` in your shell profile:

```bash
export PATH="$HOME/.local/bin:$PATH"
```

**An unreleased commit of `main`.** Pin the commit, so that every machine and CI run gets
the same CLI:

```bash
cargo install --locked --git https://github.com/minikin/bluffproof --rev <commit> bluffproof
```

Inside a checkout, `just install-cli` or `mise run install-cli` builds the CLI from the
working tree. In CI, pin the Action to the same `<commit>` and pass that CLI through its
`binary` input, as [GitHub Action](guides/github-action.md) shows.

## Lean 4

Run this from your project root once `formal/lean-toolchain` exists. `bluffproof init`
creates it, pinned to `leanprover/lean4:v4.36.0`.

```bash
bluffproof toolchain --local
```

`--local` installs elan and the pinned toolchain into `.elan/` in the project root, which
`verify` and `doctor` find without any `PATH` change. Add `.elan/` to `.gitignore`.
Whoever can change the project can also change a toolchain in it, so `verify` prints a warning with
its path. Where that matters, install Lean outside the project and use `verify --fresh`.
Never commit `.elan/`: `toolchain --local`, `doctor` and `verify` refuse one that Git tracks,
because it would come with a clone or a pull request and could accept any proof. `toolchain
--local` also refuses a `.elan` that is a symbolic link, and one that already exists in a directory
without a Git repository, where nothing shows who put it there.
Without `--local`, the toolchain goes into `$ELAN_HOME`, or `~/.elan` when that is unset.
When elan is not installed yet, `toolchain` downloads a pinned elan release with `curl`,
checks its SHA-256 with `sha256sum` or `shasum`, and only then runs it. It does this on
Linux and macOS, x86_64 and arm64. Elsewhere, install elan yourself first.

The command is idempotent. A second run in a Git repository prints
`leanprover/lean4:v4.36.0 is already installed.`

To share one elan cache across worktrees or CI jobs, set `BLUFFPROOF_ELAN_HOME`
to the same absolute path in each job or shell:

```bash
export BLUFFPROOF_ELAN_HOME="$HOME/.cache/bluffproof/elan"
bluffproof toolchain --local
bluffproof verify --require-suites
```

`toolchain --local`, `verify` and `doctor` use this location ahead of the checkout's
`.elan/`. The GitHub Action also uses this location when the job sets the variable.
Install the toolchain before starting parallel worktrees. Each project uses its own
`formal/lean-toolchain` pin.

## Test runners

`verify` runs your tests with the tools you already use. Without a `.bluffproof.toml`, it
picks one suite per manifest at the project root.

| Manifest | Command | Used when |
|---|---|---|
| `Cargo.toml` | `cargo test --locked --workspace` | Always |
| `package.json` | `./node_modules/.bin/vitest run` | vitest is installed in `node_modules/.bin` or declared in `package.json`, or the fallback below does not apply |
| `package.json` | `node --test tests/<name>.oracle.test.ts` for every generated TypeScript test | vitest is neither installed nor declared, and at least one `tests/*.oracle.test.ts` file exists |
| `pyproject.toml` | `pytest`, from `.venv/bin` or `PATH` | `.venv/bin/pytest` exists, or the fallback below does not apply |
| `pyproject.toml` | `python3 -m unittest discover -s tests -p test_*_oracle.py` | `.venv/bin/pytest` is absent, `specs/` holds a `.feature.md` or `.feature` file, and at least one `tests/*_oracle.py` file exists |

When vitest is declared in `package.json` but `npm ci` has not run, `verify` and `doctor`
report `./node_modules/.bin/vitest` as missing and tell you to run `npm ci`. The fallbacks let
the parity tests that `bluffproof compile` generates run without extra packages. A
TypeScript test under `node --test` needs a Node.js release that strips TypeScript types by
default. The generated Rust test needs only `cargo`. When `proptest`, `fast-check`,
`hypothesis` or vitest becomes a dependency, the next `bluffproof compile` switches the
generated test to it.

Hand-written property tests use the usual runners. Install them as you normally would.

| Suite | Needs | Guide |
|---|---|---|
| TypeScript | `npm ci`, so that `./node_modules/.bin/vitest` exists, with `fast-check` installed | [TypeScript](guides/typescript.md) |
| Python | `pytest` and `hypothesis` on `PATH` or in `.venv/bin` at the project root | [Python](guides/python.md) |
| Rust | `cargo`, and `proptest` and `serde_json` as dev-dependencies | [Rust](guides/rust.md) |

A virtual environment in `.venv/` works without activation. It is used for the test suites only:
`elan`, `lean` and `lake` never come from a virtual environment.

```bash
uv venv .venv
uv pip install --python .venv/bin/python pytest hypothesis
```

## Coding agent hooks

`bluffproof init` and `bluffproof compile` install rules, a skill and lifecycle hooks for
Claude Code, Codex and Antigravity, unless you pass `--no-agents`. To install or refresh
them on their own, and to check them in CI:

```bash
bluffproof agents
bluffproof agents --check
```

The hooks call `.agents/hooks/bluffproof-hook.sh`, which runs `$BLUFFPROOF_BIN`, else
`bluffproof` from `PATH`. It probes each with `hook --help` and falls through past a
missing binary or a release without the `hook` subcommand. It never runs a build from your
project's `target/` directory. Only inside Bluffproof's own Cargo workspace, which has
`crates/bluffproof/Cargo.toml`, does it try `target/release/bluffproof` and then
`target/debug/bluffproof` between those two. Without a usable binary the hooks allow
everything, so install the CLI on every machine where an agent works on the project.
[Coding agents](guides/agents.md#how-a-hook-runs) covers the lookup and what the hooks do.

## Check the setup

```bash
bluffproof doctor
```

`doctor` reports Lean, Lake, the pinned toolchain, `.bluffproof.toml`, the oracle build and
each suite it would run. It exits 0 when everything is ready. See
[Command line](reference/cli.md#doctor) for each line.
