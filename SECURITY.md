# Security

## Report a problem privately

Use GitHub's private vulnerability reporting: open the repository's
[Security tab](https://github.com/minikin/bluffproof/security) and choose
**Report a vulnerability**. Please do not open a public issue or pull request for a
verification bypass before it is fixed.

Include the `bluffproof --version` output or the commit, the operating system, the smallest
project that shows the problem, the command you ran and what it printed.

Fixes go into the next release. Only the latest release is supported.

## What counts as a verification bypass

A bypass is any way to make Bluffproof report success for something it says it checks.
For example:

- `bluffproof verify` exits 0 although a rule's theorem is not proved by the kernel with
  only the allowed axioms, or the oracle it compares against is not built from the proved
  model.
- Oracle Parity passes although a comparison it counts did not happen, or the implementation
  and the oracle answered a compared input differently.
- A stale or planted file, an environment variable or a configuration file makes a failing
  project pass without that being visible in the report.
- The CLI, the GitHub Action or a release runs or publishes a download that was not checked
  against what it was pinned to.

- A command listed below as safe on untrusted code runs a program from the repository, or reads
  or changes files outside it in a way the list does not name.

## Commands on code you have not reviewed

A pull request or a fresh clone can hold anything, also links, Git settings and programs named
like tools.

| Command | On untrusted code |
|---|---|
| `diff`, `check-approved`, `plan` | Safe. They read files and Git objects and run only `git`, without the hooks, filters and monitors a repository can configure. |
| `compile`, `init`, `agents`, also with `--check` | Safe. They run no program of the project and write only inside it. A symbolic link between the project root and a file they write is an error. |
| `doctor` | Safe. It runs `elan`, `lean` and `lake` from outside the project, and only looks at those inside it. It looks for the programs of the suites and does not run them. |
| `toolchain` | Safe. It refuses an elan directory in the project that Git tracks or that is a link, so every elan it runs passed the checksum or was yours before. |
| `hook` | Safe. It runs `git` like `plan`, keeps its records in `formal/.lake/` and never follows a link to write or delete there. It reads a limited number of files. |
| `prove` | **Runs the project's code** with your permissions, as `verify` does: it builds Lean modules and evaluates the model. It runs no test suite. |
| `verify` | **Runs the project's code** with your permissions: it builds the Lean project and runs the test suites. Use a container or a CI runner without secrets for code you do not trust. |

Two things to know:

- The agent files that `agents` installs start `bluffproof hook` through a script in the
  repository. Say no when your agent asks whether you trust a repository you have not
  reviewed. The table is about the `bluffproof` program, not about a script someone changed.
- `verify` refuses a Lean toolchain in the project that Git tracks, because its author could make
  it accept any proof. One that `toolchain --local` installed and Git ignores is used, with a
  warning. `verify --fresh` uses none from the project.

The table is about what Git checks out. An archive that brings its own `.git` directory can
pretend that files in it are yours, so clone the project instead, or remove that directory and
`.elan/`.

A link above the project root, such as `/tmp` on macOS, is fine: only the way from the root to a
file counts.

## Documented limits

These are how Bluffproof works, not vulnerabilities.
[Trust boundary](docs/explanation/trust-boundary.md)
has the full list.

- Your implementation is tested, not proven. A difference on an input that was never
  generated is not found.
- A theorem proves what it states. A person has to review the specs and theorem statements.
- Lean, `leanchecker`, the oracle's JSON decoding, your test assertions and your `evaluate`
  adapter are trusted.
- `verify` is not a sandbox. Building the Lean project and running the suites executes the
  project's code with your permissions, and code that sets out to forge a result from
  inside that run can do so. Do not run it on a project you would not run the tests of.
- In CI, whoever can change the workflow can remove the check, and whatever can write the
  Actions cache of a branch can change later builds on it. See
  [Caching](docs/guides/github-action.md#caching).

If you are not sure which side a finding is on, report it privately.
