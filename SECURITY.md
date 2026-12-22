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

## Documented limits

These are how Bluffproof works, not vulnerabilities.
[What is proven and what is tested](docs/explanation/how-it-works.md#what-is-proven-and-what-is-tested)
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
