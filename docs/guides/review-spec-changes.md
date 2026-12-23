# Review spec changes

`bluffproof verify` checks the code against the specs it finds. It passes when someone deletes
a rule and removes its theorem, because nothing is left to disagree. So a passing check says
little about a pull request until a person has looked at what the specs lost.

`bluffproof diff` lists that. It compares the specs, theorem statements and settings with the
point where the branch started:

```bash
bluffproof diff --base origin/main
```

For a branch that changed the free shipping limit of the [tutorial](../getting-started.md) from
100 to 200, it prints:

```text
Spec diff: 1 possible weakening, 0 other changes, 1 addition
Compared the working tree with 5b9ac260dc1d, the merge base with HEAD.

Possible weakenings
- Removed rule Orders of at least 100 ship free in specs/01-shipping.feature.md

Additions
- Added rule Orders of at least 200 ship free in specs/01-shipping.feature.md

This compares text and flags changes for a human to review. It does not judge what a change means.
Theorem statements are compared as text.
```

A renamed rule shows up as one removed and one added. The tool cannot tell a correction from a
weakening. You can.

## What to look for

1. **Possible weakenings.** For each one, ask who decided it. Removed rules and scenarios,
   changed theorem statements, removed suites and loosened settings are all here.
2. **Other changes.** A theorem keeps its text when a definition it uses changes, and can then
   state something weaker. Read changed definitions in `formal/`.
3. **The parity test.** `diff` does not read test files. Check that the `evaluate` adapter still
   calls the production code and changes nothing on the way.
4. **The workflow file.** Someone who can edit it can remove the check.

## In CI

On pull requests, the [GitHub Action](github-action.md#spec-diff) puts the same list at the top
of the job summary and, when there is a possible weakening, in a comment. Set
`fail-on-weakening: "true"` to block such a pull request until someone with the right to merge
past a failed check accepts it.

In another CI system, run this, with enough Git history to find the merge base:

```bash
bluffproof diff --base origin/main --fail-on-weakening
```

[Command line](../reference/cli.md#diff) lists what is compared and how each change is classed.

## Hold a branch to an approved commit

`diff` lists changes for a person to judge. When a coding agent must not touch the specs, proofs
or parity tests at all, compare them with the commit you approved:

```bash
bluffproof check-approved --commit <full-hash>
```

It exits 15 when a protected file differs by a single byte, test files included.
[Coding agents in a pipeline](agent-pipelines.md) shows the whole sequence.
