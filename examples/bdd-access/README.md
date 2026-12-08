# Access

The [Gherkin feature](specs/01-access.feature.md), written as Cucumber Markdown, decides whether a caller may proceed. `mode` is `off`, `read`, or `write`, and `confirmed` is a boolean. That is six possible inputs.

Read is allowed. Off is refused. Write is allowed only when the caller confirmed it.

The [Lean model](formal/Specs/Access.lean) proves both rules. The [Rust parity test](tests/01_access_oracle.rs) compares every input with the Lean oracle, then replays the four scenario rows. A passing `verify` reports 10 suite-reported comparisons.

From this directory, with Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```
