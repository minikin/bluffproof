# API token

The [Gherkin feature](specs/01-access.feature.md), written as Cucumber Markdown, decides whether a signed-in user is issued an API token. `scope` is `read`, `write`, or `admin`, and `confirmed` is whether they confirmed the dialog. That is six possible requests.

A read token is issued with no extra step. A write token is issued only after they confirm. The page never issues an admin token.

The [Lean model](formal/Specs/Access.lean) proves both rules. The [Rust parity test](tests/01_access_oracle.rs) compares every request with the Lean oracle, then replays the four scenario rows. A passing `verify` reports 10 suite-reported comparisons.

From this directory, with Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```
