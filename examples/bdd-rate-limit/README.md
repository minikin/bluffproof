# Fixed-window rate limit

The [Gherkin feature](specs/01-rate-limit.feature.md), written as Cucumber Markdown, defines when a request consumes tokens from a fixed window. The caller supplies the limit, previous usage, and request cost. A rejected request leaves the available capacity intact.

The [Lean model](formal/Specs/RateLimit.lean) proves three rules about the decision and remaining capacity. The [Rust parity test](tests/01_rate_limit_oracle.rs) runs the production function against one Lean oracle process. It replays the feature scenarios, checks malformed inputs, and compares 1,000 generated requests.

From this directory, with Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof agents --check
bluffproof verify --require-suites
```
