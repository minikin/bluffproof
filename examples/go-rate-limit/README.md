# Fixed-window rate limit in Go

The same [Gherkin feature](specs/01-rate-limit.feature.md) and [Lean model](formal/Specs/RateLimit.lean) as in [bdd-rate-limit](../bdd-rate-limit/README.md), with the production code in Go: [ratelimit.go](ratelimit/ratelimit.go).

The Go test has two files in [tests/01_rate_limit_oracle](tests/01_rate_limit_oracle). `bluffproof compile` generates `bluffproof_test.go`. `adapter_test.go` calls the production function. During `bluffproof verify`, the test receives more than 3,000 requests and returns what the Go code decided for each. Bluffproof compares the answers with the model.

From this directory, with Go 1.21 or later, Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```

To see it catch a mistake, change `cost > left` to `cost >= left` in `ratelimit.go` and run `verify` again.
