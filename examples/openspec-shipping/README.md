# Shipping quote

The [OpenSpec capability](openspec/specs/shipping/quote/spec.md) `shipping/quote` prices a parcel from its weight and destination. There is no `specs/` directory: [`.bluffproof.toml`](.bluffproof.toml) lists the capability, and `bluffproof compile` reads it where OpenSpec keeps it.

Each requirement is a rule with its own theorem in the [Lean model](formal/Specs/ShippingQuote.lean), and each scenario is a checked example. The [Rust parity test](tests/shipping_quote_oracle.rs) compares the production function with the Lean oracle.

From this directory, with Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```

`npx @fission-ai/openspec@2.4.2 validate --all --strict` checks the spec's format.
