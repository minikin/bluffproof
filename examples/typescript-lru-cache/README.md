# TypeScript LRU Session Cache Example

This standalone example compares `evaluateSessionCache` in `src/sessionCache.ts` against a Lean 4 specification in `formal/Specs/LruSessionCache.lean`. Both implement bounded MRU-to-LRU cache behavior for `set`, `get`, `peek`, and `delete` over unsigned integers up to `9007199254740991`.

## Files

| Path | Purpose |
|---|---|
| `specs/01-lru-session-cache.md` | Behavioral spec, wire contract, theorems, and acceptance scenarios. |
| `formal/Specs/LruSessionCache.lean` | Lean 4 model, wire validator, three `example` checks, and four theorems. |
| `formal/Specs/LruSessionCacheCheck.lean` | `#print axioms` check for all four proven theorems. |
| `formal/Specs/OracleWire.lean` | Shared JSON key and safe integer validation helpers. |
| `formal/Main.lean` | NDJSON stdin and stdout loop dispatching `lru-session-cache`. |
| `src/sessionCache.ts` | TypeScript wrapper calling `LRUCache` from `lru-cache`. |
| `tests/lru_oracle.test.ts` | Vitest suite running 1,000 `fast-check` traces and three fixed edge traces against the compiled oracle. |

## Verification

Install JavaScript dependencies, check TypeScript types, and run the full Lean plus Vitest verification:

```sh
npm install
npm run typecheck
bluffproof verify --require-suites
```

`bluffproof verify` builds `formal/.lake/build/bin/bluffproof-oracle` and runs `vitest run` against it. To run Vitest alone with `npm test`, build the oracle first with `lake build` in `formal/`. `bluffproof toolchain --local` installs the pinned Lean toolchain.

`tests/lru_oracle.test.ts` spawns one persistent oracle process from `BLUFFPROOF_ORACLE_BIN` or `formal/.lake/build/bin/bluffproof-oracle`, sends `{"spec":"lru-session-cache","input":...}` lines over stdin, and closes stdin in `afterAll`. It holds three tests:

- 1,000 `fast-check` traces with capacities 1 to 6 and 0 to 25 operations over keys 0 to 7 and values 0 to 1000.
- Three fixed traces covering eviction, `get` promotion against `peek`, and `delete`.
- Capacity zero: the oracle returns an `error` object and the TypeScript wrapper throws `RangeError`.
