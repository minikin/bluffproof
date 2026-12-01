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
| `tests/lru_oracle.test.ts` | Vitest suite running 1,000 `fast-check` traces against the compiled oracle. |

## Verification

Install JavaScript dependencies, check TypeScript types, and run the full Lean plus Vitest verification:

```sh
npm install
npm run typecheck
npm test
bluffproof verify --require-suites
```

`tests/lru_oracle.test.ts` spawns one persistent oracle process from `BLUFFPROOF_ORACLE_BIN` or `formal/.lake/build/bin/bluffproof-oracle`, sends `{"spec":"lru-session-cache","input":...}` lines over stdin, and closes stdin in `afterAll`. The property test covers capacities 1 to 6 with traces of 0 to 25 operations across keys 0 to 7 and values 0 to 1000, and a separate test checks that capacity zero returns an `error` object from the oracle and throws `RangeError` in TypeScript.
