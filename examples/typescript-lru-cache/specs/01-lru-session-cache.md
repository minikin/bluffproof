# Spec: LruSessionCache

**Status:** Verified
**Module:** `formal/Specs/LruSessionCache.lean`.

## Context

Bounded session caches evict the least recently used entry when an insert exceeds capacity. `Specs.LruSessionCache` models the cache as an MRU-first `List CacheEntry` in Lean 4, and `evaluateSessionCache` in `src/sessionCache.ts` wraps `LRUCache` from `lru-cache`. Both reject `capacity` zero because `LRUCache` requires `max` at least 1.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, camel-case keys, exact object keys checked by `evalWireJson` and `Specs.OracleWire`.

- Envelope: `{"spec": "lru-session-cache", "input": SpecInput}` (`"01-lru-session-cache"` also routes to `evalWireJson` in `formal/Main.lean`)
- `OpKind`: `"set" | "get" | "peek" | "delete"`
- `CacheOp`: `{"kind": OpKind, "key": uint, "value": uint}`
- `CacheEntry`: `{"key": uint, "value": uint}`
- `StepResult`: `{"found": uint | null, "deleted": bool}`
- `SpecInput`: `{"capacity": uint, "ops": CacheOp[]}`
- `SpecOutput`: `{"steps": StepResult[], "entries": CacheEntry[]}`

## Rules

- **Rule 1 (`capacity` bounds):** `evalWireJson` and `evaluateSessionCache` reject `capacity` zero and any integer outside `0 .. 9007199254740991`.
- **Rule 2 (`set`):** `set` places `{ key, value }` at the head of the list, drops any existing entry for that key with `eraseKey`, takes at most `capacity` elements, and returns `{ found: null, deleted: false }`.
- **Rule 3 (`get`):** `get` looks up the key with `findEntry`. On a hit with `v`, it moves `{ key, value: v }` to the head of the list and returns `{ found: v, deleted: false }`. On a miss, the list stays unchanged and it returns `{ found: null, deleted: false }`.
- **Rule 4 (`peek`):** `peek` keeps the list unchanged and returns `{ found: v, deleted: false }` on a hit or `{ found: null, deleted: false }` on a miss.
- **Rule 5 (`delete`):** `delete` removes the entry with `eraseKey` and returns `{ found: null, deleted: true }` when present, or leaves the list unchanged and returns `{ found: null, deleted: false }` when absent.
- **Rule 6 (Length bound):** Every trace starting from an empty cache ends with `entries.length <= capacity` ordered from MRU to LRU.

## Proofs

`formal/Specs/LruSessionCache.lean` proves four theorems without `sorry` and checks three concrete `example` traces at build time via `decide`:

- `set_length_le_cap`: a single `set` step never leaves more than `capacity` entries.
- `peek_preserves_entries`: `peek` leaves the entry list equal to the prior list.
- `set_then_get_hit`: for `0 < cap`, `set` immediately followed by `get` on the same key returns `{ found := some v, deleted := false }`.
- `trace_length_le_cap`: `evaluate` preserves the `capacity` bound across any sequence of operations.

`formal/Specs/LruSessionCacheCheck.lean` runs `#print axioms` on all four theorems.

## Acceptance tests

### Scenario: Eviction drops the least recently used entry

```text
Given capacity = 2
When  running [set(1, 10), set(2, 20), set(3, 30)]
Then  entries = [{key: 3, value: 30}, {key: 2, value: 20}]
```

### Scenario: Get promotes while peek keeps order

```text
Given capacity = 2
When  running [set(1, 10), set(2, 20), peek(1, 0), get(1, 0), set(3, 30)]
Then  steps[2] = {found: 10, deleted: false}
And   steps[3] = {found: 10, deleted: false}
And   entries = [{key: 3, value: 30}, {key: 1, value: 10}]
```

### Scenario: Delete removes an existing entry once

```text
Given capacity = 2
When  running [set(1, 10), set(2, 20), delete(1, 0), delete(1, 0), get(1, 0)]
Then  steps[2] = {found: null, deleted: true}
And   steps[3] = {found: null, deleted: false}
And   steps[4] = {found: null, deleted: false}
And   entries = [{key: 2, value: 20}]
```

### Scenario: Zero capacity returns an error

```text
Given capacity = 0 and ops = []
When  calling the oracle or evaluateSessionCache
Then  the oracle returns {"error": "capacity must be at least 1"}
And   evaluateSessionCache throws RangeError
```
