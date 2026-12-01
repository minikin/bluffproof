# Spec 25: Bounded LRU Cache

**Status:** Implemented
**Module:** `formal/Specs/LruCache.lean`, `src/specs/lru_cache.rs`, `ts/specs/lruCache.ts`, `py/bluffproof_specs/specs/lru_cache.py`.

## Context

A bounded LRU cache maintains key-value entries in MRU-to-LRU order (head index `0` to tail). Cache hits and puts promote keys to index `0`, full-capacity fresh inserts evict the tail before prepending, and `capacity == 0` ignores writes without modifying `entries`.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `CacheOpKind`: `"get" | "put"`
- `CacheOp`: `{ "kind": CacheOpKind, "key": uint, "value": uint }`
- `CacheEntry`: `{ "key": uint, "value": uint }`
- `StepOutcome`: `"hit" | "miss" | "inserted" | "updated" | "evicted" | "ignored"`
- `CacheStep`: `{ "kind": CacheOpKind, "key": uint, "outcome": StepOutcome, "foundValue": uint | null, "evictedKey": uint | null, "orderKeys": uint[] }`
- `SpecInput`: `{ "capacity": uint, "ops": CacheOp[] }`
- `SpecOutput`: `{ "capacity": uint, "entries": CacheEntry[], "orderKeys": uint[], "steps": CacheStep[], "hitCount": uint, "missCount": uint, "evictionCount": uint }`

## Rules

- **Rule 1 (Capacity and uniqueness):** Start with `entries = []`. Every step maintains `entries.length <= capacity` and unique keys ordered MRU at `0` to LRU at the end.
- **Rule 2 (Get):** If `op.key` matches stored `v`, move `{ key: op.key, value: v }` to index `0` ignoring `op.value` and emit `"hit"` with `foundValue = v` and `evictedKey = null`. Otherwise keep `entries` intact and emit `"miss"` with `foundValue = null` and `evictedKey = null`.
- **Rule 3 (Zero capacity put):** If `capacity == 0`, `"put"` leaves `entries = []` and emits `"ignored"` with `foundValue = null` and `evictedKey = null`.
- **Rule 4 (Put update):** On `"put"` with `capacity > 0` and an existing key, update the stored value to `op.value`. Move `{ key: op.key, value: op.value }` to index `0` and emit `"updated"` (`foundValue = null`, `evictedKey = null`).
- **Rule 5 (Put insert and eviction):** On `"put"` with `capacity > 0` for a new key: if `entries.length < capacity`, prepend at index `0` and emit `"inserted"` (`evictedKey = null`). If `entries.length == capacity`, drop the LRU tail (`evictedKey = tail.key`), prepend the new entry at index `0`, and emit `"evicted"`.
- **Rule 6 (Trace and counts):** `orderKeys` lists keys from `entries` in MRU-to-LRU order, `steps.length == ops.length`, `hitCount + missCount` equals total `"get"` ops, and `evictionCount` counts `"evicted"` outcomes.

## Acceptance tests

### Scenario: Get promotion, LRU eviction, and update without eviction

```text
Given capacity = 2
When  evaluating put(1, 10), put(2, 20), get(1, 999), put(3, 30), get(2, 0), put(1, 99), get(1, 0)
Then  step 3 hits key 1 -> foundValue = 10, orderKeys = [1, 2]
And   step 4 evicts key 2 -> outcome = "evicted", evictedKey = 2, orderKeys = [3, 1]
And   step 5 misses key 2
And   step 6 updates key 1 to 99 -> orderKeys = [1, 3]
And   step 7 hits key 1 returning 99
And   hitCount = 2, missCount = 1, evictionCount = 1
```

### Scenario: Zero capacity ignores puts

```text
Given capacity = 0
When  evaluating put(7, 42) then get(7, 0)
Then  step 1 emits "ignored" and step 2 emits "miss" (foundValue = null)
And   entries = [], hitCount = 0, missCount = 1, evictionCount = 0
```

### Scenario: Value zero distinguished from cache miss

```text
Given capacity = 9007199254740991
When  evaluating put(42, 0) then get(42, 5)
Then  step 1 inserts (42, 0)
And   step 2 emits "hit" with foundValue = 0 (not null), evictionCount = 0
```
