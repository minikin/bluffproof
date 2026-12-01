# Spec 26: Bounded LFU Cache with LRU Tie-Breaking

**Status:** Implemented
**Module:** `formal/Specs/LfuCache.lean`, `src/specs/lfu_cache.rs`, `ts/specs/lfuCache.ts`, `py/bluffproof_specs/specs/lfu_cache.py`.

## Context

An LFU cache tracks access count (`freq`) per entry alongside a monotonic `seq` counter incremented on every cache hit, update, or insertion. When a fresh insertion occurs at full capacity, eviction removes the unique entry minimizing `(freq, seq)` rather than relying on insertion list order.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `OpKind`: `"get" | "put"`
- `CacheOp`: `{ "kind": OpKind, "key": uint, "value": uint }`
- `CacheEntry`: `{ "key": uint, "value": uint, "freq": uint, "seq": uint }`
- `OpOutcome`: `"hit" | "missed" | "updated" | "inserted" | "evictedAndInserted" | "ignored"`
- `StepResult`: `{ "kind": OpKind, "key": uint, "outcome": OpOutcome, "foundValue": uint | null, "evictedKey": uint | null, "cacheLen": uint }`
- `SpecInput`: `{ "capacity": uint, "ops": CacheOp[] }`
- `SpecOutput`: `{ "finalEntries": CacheEntry[], "finalLen": uint, "steps": StepResult[], "hitCount": uint, "missCount": uint, "evictionCount": uint }`

## Rules

- **Rule 1 (Initial state):** Start with `entries = []` and `seq = 0`.
- **Rule 2 (Get):** Absent keys leave state unchanged and emit `"missed"` (`foundValue = null`, `evictedKey = null`). Present keys advance `seq = seq + 1`, update the matching entry in place with `freq = e.freq + 1` and `seq`, and emit `"hit"` (`foundValue = e.value`).
- **Rule 3 (Zero capacity put):** If `capacity == 0`, `"put"` leaves `entries` and `seq` unchanged and emits `"ignored"` (`foundValue = null`, `evictedKey = null`).
- **Rule 4 (Put update):** When `capacity > 0` and `key` exists, set `seq = seq + 1` and update the entry in place to `value = op.value` and `freq = e.freq + 1`. Emit `"updated"`.
- **Rule 5 (Put insert and eviction):** When `capacity > 0` and `key` is absent, advance `seq = seq + 1` and form `{ key, value, freq: 1, seq }`. If `entries.length < capacity`, append and emit `"inserted"`. Otherwise drop the entry with minimum `(e.freq, e.seq)` keeping the remaining relative order, append the new entry, and emit `"evictedAndInserted"` with `evictedKey = victim.key`.
- **Rule 6 (Invariants and counts):** Every state preserves `entries.length <= capacity`, unique keys, and unique positive `seq` values. `steps.length == ops.length`, `finalLen == finalEntries.length`, and `hitCount`, `missCount`, and `evictionCount` count `"hit"`, `"missed"`, and `"evictedAndInserted"` outcomes.

## Acceptance tests

### Scenario: Frequency promotion and LRU tie-break among equal frequencies

```text
Given capacity = 2
When  evaluating put(1, 10), put(2, 20), get(1, 0), put(3, 30), get(2, 0), put(3, 35), put(4, 40)
Then  step 3 promotes key 1 to freq = 2, seq = 3 (foundValue = 10)
And   step 4 evicts key 2 (freq = 1, seq = 2) and inserts key 3 (freq = 1, seq = 4)
And   step 5 misses key 2
And   step 6 sets key 3 to value = 35, freq = 2, seq = 5
And   step 7 breaks the freq = 2 tie against key 1 (seq = 3 < 5) and evicts key 1
And   hitCount = 1, missCount = 1, evictionCount = 2
And   finalEntries = [{ key: 3, value: 35, freq: 2, seq: 5 }, { key: 4, value: 40, freq: 1, seq: 6 }]
```

### Scenario: Zero capacity rejects writes

```text
Given capacity = 0
When  evaluating put(7, 99), get(7, 0)
Then  step 1 returns "ignored", step 2 returns "missed", finalLen = 0
```
