# Spec 25: Bounded LRU Cache

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

A bounded Least Recently Used (LRU) cache stores key-value pairs up to a fixed entry capacity while keeping entries ordered from most recently used (MRU) to least recently used (LRU). Cache hits and updates promote the accessed key to the MRU position, while fresh insertions at full capacity evict the LRU tail before placing the new entry at the MRU head.

## Wire Contract

All numeric fields are unsigned safe integers in `0 .. 9007199254740991` (`2^53 - 1`), and all JSON object keys use `camelCase`:

- `CacheOpKind`: `"get" | "put"`
- `CacheOp`: `{ "kind": CacheOpKind, "key": uint, "value": uint }`
- `CacheEntry`: `{ "key": uint, "value": uint }`
- `StepOutcome`: `"hit" | "miss" | "inserted" | "updated" | "evicted" | "ignored"`
- `CacheStep`: `{ "kind": CacheOpKind, "key": uint, "outcome": StepOutcome, "foundValue": uint | null, "evictedKey": uint | null, "orderKeys": uint[] }`
- `SpecInput`: `{ "capacity": uint, "ops": CacheOp[] }`
- `SpecOutput`: `{ "capacity": uint, "entries": CacheEntry[], "orderKeys": uint[], "steps": CacheStep[], "hitCount": uint, "missCount": uint, "evictionCount": uint }`

## Rules

- **Rule 1 (Empty initialization and capacity bound):** Evaluation starts with an empty entry list `[]`, where index `0` is the MRU head and the final index is the LRU tail. Across every step and in `SpecOutput`, `entries.length <= capacity` and all keys in `entries` are pairwise distinct.
- **Rule 2 (Get hit promotion and miss preservation):** On `"get"`, if `op.key` exists in `entries` with stored value `v`, move `{ key: op.key, value: v }` to index `0` (preserving `v` and ignoring `op.value`) and emit `outcome = "hit"` with `foundValue = v` and `evictedKey = null`. If `op.key` is absent, leave `entries` unchanged and emit `outcome = "miss"` with `foundValue = null` and `evictedKey = null`.
- **Rule 3 (Zero-capacity put guard):** On `"put"`, when `capacity == 0`, leave `entries` unchanged (`[]`) and emit `outcome = "ignored"` with `foundValue = null` and `evictedKey = null`.
- **Rule 4 (Put update without eviction):** On `"put"` with `capacity > 0`, if `op.key` is already in `entries`, replace its stored value with `op.value` and move `{ key: op.key, value: op.value }` to index `0`. This emits `outcome = "updated"` with `foundValue = null` and `evictedKey = null`.
- **Rule 5 (Put insert and LRU tail eviction):** On `"put"` with `capacity > 0` for an absent `op.key`, if `entries.length < capacity`, prepend `{ key: op.key, value: op.value }` at index `0` and emit `outcome = "inserted"` (`evictedKey = null`). When `entries.length == capacity`, drop the final LRU entry `(evictedKey = tail.key)` and prepend `{ key: op.key, value: op.value }` at index `0`. This emits `outcome = "evicted"`.
- **Rule 6 (Order projection and counters):** `orderKeys` on every `CacheStep` and on `SpecOutput` lists `[e.key for e in entries]` in exact MRU-to-LRU order. For every input, `steps.length == ops.length`, `hitCount + missCount` equals the number of `"get"` operations, and `evictionCount` equals the number of `"evicted"` steps.

## Acceptance Scenarios

### Scenario 1: Promotion on get, eviction of LRU key, and update without eviction

- **Given** `capacity = 2` and `ops`:
  1. `{ kind: "put", key: 1, value: 10 }`
  2. `{ kind: "put", key: 2, value: 20 }`
  3. `{ kind: "get", key: 1, value: 999 }`
  4. `{ kind: "put", key: 3, value: 30 }`
  5. `{ kind: "get", key: 2, value: 0 }`
  6. `{ kind: "put", key: 1, value: 99 }`
  7. `{ kind: "get", key: 1, value: 0 }`
- **Then** step 1 yields `[1]`, step 2 yields `[2, 1]`, step 3 hits key `1` returning `foundValue = 10` and reordering to `[1, 2]`, step 4 evicts LRU key `2` (`outcome = "evicted"`, `evictedKey = 2`, `orderKeys = [3, 1]`), step 5 misses key `2`, step 6 updates key `1` to `99` (`[1, 3]`), and step 7 hits key `1` returning `99`. Final counts are `hitCount = 2`, `missCount = 1`, and `evictionCount = 1`.

### Scenario 2: Zero capacity ignores puts and misses all gets

- **Given** `capacity = 0` and `ops`:
  1. `{ kind: "put", key: 7, value: 42 }`
  2. `{ kind: "get", key: 7, value: 0 }`
- **Then** step 1 emits `outcome = "ignored"` with `orderKeys = []`, step 2 emits `outcome = "miss"` with `foundValue = null`, and `entries = []`, `hitCount = 0`, `missCount = 1`, and `evictionCount = 0`.

### Scenario 3: Large safe-integer capacity and value zero retention

- **Given** `capacity = 9007199254740991` and `ops`:
  1. `{ kind: "put", key: 42, value: 0 }`
  2. `{ kind: "get", key: 42, value: 5 }`
- **Then** step 1 inserts `{ key: 42, value: 0 }`, step 2 hits returning `foundValue = 0` (not `null`), and `evictionCount = 0`.
