# Spec 26: Bounded LFU Cache with LRU Tie-Breaking

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Contract:** Strict JSON with unsigned safe integers (`0 .. 9007199254740991`)

## Context

A Least-Frequently-Used (LFU) cache retains hot keys up to a fixed entry capacity while evicting the least-used item when full. When multiple cached entries share the minimum access frequency, Least-Recently-Used (LRU) ordering via a monotonic sequence counter selects the oldest entry deterministically across Lean 4, Rust, TypeScript, and Python.

## Wire Contract

All numeric wire values are canonical unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`), and all JSON object keys use `camelCase`:

- `OpKind`: `"get" | "put"`
- `CacheOp`: `{ "kind": OpKind, "key": uint, "value": uint }`
- `CacheEntry`: `{ "key": uint, "value": uint, "freq": uint, "seq": uint }`
- `OpOutcome`: `"hit" | "missed" | "updated" | "inserted" | "evictedAndInserted" | "ignored"`
- `StepResult`: `{ "kind": OpKind, "key": uint, "outcome": OpOutcome, "foundValue": uint | null, "evictedKey": uint | null, "cacheLen": uint }`
- `SpecInput`: `{ "capacity": uint, "ops": CacheOp[] }`
- `SpecOutput`: `{ "finalEntries": CacheEntry[], "finalLen": uint, "steps": StepResult[], "hitCount": uint, "missCount": uint, "evictionCount": uint }`

## Rules

- **Rule 1 (Initial state):** Cache evaluation starts with an empty entry list (`entries = []`) and sequence counter `seq = 0`.
- **Rule 2 (Get lookup and hit promotion):** On `"get"`, an absent `key` emits `outcome = "missed"` with `foundValue = null` and `evictedKey = null` while leaving state unchanged. When `key` is present with entry `e`, `seq` advances to `seq + 1`. That entry updates in place to `freq = e.freq + 1` and `seq = nextSeq`, emitting `outcome = "hit"` with `foundValue = e.value`.
- **Rule 3 (Zero-capacity put):** When `capacity == 0`, any `"put"` leaves `entries` and `seq` unchanged. It emits `outcome = "ignored"` with `foundValue = null` and `evictedKey = null`.
- **Rule 4 (Put update on existing key):** On `"put"` when `capacity > 0` and `key` exists in `entries`, `seq` advances to `seq + 1`. That entry updates in place to `value = op.value` with `freq = e.freq + 1` and `seq = nextSeq`, emitting `outcome = "updated"`.
- **Rule 5 (Fresh put and min-freq/LRU eviction):** On `"put"` when `capacity > 0` and `key` is absent, `seq` advances to `seq + 1` and creates `{ key, value, freq: 1, seq: nextSeq }`. If `entries.length < capacity`, the new entry appends to `entries` with `outcome = "inserted"`. Otherwise, the unique victim minimizing `(e.freq, e.seq)` is removed while keeping the relative order of the remaining entries. The new entry then appends to `entries` with `outcome = "evictedAndInserted"` and `evictedKey = victim.key`.
- **Rule 6 (Capacity, uniqueness, and trace accounting):** Every reachable state preserves `entries.length <= capacity`, pairwise distinct entry keys, and pairwise distinct positive `seq` counters. Output `steps` keeps input `ops` order and `finalLen == finalEntries.length`. Counter `hitCount` counts `"hit"` steps, `missCount` counts `"missed"` steps, and `evictionCount` counts `"evictedAndInserted"` steps.

## Acceptance Scenarios

### Scenario 1: Frequency promotion, LRU tie-breaking, and in-place put update

- **Given** `capacity = 2` and `ops`:
  1. `{ kind: "put", key: 1, value: 10 }`
  2. `{ kind: "put", key: 2, value: 20 }`
  3. `{ kind: "get", key: 1, value: 0 }`
  4. `{ kind: "put", key: 3, value: 30 }`
  5. `{ kind: "get", key: 2, value: 0 }`
  6. `{ kind: "put", key: 3, value: 35 }`
  7. `{ kind: "put", key: 4, value: 40 }`
- **Then**:
  - Step 3 hits key `1` (`foundValue = 10`), raising key `1` to `freq = 2, seq = 3`.
  - Step 4 evicts key `2` (`freq = 1, seq = 2 < freq = 2, seq = 3`) and inserts key `3` (`freq = 1, seq = 4`).
  - Step 5 misses key `2`.
  - Step 6 updates key `3` to `value = 35, freq = 2, seq = 5`.
  - Step 7 breaks the `freq = 2` tie between key `1` (`seq = 3`) and key `3` (`seq = 5`), evicting key `1`.
  - Final output has `hitCount = 1`, `missCount = 1`, `evictionCount = 2`, and `finalEntries = [{ key: 3, value: 35, freq: 2, seq: 5 }, { key: 4, value: 40, freq: 1, seq: 6 }]`.

### Scenario 2: Zero-capacity cache

- **Given** `capacity = 0` and `ops = [{ kind: "put", key: 7, value: 99 }, { kind: "get", key: 7, value: 0 }]`.
- **Then** step 1 returns `"ignored"`, step 2 returns `"missed"`, and `finalLen = 0`.
