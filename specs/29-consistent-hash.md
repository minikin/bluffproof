# Spec 29: Consistent Hash Ring Lookup

**Status:** Implemented
**Module:** `formal/Specs/ConsistentHash.lean`, `src/specs/consistent_hash.rs`, `ts/specs/consistentHash.ts`, `py/bluffproof_specs/specs/consistent_hash.py`.

## Context

Consistent hashing distributes replicas clockwise around an ordered ring of virtual nodes (`vnodes`). Starting from the first ring entry with `hash >= keyHash` (wrapping to index `0` past the end), lookup skips physical nodes already chosen so up to `replicationFactor` distinct `nodeId` owners are returned.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `VNode`: `{ "hash": uint, "nodeId": uint }`
- `SpecInput`: `{ "vnodes": VNode[], "keyHash": uint, "replicationFactor": uint }`
- `SpecOutput`: `{ "replicas": uint[], "distinctNodeCount": uint, "returnedCount": uint, "startIndex": uint, "wrappedStart": bool }`

## Rules

- **Rule 1 (Ring order):** Sort `vnodes` stably by ascending `hash`, keeping input tie order when two vnodes share a hash.
- **Rule 2 (Start index and wrap):** When `vnodes` is empty, `startIndex = 0` and `wrappedStart = false`. Otherwise `startIndex` is the smallest `i` with `keyHash <= ring[i].hash`, or `0` with `wrappedStart = true` when `keyHash` exceeds all vnode hashes.
- **Rule 3 (Clockwise deduplication):** Walking from `startIndex` and wrapping from `ring.length - 1` back to `0`, append `v.nodeId` to `replicas` when not already collected and `replicas.length < replicationFactor`.
- **Rule 4 (Bounds):** Every entry in `replicas` is unique and drawn from `vnodes`. `returnedCount == replicas.length == min(replicationFactor, distinctNodeCount)`, `distinctNodeCount <= vnodes.length`, and empty `vnodes` or `replicationFactor == 0` yields `replicas = []` and `returnedCount = 0`.

## Acceptance tests

### Scenario: Clockwise walk with duplicate vnode skip and wrap-around

```text
Given vnodes = [{ hash: 10, nodeId: 2 }, { hash: 25, nodeId: 1 }, { hash: 40, nodeId: 2 }, { hash: 70, nodeId: 3 }]
And   keyHash = 30, replicationFactor = 3
Then  startIndex = 2, wrappedStart = false, distinctNodeCount = 3
And   replicas = [2, 3, 1], returnedCount = 3
```

### Scenario: Key hash above max vnode wraps to index zero

```text
Given vnodes = [{ hash: 5, nodeId: 10 }, { hash: 15, nodeId: 10 }, { hash: 30, nodeId: 20 }]
And   keyHash = 99, replicationFactor = 5
Then  startIndex = 0, wrappedStart = true, distinctNodeCount = 2
And   replicas = [10, 20], returnedCount = 2
```

### Scenario: Empty ring

```text
Given vnodes = [], keyHash = 42, replicationFactor = 3
Then  replicas = [], distinctNodeCount = 0, returnedCount = 0, startIndex = 0, wrappedStart = false
```

### Scenario: Zero replication factor with safe-integer max hash

```text
Given vnodes = [{ hash: 100, nodeId: 7 }, { hash: 9007199254740991, nodeId: 9 }]
And   keyHash = 9007199254740991, replicationFactor = 0
Then  startIndex = 1, wrappedStart = false, distinctNodeCount = 2, replicas = [], returnedCount = 0
```
