# Spec 29: Consistent Hash Ring Lookup

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Consistent hashing places virtual nodes (vnodes) on an ordered ring so keys map deterministically to replica owners with minimal churn when nodes join or leave. Given a ring of vnodes `{ hash, nodeId }`, a lookup key hash, and a replication factor `R`, the lookup starts at the first vnode with `hash >= keyHash` (wrapping to index `0` if `keyHash` exceeds all vnode hashes) and walks clockwise around the ring to collect up to `R` distinct physical `nodeId` values.

## Wire Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Field names use `camelCase` in JSON:

- `VNode`: `{ "hash": uint, "nodeId": uint }`
- `SpecInput`: `{ "vnodes": VNode[], "keyHash": uint, "replicationFactor": uint }`
- `SpecOutput`: `{ "replicas": uint[], "distinctNodeCount": uint, "returnedCount": uint, "startIndex": uint, "wrappedStart": bool }`

## Rules

- **Rule 1 (Canonical ring order):** Before lookup, `vnodes` is stably sorted by `hash` ascending. Already-sorted input rings keep their exact vnode order, including tie order when multiple vnodes share a hash.
- **Rule 2 (Clockwise start index with wrap-around):** When the ring is empty, `startIndex = 0` and `wrappedStart = false`. When the ring is non-empty, `startIndex` is the smallest index `i` with `keyHash <= ring[i].hash`, or `0` with `wrappedStart = true` when `keyHash` exceeds every vnode hash on the ring.
- **Rule 3 (Clockwise walk and replica deduplication):** Starting at `startIndex` and wrapping from the end of the sorted ring back to index `0`, each visited vnode appends `v.nodeId` to `replicas` only if `v.nodeId` has not appeared earlier in `replicas` and `replicas.length < replicationFactor`.
- **Rule 4 (Distinct node bound):** Every entry in `replicas` is unique and originates from `vnodes`. Output `returnedCount` equals `replicas.length` and `min(replicationFactor, distinctNodeCount)`.
- **Rule 5 (Empty and zero-factor boundaries):** If `vnodes` is empty or `replicationFactor == 0`, `replicas` is `[]` and `returnedCount = 0`.
- **Rule 6 (Distinct node count bound):** `distinctNodeCount <= vnodes.length`, and whenever `vnodes` is non-empty, `startIndex < vnodes.length`.

## Acceptance Scenarios

### Scenario 1: Multi-vnode lookup with duplicate node skip and wrap-around

- **Given** `vnodes = [{ hash: 10, nodeId: 2 }, { hash: 25, nodeId: 1 }, { hash: 40, nodeId: 2 }, { hash: 70, nodeId: 3 }]`, `keyHash = 30`, and `replicationFactor = 3`:
- **Then** `startIndex = 2` (`hash = 40`, `nodeId = 2`), walking clockwise visits `(40, 2)`, `(70, 3)`, wraps to `(10, 2)` (already selected), and selects `(25, 1)`, yielding `replicas = [2, 3, 1]`, `distinctNodeCount = 3`, `returnedCount = 3`, and `wrappedStart = false`.

### Scenario 2: Key hash past the highest vnode wraps start to index zero

- **Given** `vnodes = [{ hash: 5, nodeId: 10 }, { hash: 15, nodeId: 10 }, { hash: 30, nodeId: 20 }]`, `keyHash = 99`, and `replicationFactor = 5`:
- **Then** `startIndex = 0`, `wrappedStart = true`, `distinctNodeCount = 2`, `replicas = [10, 20]`, and `returnedCount = 2`.

### Scenario 3: Empty ring and zero replication factor

- **Given** `vnodes = []`, `keyHash = 42`, and `replicationFactor = 3`:
- **Then** `replicas = []`, `distinctNodeCount = 0`, `returnedCount = 0`, `startIndex = 0`, and `wrappedStart = false`.

### Scenario 4: Zero replication factor on a populated ring with safe-integer max hash

- **Given** `vnodes = [{ hash: 100, nodeId: 7 }, { hash: 9007199254740991, nodeId: 9 }]`, `keyHash = 9007199254740991`, and `replicationFactor = 0`:
- **Then** `startIndex = 1`, `wrappedStart = false`, `distinctNodeCount = 2`, `replicas = []`, and `returnedCount = 0`.
