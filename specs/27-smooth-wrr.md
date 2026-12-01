# Spec 27: Nginx Smooth Weighted Round-Robin Scheduler

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Contract:** Strict JSON with unsigned safe integers (`0 .. 9007199254740991`)

## Context

Nginx Smooth Weighted Round-Robin (SWRR) distributes requests across weighted backend nodes without bursts. Rather than emitting all selections for a heavy node consecutively, SWRR maintains per-node dynamic `currentWeight` values initialized to `0`, advances every node by its static weight on each selection, picks the maximum (breaking ties by lowest node index), and subtracts `totalWeight` from the winner. Every implementation must preserve the zero-sum `currentWeight` invariant and handle arbitrary safe-integer weights without 53-bit overflow.

## Wire Contract

All wire numbers are canonical unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`), and all JSON object keys use `camelCase`. Because `currentWeight` values can become negative after subtracting `totalWeight` and sums across multiple nodes can exceed `2^53 - 1`, implementations track exact signed weights in `Int` (Lean), `i128` (Rust), `BigInt` (TypeScript), or `int` (Python) and serialize them as `SignedWeight`:

- `NodeWeight`: `{ "nodeId": uint, "weight": uint }`
- `RouteRequest`: `{ "requestId": uint }`
- `ConfigStatus`: `"valid" | "emptyNodes" | "zeroWeight"`
- `WeightSign`: `"nonNegative" | "negative"`
- `SignedWeight`: `{ "sign": WeightSign, "magnitudeCapped": uint, "overflowed": bool }`
- `WrrStep`: `{ "requestId": uint, "selectedIndex": uint, "selectedNodeId": uint, "currentWeights": SignedWeight[] }`
- `SpecInput`: `{ "nodes": NodeWeight[], "requests": RouteRequest[] }`
- `SpecOutput`: `{ "status": ConfigStatus, "totalWeightCapped": uint, "totalWeightOverflowed": bool, "selectedNodeIds": uint[], "finalWeights": SignedWeight[], "steps": WrrStep[], "zeroSumInvariant": bool }`

## Rules

- **Rule 1 (Configuration validation):** If `nodes` is empty, return `status = "emptyNodes"` with `totalWeightCapped = 0` and `totalWeightOverflowed = false`. Set `selectedNodeIds`, `finalWeights`, and `steps` to empty arrays and set `zeroSumInvariant = true`. If `nodes` is non-empty and any node has `weight == 0`, return `status = "zeroWeight"` with the same empty outputs.
- **Rule 2 (Initial state and total weight):** When `nodes` is non-empty and all weights are positive, `status = "valid"` and `totalWeight` equals the exact sum of `node.weight` across `nodes`. Report `totalWeightCapped = min(totalWeight, 9007199254740991)` and `totalWeightOverflowed = (totalWeight > 9007199254740991)`. Initialize `currentWeights` to one `0` per node.
- **Rule 3 (Per-request Smooth WRR step):** For each request in order, add `node.weight` to each `currentWeights[i]`. Pick the index `best` maximizing the updated weight, breaking ties in favor of the lowest index `0 .. nodes.length - 1`. Subtract `totalWeight` from `currentWeights[best]` and record `selectedIndex = best`, `selectedNodeId = nodes[best].nodeId`, and the post-step `SignedWeight` vector.
- **Rule 4 (Signed weight encoding):** A signed integer `v` encodes to `sign = "negative"` if `v < 0` and `"nonNegative"` otherwise, with `magnitudeCapped = min(|v|, 9007199254740991)` and `overflowed = (|v| > 9007199254740991)`. Zero always encodes with `sign = "nonNegative"` and `magnitudeCapped = 0`.
- **Rule 5 (Zero-sum invariant):** Starting from all zeros (`sum = 0`), adding `totalWeight` across all nodes and subtracting `totalWeight` once preserves `sum(currentWeights) == 0` at every step and in `finalWeights`.
- **Rule 6 (Trace accounting):** When `status == "valid"`, `steps` and `selectedNodeIds` each match `requests.length` while `finalWeights` matches `nodes.length`. Every emitted step satisfies `selectedIndex < nodes.length`.

## Acceptance Scenarios

### Scenario 1: Classic Nginx `[5, 1, 1]` smooth cycle

- **Given** `nodes = [{ nodeId: 10, weight: 5 }, { nodeId: 20, weight: 1 }, { nodeId: 30, weight: 1 }]` and `requests = [{ requestId: 1 }, { requestId: 2 }, { requestId: 3 }, { requestId: 4 }, { requestId: 5 }, { requestId: 6 }, { requestId: 7 }]`.
- **Then**:
  - `status = "valid"` and `totalWeightCapped = 7`.
  - Step 3 ties `[1, 3, 3]` and selects index `1` (`nodeId = 20`) by lowest-index tie-breaking.
  - `selectedNodeIds = [10, 10, 20, 10, 30, 10, 10]`.
  - `finalWeights` returns to three `{ sign: "nonNegative", magnitudeCapped: 0, overflowed: false }` entries with `zeroSumInvariant = true`.

### Scenario 2: Empty nodes and zero-weight rejection

- **Given** `nodes = [{ nodeId: 1, weight: 3 }, { nodeId: 2, weight: 0 }]` and `requests = [{ requestId: 1 }]`.
- **Then** `status = "zeroWeight"`, `steps = []`, `selectedNodeIds = []`, and `zeroSumInvariant = true`.
