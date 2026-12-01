# Spec 27: Nginx Smooth Weighted Round-Robin Scheduler

**Status:** Implemented
**Module:** `formal/Specs/SmoothWrr.lean`, `src/specs/smooth_wrr.rs`, `ts/specs/smoothWrr.ts`, `py/bluffproof_specs/specs/smooth_wrr.py`.

## Context

Nginx Smooth Weighted Round-Robin avoids bursty scheduling by maintaining dynamic signed weights (`currentWeights`) initialized to zero: each step adds static weights across all nodes, selects the highest current weight (ties broken by lowest index), and subtracts `totalWeight` from the winner. Dynamic weights go negative after selection and node weight sums can exceed `2^53 - 1`, so signed arbitrary-precision internal weights are required.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Internal signed weights use `Int` (Lean), `i128` (Rust), `BigInt` (TypeScript), or Python `int`, mapped into `SignedWeight`.

- `NodeWeight`: `{ "nodeId": uint, "weight": uint }`
- `RouteRequest`: `{ "requestId": uint }`
- `ConfigStatus`: `"valid" | "emptyNodes" | "zeroWeight"`
- `WeightSign`: `"nonNegative" | "negative"`
- `SignedWeight`: `{ "sign": WeightSign, "magnitudeCapped": uint, "overflowed": bool }`
- `WrrStep`: `{ "requestId": uint, "selectedIndex": uint, "selectedNodeId": uint, "currentWeights": SignedWeight[] }`
- `SpecInput`: `{ "nodes": NodeWeight[], "requests": RouteRequest[] }`
- `SpecOutput`: `{ "status": ConfigStatus, "totalWeightCapped": uint, "totalWeightOverflowed": bool, "selectedNodeIds": uint[], "finalWeights": SignedWeight[], "steps": WrrStep[], "zeroSumInvariant": bool }`

## Rules

- **Rule 1 (Config check):** Empty `nodes` returns `status = "emptyNodes"` with `totalWeightCapped = 0`, `totalWeightOverflowed = false`, empty `selectedNodeIds`/`finalWeights`/`steps`, and `zeroSumInvariant = true`. Any `node.weight == 0` returns `status = "zeroWeight"` with the same empty outputs.
- **Rule 2 (Total weight and zero init):** When all weights are positive, `status = "valid"` and `totalWeight = sum(node.weight)`. Report `totalWeightCapped = min(totalWeight, 9007199254740991)` and `totalWeightOverflowed = (totalWeight > 9007199254740991)`, and set `currentWeights` to all zeros.
- **Rule 3 (Smooth WRR step):** For each request, add `node.weight` to each `currentWeights[i]` and pick the lowest index `best` with maximum `currentWeights[best]`. Subtract `totalWeight` from `currentWeights[best]`, recording `selectedIndex = best`, `selectedNodeId = nodes[best].nodeId`, and signed `currentWeights`.
- **Rule 4 (Signed weight projection):** `v < 0` encodes `sign = "negative"` else `"nonNegative"`, with `magnitudeCapped = min(|v|, 9007199254740991)` and `overflowed = (|v| > 9007199254740991)`. `0` encodes `"nonNegative"` with `magnitudeCapped = 0`.
- **Rule 5 (Zero-sum and counts):** `sum(currentWeights) == 0` holds after every step (`zeroSumInvariant = true`), `steps` and `selectedNodeIds` match `requests.length`, and `finalWeights.length == nodes.length`.

## Acceptance tests

### Scenario: Classic Nginx `[5, 1, 1]` selection cycle

```text
Given nodes = [{ nodeId: 10, weight: 5 }, { nodeId: 20, weight: 1 }, { nodeId: 30, weight: 1 }]
When  routing 7 requests
Then  status = "valid", totalWeightCapped = 7
And   step 3 breaks the [1, 3, 3] tie in favor of index 1 (nodeId 20)
And   selectedNodeIds = [10, 10, 20, 10, 30, 10, 10]
And   finalWeights are all { sign: "nonNegative", magnitudeCapped: 0, overflowed: false }, zeroSumInvariant = true
```

### Scenario: Zero-weight node rejection

```text
Given nodes = [{ nodeId: 1, weight: 3 }, { nodeId: 2, weight: 0 }], requests = [{ requestId: 1 }]
Then  status = "zeroWeight", steps = [], selectedNodeIds = [], zeroSumInvariant = true
```
