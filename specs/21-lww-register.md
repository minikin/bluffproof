# Spec 21: Last-Writer-Wins Register CRDT

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Last-Writer-Wins (LWW) registers resolve concurrent updates across distributed replicas without coordination by ordering every state with a `(timestamp, nodeId)` pair. When two replicas diverge or see reordered writes, deterministic tie-breaking selects the highest `(timestamp, nodeId)` and breaks exact `(timestamp, nodeId)` collisions by `value` so merging forms a total join-semilattice.

## Wire Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Field names use `camelCase` in JSON:

- `LwwOpKind`: `"write" | "merge"`
- `RegisterState`: `{ "value": uint, "timestamp": uint, "nodeId": uint }`
- `LwwOp`: `{ "op": LwwOpKind, "value": uint, "timestamp": uint, "nodeId": uint }`
- `StepOutcome`: `"applied" | "ignored"`
- `LwwStep`: `{ "op": LwwOpKind, "outcome": StepOutcome, "state": RegisterState }`
- `SpecInput`: `{ "initial": RegisterState, "operations": LwwOp[] }`
- `SpecOutput`: `{ "finalState": RegisterState, "steps": LwwStep[], "appliedCount": uint, "ignoredCount": uint }`

## Rules

- **Rule 1 (Total rank order):** Candidate `a` outranks `b` (`rankGt(a, b)`) when `a.timestamp > b.timestamp`, or when timestamps match and `a.nodeId > b.nodeId`, or when both `timestamp` and `nodeId` match and `a.value > b.value`.
- **Rule 2 (Join-semilattice merge):** `merge(a, b)` returns `b` when `rankGt(b, a)` holds, and returns `a` otherwise. For all states `a`, `b`, and `c`, `merge` satisfies `merge(a, a) == a`, `merge(a, b) == merge(b, a)`, and `merge(merge(a, b), c) == merge(a, merge(b, c))`.
- **Rule 3 (Write and merge step transition):** Both `"write"` and `"merge"` build candidate `c = { value, timestamp, nodeId }` from the operation fields. When `rankGt(c, state)` holds, `state` becomes `c` with `outcome = "applied"`. Otherwise `state` stays unchanged with `outcome = "ignored"`.
- **Rule 4 (Monotonicity and safe bounds):** Whenever `initial` and all operations stay within `0 .. 9007199254740991`, every step preserves that safe bound, preserves `state.timestamp <= nextState.timestamp`, and never decreases `(timestamp, nodeId, value)` lexicographically.
- **Rule 5 (Trace accounting):** Across every evaluation, `steps.length == operations.length` and `appliedCount + ignoredCount == operations.length`, with each `LwwStep.state` matching the post-step register state.

## Acceptance Scenarios

### Scenario 1: Timestamp comparison and nodeId tie-breaking

- **Given** `initial = { value: 10, timestamp: 5, nodeId: 2 }` and `operations`:
  1. `{ op: "write", value: 20, timestamp: 4, nodeId: 9 }`
  2. `{ op: "write", value: 30, timestamp: 5, nodeId: 1 }`
  3. `{ op: "merge", value: 40, timestamp: 5, nodeId: 4 }`
  4. `{ op: "write", value: 50, timestamp: 5, nodeId: 4 }`
  5. `{ op: "merge", value: 15, timestamp: 8, nodeId: 0 }`
- **Then** step 1 ignores stale timestamp `4`, step 2 ignores lower `nodeId` `1` at timestamp `5`, step 3 applies `nodeId` `4` (`{ value: 40, timestamp: 5, nodeId: 4 }`), step 4 applies higher fallback `value` `50`, and step 5 applies timestamp `8` (`{ value: 15, timestamp: 8, nodeId: 0 }`). Final counts are `appliedCount = 3` and `ignoredCount = 2`.

### Scenario 2: Idempotent duplicate write rejection

- **Given** `initial = { value: 100, timestamp: 1, nodeId: 3 }` and `operations`:
  1. `{ op: "merge", value: 99, timestamp: 1, nodeId: 3 }`
  2. `{ op: "write", value: 100, timestamp: 1, nodeId: 3 }`
  3. `{ op: "write", value: 0, timestamp: 2, nodeId: 0 }`
- **Then** steps 1 and 2 are `"ignored"` leaving `{ value: 100, timestamp: 1, nodeId: 3 }`, and step 3 applies timestamp `2` producing `{ value: 0, timestamp: 2, nodeId: 0 }` with `appliedCount = 1` and `ignoredCount = 2`.

### Scenario 3: Safe-integer upper boundary

- **Given** `initial = { value: 0, timestamp: 9007199254740990, nodeId: 1 }` and `operations`:
  1. `{ op: "write", value: 9007199254740991, timestamp: 9007199254740990, nodeId: 5 }`
  2. `{ op: "merge", value: 42, timestamp: 9007199254740991, nodeId: 0 }`
  3. `{ op: "write", value: 99, timestamp: 9007199254740991, nodeId: 0 }`
- **Then** all three operations are `"applied"`, ending at `{ value: 99, timestamp: 9007199254740991, nodeId: 0 }`.
