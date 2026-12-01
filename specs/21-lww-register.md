# Spec 21: Last-Writer-Wins Register CRDT

**Status:** Implemented
**Module:** `formal/Specs/LwwRegister.lean`, `src/specs/lww_register.rs`, `ts/specs/lwwRegister.ts`, `py/bluffproof_specs/specs/lww_register.py`.

## Context

Last-Writer-Wins registers order state updates totally by `(timestamp, nodeId, value)` so concurrent writes and reordered merges converge without coordination. Exact timestamp collisions break ties by higher `nodeId`, and identical `(timestamp, nodeId)` pairs break ties by higher `value` to preserve antisymmetry.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `LwwOpKind`: `"write" | "merge"`
- `RegisterState`: `{ "value": uint, "timestamp": uint, "nodeId": uint }`
- `LwwOp`: `{ "op": LwwOpKind, "value": uint, "timestamp": uint, "nodeId": uint }`
- `StepOutcome`: `"applied" | "ignored"`
- `LwwStep`: `{ "op": LwwOpKind, "outcome": StepOutcome, "state": RegisterState }`
- `SpecInput`: `{ "initial": RegisterState, "operations": LwwOp[] }`
- `SpecOutput`: `{ "finalState": RegisterState, "steps": LwwStep[], "appliedCount": uint, "ignoredCount": uint }`

## Rules

- **Rule 1 (Total rank order):** `rankGt(a, b)` holds iff `a.timestamp > b.timestamp`, or timestamps match and `a.nodeId > b.nodeId`, or `timestamp` and `nodeId` match and `a.value > b.value`.
- **Rule 2 (Join-semilattice merge):** `merge(a, b)` returns `b` when `rankGt(b, a)` holds and `a` otherwise, satisfying idempotence, commutativity, and associativity.
- **Rule 3 (Step dispatch):** `"write"` and `"merge"` construct `c = { value, timestamp, nodeId }`. If `rankGt(c, state)`, state becomes `c` with `outcome = "applied"`. Otherwise state stays unchanged with `outcome = "ignored"`.
- **Rule 4 (Monotonicity and accounting):** `state.timestamp` and `(timestamp, nodeId, value)` never decrease, `steps` preserves operation order, and `appliedCount + ignoredCount == operations.length`.

## Acceptance tests

### Scenario: Timestamp precedence and nodeId/value tie-breaking

```text
Given initial = { value: 10, timestamp: 5, nodeId: 2 }
When  evaluating:
      1. { op: "write", value: 20, timestamp: 4, nodeId: 9 }
      2. { op: "write", value: 30, timestamp: 5, nodeId: 1 }
      3. { op: "merge", value: 40, timestamp: 5, nodeId: 4 }
      4. { op: "write", value: 50, timestamp: 5, nodeId: 4 }
      5. { op: "merge", value: 15, timestamp: 8, nodeId: 0 }
Then  steps 1 and 2 are "ignored"
And   step 3 applies nodeId 4, step 4 applies value 50, step 5 applies timestamp 8
And   finalState = { value: 15, timestamp: 8, nodeId: 0 }, appliedCount = 3, ignoredCount = 2
```

### Scenario: Duplicate state stays ignored

```text
Given initial = { value: 100, timestamp: 1, nodeId: 3 }
When  evaluating merge(value = 99, ts = 1, nodeId = 3), write(value = 100, ts = 1, nodeId = 3), write(value = 0, ts = 2, nodeId = 0)
Then  steps 1 and 2 are "ignored"
And   step 3 applies timestamp 2 leaving finalState = { value: 0, timestamp: 2, nodeId: 0 }
And   appliedCount = 1, ignoredCount = 2
```

### Scenario: Maximum timestamp ordering

```text
Given initial = { value: 0, timestamp: 9007199254740990, nodeId: 1 }
When  evaluating:
      1. { op: "write", value: 9007199254740991, timestamp: 9007199254740990, nodeId: 5 }
      2. { op: "merge", value: 42, timestamp: 9007199254740991, nodeId: 0 }
      3. { op: "write", value: 99, timestamp: 9007199254740991, nodeId: 0 }
Then  all three apply leaving { value: 99, timestamp: 9007199254740991, nodeId: 0 }
```
