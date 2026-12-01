# Spec 30: Bounded FIFO Ring Buffer

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

A bounded FIFO ring buffer holds up to `capacity` elements in insertion order. Callers submit `push`, `pushOverwrite`, and `pop` operations. Standard `push` rejects when the buffer is full, `pushOverwrite` drops the oldest element to admit the newest element when full (provided `capacity > 0`), and `pop` removes and returns the oldest element in FIFO order. Every language implementation must enforce `len <= capacity` at every step and track popped and dropped values identically.

## Wire Contract

All numeric fields and element arrays use unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Field names use `camelCase` in JSON:

- `OpKind`: `"push" | "pushOverwrite" | "pop"`
- `RingOp`: `{ "kind": OpKind, "value": uint }`
- `StepOutcome`: `"pushed" | "overwritten" | "popped" | "rejectedFull" | "rejectedEmpty"`
- `StepRecord`: `{ "kind": OpKind, "outcome": StepOutcome, "hasValue": bool, "value": uint, "len": uint }`
- `SpecInput`: `{ "capacity": uint, "ops": RingOp[] }`
- `SpecOutput`: `{ "finalItems": uint[], "finalLen": uint, "poppedValues": uint[], "droppedValues": uint[], "steps": StepRecord[], "pushedCount": uint, "overwrittenCount": uint, "poppedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Bounded length invariant):** Starting from an empty queue (`len = 0`), every operation keeps `items.length <= capacity`, and each `StepRecord` records the post-step `len = items.length`.
- **Rule 2 (Standard push):** On `"push"`, if `items.length < capacity`, append `op.value` to the back of the FIFO queue and emit `outcome = "pushed"` with `hasValue = false` and `value = 0`. Otherwise keep the queue unchanged and emit `outcome = "rejectedFull"`.
- **Rule 3 (Overwrite push):** On `"pushOverwrite"`, if `capacity == 0`, keep the queue empty and emit `outcome = "rejectedFull"`. If `items.length < capacity`, append `op.value` and emit `outcome = "pushed"`. Otherwise (`capacity > 0` and full), drop the oldest element `oldest` from the front, append `op.value` to the back, emit `outcome = "overwritten"` with `hasValue = true` and `value = oldest`, and record `oldest` in `droppedValues`.
- **Rule 4 (FIFO pop):** On `"pop"`, ignore `op.value`. If the queue is non-empty, remove the oldest element `oldest` from the front, emit `outcome = "popped"` with `hasValue = true` and `value = oldest`, and append `oldest` to `poppedValues`. If empty, emit `outcome = "rejectedEmpty"` with `hasValue = false` and `value = 0`.
- **Rule 5 (Step and value accounting):** Output `steps.length == ops.length`, `pushedCount + overwrittenCount + poppedCount + rejectedCount == ops.length`, `poppedValues.length == poppedCount`, and `droppedValues.length == overwrittenCount`.

## Acceptance Scenarios

### Scenario 1: Push capacity rejection, overwrite eviction, and FIFO pop drain

- **Given** `capacity = 3` and `ops`:
  1. `{ kind: "push", value: 10 }`
  2. `{ kind: "push", value: 20 }`
  3. `{ kind: "push", value: 30 }`
  4. `{ kind: "push", value: 40 }`
  5. `{ kind: "pushOverwrite", value: 50 }`
  6. `{ kind: "pop", value: 0 }`
  7. `{ kind: "pop", value: 0 }`
  8. `{ kind: "pop", value: 0 }`
  9. `{ kind: "pop", value: 0 }`
- **Then** `push(40)` rejects as `rejectedFull`, `pushOverwrite(50)` drops oldest `10`, and the pops return `[20, 30, 50]` before hitting `rejectedEmpty`. Final counts are `pushedCount = 3`, `overwrittenCount = 1`, `poppedCount = 3`, and `rejectedCount = 2`.

### Scenario 2: Zero-capacity buffer rejects all writes and pops

- **Given** `capacity = 0` and `ops = [{ kind: "push", value: 1 }, { kind: "pushOverwrite", value: 2 }, { kind: "pop", value: 0 }]`:
- **Then** `finalItems = []`, `finalLen = 0`, `poppedValues = []`, `droppedValues = []`, and `rejectedCount = 3`.

### Scenario 3: Overwrite push behaves like normal push when buffer is not full

- **Given** `capacity = 2` and `ops = [{ kind: "pushOverwrite", value: 7 }, { kind: "pushOverwrite", value: 8 }, { kind: "pushOverwrite", value: 9 }, { kind: "pop", value: 0 }]`:
- **Then** the first two writes return `pushed`, the third overwrites `7`, and the pop returns `8`, leaving `finalItems = [9]`, `finalLen = 1`, `poppedValues = [8]`, and `droppedValues = [7]`.

### Scenario 4: Large safe-integer capacity and payload values

- **Given** `capacity = 9007199254740991` and `ops = [{ kind: "push", value: 9007199254740991 }, { kind: "pushOverwrite", value: 42 }, { kind: "pop", value: 0 }]`:
- **Then** both writes succeed with `pushedCount = 2`, the pop yields `9007199254740991`, and `finalItems = [42]` with `finalLen = 1`.
