# Spec 30: Bounded FIFO Ring Buffer

**Status:** Implemented
**Module:** `formal/Specs/RingBuffer.lean`, `src/specs/ring_buffer.rs`, `ts/specs/ringBuffer.ts`, `py/bluffproof_specs/specs/ring_buffer.py`.

## Context

A bounded FIFO ring buffer holds up to `capacity` unsigned integers and supports blocking writes (`push`), overwriting writes (`pushOverwrite`), and FIFO reads (`pop`). Zero-capacity buffers reject both write modes rather than recording overwrites.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `OpKind`: `"push" | "pushOverwrite" | "pop"`
- `RingOp`: `{ "kind": OpKind, "value": uint }`
- `StepOutcome`: `"pushed" | "overwritten" | "popped" | "rejectedFull" | "rejectedEmpty"`
- `StepRecord`: `{ "kind": OpKind, "outcome": StepOutcome, "hasValue": bool, "value": uint, "len": uint }`
- `SpecInput`: `{ "capacity": uint, "ops": RingOp[] }`
- `SpecOutput`: `{ "finalItems": uint[], "finalLen": uint, "poppedValues": uint[], "droppedValues": uint[], "steps": StepRecord[], "pushedCount": uint, "overwrittenCount": uint, "poppedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Length bound):** Starting empty, every step keeps `items.length <= capacity` and sets `len = items.length`.
- **Rule 2 (Standard push):** If `items.length < capacity`, append `op.value` and emit `"pushed"` (`hasValue = false`, `value = 0`). Else keep state unchanged and emit `"rejectedFull"`.
- **Rule 3 (Overwrite push):** If `capacity == 0`, keep empty and emit `"rejectedFull"`. If `items.length < capacity`, append `op.value` and emit `"pushed"`. Else drop front item `oldest`, append `op.value`, emit `"overwritten"` (`hasValue = true`, `value = oldest`), and append `oldest` to `droppedValues`.
- **Rule 4 (Pop):** Ignore `op.value`. If non-empty, pop front item `oldest`, emit `"popped"` (`hasValue = true`, `value = oldest`), and append `oldest` to `poppedValues`. Else emit `"rejectedEmpty"` (`hasValue = false`, `value = 0`).
- **Rule 5 (Accounting):** `steps.length == ops.length`, `pushedCount + overwrittenCount + poppedCount + rejectedCount == ops.length`, `poppedValues.length == poppedCount`, and `droppedValues.length == overwrittenCount`.

## Acceptance tests

### Scenario: Push rejection, overwrite eviction, and FIFO drain

```text
Given capacity = 3
When  evaluating push(10), push(20), push(30), push(40), pushOverwrite(50), pop, pop, pop, pop
Then  push(40) rejects as "rejectedFull"
And   pushOverwrite(50) drops 10 as "overwritten"
And   the four pops emit [20, 30, 50] then "rejectedEmpty"
And   pushedCount = 3, overwrittenCount = 1, poppedCount = 3, rejectedCount = 2
```

### Scenario: Zero capacity rejects all operations

```text
Given capacity = 0
When  evaluating push(1), pushOverwrite(2), pop
Then  finalItems = [], finalLen = 0, poppedValues = [], droppedValues = [], rejectedCount = 3
```

### Scenario: Overwrite below capacity acts as push

```text
Given capacity = 2
When  evaluating pushOverwrite(7), pushOverwrite(8), pushOverwrite(9), pop
Then  first two emit "pushed", third overwrites 7, pop emits 8
And   finalItems = [9], finalLen = 1, poppedValues = [8], droppedValues = [7]
```

### Scenario: Large safe-integer capacity and payload

```text
Given capacity = 9007199254740991
When  evaluating push(9007199254740991), pushOverwrite(42), pop
Then  pushedCount = 2, pop returns 9007199254740991, finalItems = [42], finalLen = 1
```
