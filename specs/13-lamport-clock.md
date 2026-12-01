# Spec 13: Lamport Logical Clock Simulation

**Status:** Implemented
**Module:** `formal/Specs/LamportClock.lean`, `src/specs/lamport_clock.rs`, `ts/specs/lamportClock.ts`, `py/bluffproof_specs/specs/lamport_clock.py`.

## Context

Lamport logical clocks order local, send, and receive events across nodes without wall-clock sync. Each applied event must advance past both the node's prior clock and (for receives) the remote timestamp while rejecting out-of-range node indices and increments that would cross `9007199254740991`.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys.

- `EventKind`: `"local" | "send" | "recv"`
- `ClockEvent`: `{ "nodeIdx": uint, "kind": EventKind, "remoteClock": uint }`
- `EventStatus`: `"applied" | "invalidNode" | "overflow"`
- `EventTrace`: `{ "nodeIdx": uint, "kind": EventKind, "remoteClock": uint, "status": EventStatus, "prevClock": uint, "nextClock": uint }`
- `SpecInput`: `{ "initialClocks": uint[], "events": ClockEvent[] }`
- `SpecOutput`: `{ "finalClocks": uint[], "traces": EventTrace[], "appliedCount": uint, "invalidNodeCount": uint, "overflowCount": uint, "maxClock": uint }`

## Rules

- **Rule 1 (Node guard):** If `event.nodeIdx >= clocks.length`, leave `clocks` unchanged and emit `status = "invalidNode"` with `prevClock = 0` and `nextClock = 0`.
- **Rule 2 (Local and send):** On valid `nodeIdx` with clock `prev`, `"local"` and `"send"` ignore `remoteClock` and take `base = prev`. If `base < 9007199254740991`, store `next = base + 1` and emit `"applied"`.
- **Rule 3 (Receive):** On valid `nodeIdx` with clock `prev`, `"recv"` takes `base = max(prev, event.remoteClock)`. If `base < 9007199254740991`, store `next = base + 1` and emit `"applied"`.
- **Rule 4 (Overflow guard):** If `base >= 9007199254740991`, leave `clocks` unchanged and emit `status = "overflow"` with `nextClock = prevClock`.
- **Rule 5 (Monotonicity and accounting):** `finalClocks.length == initialClocks.length`, `initialClocks[i] <= finalClocks[i]` for every `i`, `appliedCount + invalidNodeCount + overflowCount == events.length`, and `maxClock` equals the maximum of `finalClocks` (`0` when empty).

## Acceptance tests

### Scenario: Local ticks, send, and causal receive jump

```text
Given initialClocks = [0, 5, 2]
When  evaluating:
      1. { nodeIdx: 0, kind: "local", remoteClock: 99 }
      2. { nodeIdx: 0, kind: "send", remoteClock: 40 }
      3. { nodeIdx: 1, kind: "recv", remoteClock: 2 }
      4. { nodeIdx: 2, kind: "recv", remoteClock: 10 }
Then  node 0 moves 0 -> 1 -> 2 (ignoring remoteClock)
And   node 1 moves max(5, 2) + 1 = 6
And   node 2 moves max(2, 10) + 1 = 11
And   finalClocks = [2, 6, 11], appliedCount = 4, maxClock = 11
```

### Scenario: Invalid node index and safe-integer overflow

```text
Given initialClocks = [9007199254740991, 3]
When  evaluating:
      1. { nodeIdx: 0, kind: "local", remoteClock: 0 }
      2. { nodeIdx: 1, kind: "recv", remoteClock: 9007199254740991 }
      3. { nodeIdx: 2, kind: "send", remoteClock: 0 }
Then  event 1 emits "overflow" keeping node 0 at 9007199254740991
And   event 2 emits "overflow" keeping node 1 at 3
And   event 3 emits "invalidNode"
And   overflowCount = 2, invalidNodeCount = 1, maxClock = 9007199254740991
```
