# Spec 13 - Lamport Logical Clock Simulation

**Status:** Draft.
**Target Languages:** Rust, TypeScript, Python, Lean 4.
**Wire Contract:** Strict JSON with unsigned safe integers (`0 .. 9007199254740991`).

## Context

Lamport logical clocks assign monotonically increasing timestamps to local, send, and receive events across distributed nodes so causal precedence maps to strict numeric order. Implementations across Lean 4, Rust, TypeScript, and Python must evaluate event traces identically, enforce safe-integer bounds, and preserve strict monotonicity on every applied event.

## Wire Contract

All wire numbers are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). All JSON object keys use `camelCase` and reject unknown or missing fields.

- `EventKind`: `"local" | "send" | "recv"`
- `ClockEvent`: `{ "nodeIdx": uint, "kind": EventKind, "remoteClock": uint }`
- `EventStatus`: `"applied" | "invalidNode" | "overflow"`
- `EventTrace`: `{ "nodeIdx": uint, "kind": EventKind, "remoteClock": uint, "status": EventStatus, "prevClock": uint, "nextClock": uint }`
- `SpecInput`: `{ "initialClocks": uint[], "events": ClockEvent[] }`
- `SpecOutput`: `{ "finalClocks": uint[], "traces": EventTrace[], "appliedCount": uint, "invalidNodeCount": uint, "overflowCount": uint, "maxClock": uint }`

## Rules

- **Rule 1 (Node bounds guard):** If `event.nodeIdx >= clocks.length`, the step leaves `clocks` unchanged and emits `status = "invalidNode"` with `prevClock = 0` and `nextClock = 0`.
- **Rule 2 (Local and send tick):** For `kind == "local"` or `kind == "send"` on a valid node with clock `prev`, the base clock is `prev` (`remoteClock` is ignored). When `prev < 9007199254740991`, the node clock updates to `prev + 1` with `status = "applied"`.
- **Rule 3 (Receive causal jump):** For `kind == "recv"` on a valid node with clock `prev`, the base clock is `max(prev, event.remoteClock)`. When `base < 9007199254740991`, the node clock updates to `base + 1` with `status = "applied"`, satisfying both `prevClock < nextClock` and `remoteClock < nextClock`.
- **Rule 4 (Safe-integer overflow guard):** If `base >= 9007199254740991` on a valid node, advancing by `1` would exceed `MAX_SAFE_INT`, so the step leaves `clocks` unchanged and emits `status = "overflow"` with `nextClock = prevClock`.
- **Rule 5 (Pointwise clock monotonicity):** Every simulation preserves `finalClocks.length == initialClocks.length`, and every node clock satisfies `initialClocks[i] <= finalClocks[i]`. Every `"applied"` step satisfies strict monotonicity `prevClock < nextClock`.
- **Rule 6 (Trace accounting and max clock):** `traces.length == events.length`, `appliedCount + invalidNodeCount + overflowCount == events.length`, and `maxClock` equals the maximum entry of `finalClocks` (`0` when `finalClocks` is empty).

## Acceptance Scenarios

### Scenario 1: Multi-node local tick, send, and causal receive jump

- **Given** `initialClocks = [0, 5, 2]`
- **When** evaluating:
  1. `{ nodeIdx: 0, kind: "local", remoteClock: 99 }`
  2. `{ nodeIdx: 0, kind: "send", remoteClock: 40 }`
  3. `{ nodeIdx: 1, kind: "recv", remoteClock: 2 }`
  4. `{ nodeIdx: 2, kind: "recv", remoteClock: 10 }`
- **Then** node 0 advances `0 -> 1 -> 2` (ignoring `remoteClock` on `local` and `send`), node 1 advances `max(5, 2) + 1 = 6`, node 2 jumps to `max(2, 10) + 1 = 11`, `finalClocks` is `[2, 6, 11]`, `appliedCount` is `4`, and `maxClock` is `11`.

### Scenario 2: Out-of-range node index and MAX_SAFE_INT overflow guard

- **Given** `initialClocks = [9007199254740991, 3]`
- **When** evaluating:
  1. `{ nodeIdx: 0, kind: "local", remoteClock: 0 }`
  2. `{ nodeIdx: 1, kind: "recv", remoteClock: 9007199254740991 }`
  3. `{ nodeIdx: 2, kind: "send", remoteClock: 0 }`
- **Then** event 1 emits `"overflow"` leaving node 0 at `9007199254740991`, event 2 emits `"overflow"` leaving node 1 at `3`, event 3 emits `"invalidNode"`, `overflowCount` is `2`, `invalidNodeCount` is `1`, and `maxClock` is `9007199254740991`.
