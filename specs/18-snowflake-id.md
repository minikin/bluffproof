# Spec 18: Monotonic 53-Bit Safe Snowflake ID Allocator

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Distributed ID generators assign time-ordered unique identifiers without centralized coordination per ID. To remain exact across JSON, TypeScript `number`, Rust `u64`, Python `int`, and Lean `Nat`, every generated ID fits within 53 unsigned bits (`0 .. 9007199254740991`). All implementations must share the exact bit layout, config clamping, clock-skew recovery, sequence rollover, and overflow behavior.

## Wire Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). The 53-bit ID layout packs three bit fields:

- `35` timestamp bits (`relTs` in `0 .. 34359738367`, `TS_SHIFT = 262144`)
- `8` worker bits (`workerId` in `0 .. 255`, `WORKER_SHIFT = 1024`)
- `10` sequence bits (`seq` in `0 .. 1023`, `MAX_SEQ_CAP = 1023`)

Field names use `camelCase` in JSON:

- `Config`: `{ "epochMs": uint, "workerId": uint, "initialTimeMs": uint, "maxSeq": uint }`
- `AllocRequest`: `{ "requestId": uint, "timestampMs": uint }`
- `AllocOutcome`: `"allocated" | "overflow"`
- `AllocDecision`: `{ "requestId": uint, "outcome": AllocOutcome, "id": uint, "timestampMs": uint, "seq": uint }`
- `AllocatorState`: `{ "workerId": uint, "maxSeq": uint, "nextMs": uint, "nextSeq": uint, "exhausted": bool }`
- `SpecInput`: `{ "config": Config, "requests": AllocRequest[] }`
- `SpecOutput`: `{ "finalState": AllocatorState, "decisions": AllocDecision[], "allocatedCount": uint, "overflowCount": uint }`

## Rules

- **Rule 1 (Initial clamping):** `initState(config)` clamps `workerId = min(config.workerId, 255)` and `maxSeq = min(config.maxSeq, 1023)`. It sets `nextMs = max(config.initialTimeMs, config.epochMs)`, `nextSeq = 0`, and `exhausted = false`.
- **Rule 2 (Exhaustion short-circuit):** If `state.exhausted` is true, `step` leaves `state` unchanged and emits `outcome = "overflow"` with `id = 0`, `timestampMs = state.nextMs`, and `seq = state.nextSeq`.
- **Rule 3 (Clock-skew clamping and forward reset):** For a non-exhausted state, `candMs = max(max(state.nextMs, config.epochMs), request.timestampMs)`. When `candMs == state.nextMs` (same millisecond or backward skew), `candSeq = state.nextSeq`. When `candMs > state.nextMs` (forward clock jump), `candSeq = 0`.
- **Rule 4 (35-bit relative timestamp bound):** Let `relTs = candMs - config.epochMs`. If `relTs > 34359738367` or `candSeq > state.maxSeq`, `step` leaves `state` unchanged and emits `outcome = "overflow"` with `id = 0`, `timestampMs = candMs`, and `seq = candSeq`.
- **Rule 5 (53-bit ID packing):** When `relTs <= 34359738367` and `candSeq <= state.maxSeq`, the allocated ID is `relTs * 262144 + state.workerId * 1024 + candSeq`, which never exceeds `9007199254740991`. Implementations must use `u128` (Rust), `BigInt` (TypeScript), `int` (Python), or `Nat` (Lean) for shifts and products.
- **Rule 6 (Sequence increment and nextMs rollover):** After allocation, if `candSeq < state.maxSeq`, `nextMs` stays `candMs` and `nextSeq` becomes `candSeq + 1`. Otherwise (`candSeq == state.maxSeq`), if `candMs < 9007199254740991` and `relTs < 34359738367`, rollover sets `nextMs = candMs + 1` and `nextSeq = 0`. If rollover cannot advance within bounds, `exhausted` becomes `true`.
- **Rule 7 (Strict monotonicity and uniqueness):** Across every input trace, the sequence of `id` values from `"allocated"` decisions is strictly increasing and pairwise distinct.
- **Rule 8 (Trace accounting):** `evaluate(input)` preserves input `requestId` order in `decisions` and satisfies `allocatedCount + overflowCount == requests.length`.

## Acceptance Scenarios

### Scenario 1: Forward jump, sequence rollover, and clock skew

- **Given** `config = { epochMs: 1000, workerId: 5, initialTimeMs: 1010, maxSeq: 2 }`
- **When** evaluating:
  1. `{ requestId: 1, timestampMs: 1010 }`
  2. `{ requestId: 2, timestampMs: 1010 }`
  3. `{ requestId: 3, timestampMs: 1010 }`
  4. `{ requestId: 4, timestampMs: 1005 }`
  5. `{ requestId: 5, timestampMs: 1015 }`
- **Then** request 1 yields `relTs = 10, seq = 0`, request 2 yields `relTs = 10, seq = 1`, request 3 hits `maxSeq = 2` and rolls `nextMs` to `1011`, request 4 recovers from skew (`1005 <= 1011`) at `relTs = 11, seq = 0`, and request 5 jumps to `relTs = 15, seq = 0`. Final state has `nextMs = 1015`, `nextSeq = 1`, `allocatedCount = 5`, and `overflowCount = 0`.

### Scenario 2: Config clamping, pre-epoch input, and zero maxSeq

- **Given** `config = { epochMs: 500, workerId: 300, initialTimeMs: 400, maxSeq: 0 }`
- **When** evaluating `[{ requestId: 10, timestampMs: 450 }, { requestId: 11, timestampMs: 450 }]`
- **Then** `workerId` clamps to `255` and `nextMs` initializes to `500`. Request 10 gets `relTs = 0, seq = 0` (`id = 261120`) and rolls `nextMs` to `501`, and request 11 gets `relTs = 1, seq = 0` (`id = 523264`) and rolls `nextMs` to `502`.

### Scenario 3: Window overflow and exhaustion at timestamp ceiling

- **Given** `config = { epochMs: 0, workerId: 1, initialTimeMs: 34359738367, maxSeq: 1 }`
- **When** evaluating three requests at `timestampMs = 34359738367`
- **Then** request 1 gets `seq = 0`, request 2 gets `seq = 1` and sets `exhausted = true` because `relTs == 34359738367` cannot roll over, and request 3 returns `outcome = "overflow"` with `id = 0`.
