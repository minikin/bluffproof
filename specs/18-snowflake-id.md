# Spec 18: Monotonic 53-Bit Safe Snowflake ID Allocator

**Status:** Implemented
**Module:** `formal/Specs/SnowflakeId.lean`, `src/specs/snowflake_id.rs`, `ts/specs/snowflakeId.ts`, `py/bluffproof_specs/specs/snowflake_id.py`.

## Context

This generator packs Snowflake IDs into 53 unsigned bits so IDs stay lossless across JSON, JavaScript numbers, Rust `u64`, Python `int`, and Lean `Nat`. Backward clock drift and sequence wraparound advance `nextMs` rather than stalling or emitting duplicates, stopping at `exhausted = true` once relative timestamps hit the 35-bit limit.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Shifts and multiplications widen to `Nat`, `u128`, `BigInt`, or Python `int`.

Bit layout:

- `35` timestamp bits: `relTs` in `0 .. 34359738367`, shift `262144`
- `8` worker bits: `workerId` in `0 .. 255`, shift `1024`
- `10` sequence bits: `seq` in `0 .. 1023`, `MAX_SEQ_CAP = 1023`

Types:

- `Config`: `{ "epochMs": uint, "workerId": uint, "initialTimeMs": uint, "maxSeq": uint }`
- `AllocRequest`: `{ "requestId": uint, "timestampMs": uint }`
- `AllocOutcome`: `"allocated" | "overflow"`
- `AllocDecision`: `{ "requestId": uint, "outcome": AllocOutcome, "id": uint, "timestampMs": uint, "seq": uint }`
- `AllocatorState`: `{ "workerId": uint, "maxSeq": uint, "nextMs": uint, "nextSeq": uint, "exhausted": bool }`
- `SpecInput`: `{ "config": Config, "requests": AllocRequest[] }`
- `SpecOutput`: `{ "finalState": AllocatorState, "decisions": AllocDecision[], "allocatedCount": uint, "overflowCount": uint }`

## Rules

- **Rule 1 (Initial clamping):** `initState(config)` clamps `workerId = min(config.workerId, 255)` and `maxSeq = min(config.maxSeq, 1023)`. It sets `nextMs = max(config.initialTimeMs, config.epochMs)`, `nextSeq = 0`, and `exhausted = false`.
- **Rule 2 (Exhaustion short-circuit):** When `state.exhausted` is true, state stays unchanged and every request emits `"overflow"` with `id = 0`, `timestampMs = state.nextMs`, and `seq = state.nextSeq`.
- **Rule 3 (Clock skew and reset):** Set `candMs = max(max(state.nextMs, config.epochMs), request.timestampMs)`. If `candMs == state.nextMs`, set `candSeq = state.nextSeq`, else set `candSeq = 0`.
- **Rule 4 (Overflow guard):** Set `relTs = candMs - config.epochMs`. If `relTs > 34359738367` or `candSeq > state.maxSeq`, keep state fixed and emit `"overflow"` with `id = 0`, `timestampMs = candMs`, and `seq = candSeq`.
- **Rule 5 (ID packing):** Otherwise `id = relTs * 262144 + state.workerId * 1024 + candSeq`, which fits in `0 .. 9007199254740991`.
- **Rule 6 (Sequence rollover):** After allocation, if `candSeq < state.maxSeq`, set `nextMs = candMs` and `nextSeq = candSeq + 1`. Otherwise (`candSeq == state.maxSeq`), if `candMs < 9007199254740991` and `relTs < 34359738367`, advance to `nextMs = candMs + 1` and `nextSeq = 0`, else set `exhausted = true`.
- **Rule 7 (Monotonicity and accounting):** All `"allocated"` IDs in a run are strictly increasing and unique, `decisions` matches input order, and `allocatedCount + overflowCount == requests.length`.

## Acceptance tests

### Scenario: Sequence rollover and clock skew

```text
Given config = { epochMs: 1000, workerId: 5, initialTimeMs: 1010, maxSeq: 2 }
When  evaluating requests at [1010, 1010, 1010, 1005, 1015]
Then  requests 1..3 emit relTs = 10 with seq = 0, 1, 2 and roll nextMs to 1011
And   skewed request 4 at 1005 allocates at relTs = 11, seq = 0
And   request 5 jumps to relTs = 15, seq = 0
And   finalState has nextMs = 1015, nextSeq = 1, allocatedCount = 5, overflowCount = 0
```

### Scenario: Pre-epoch start with worker clamp and maxSeq zero

```text
Given config = { epochMs: 500, workerId: 300, initialTimeMs: 400, maxSeq: 0 }
When  evaluating [{ requestId: 10, timestampMs: 450 }, { requestId: 11, timestampMs: 450 }]
Then  workerId clamps to 255 and nextMs starts at 500
And   request 10 yields relTs = 0, seq = 0, id = 261120 and rolls nextMs to 501
And   request 11 yields relTs = 1, seq = 0, id = 523264 and rolls nextMs to 502
```

### Scenario: Exhaustion at 35-bit ceiling

```text
Given config = { epochMs: 0, workerId: 1, initialTimeMs: 34359738367, maxSeq: 1 }
When  evaluating three requests at timestampMs = 34359738367
Then  request 1 gets seq = 0
And   request 2 gets seq = 1 and sets exhausted = true
And   request 3 emits "overflow" with id = 0
```
