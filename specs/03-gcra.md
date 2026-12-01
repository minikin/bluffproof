# Spec 03: Generic Cell Rate Algorithm (GCRA)

**Status:** Implemented
**Module:** `formal/Specs/Gcra.lean`, `src/specs/gcra.rs`, `ts/specs/gcra.ts`, `py/bluffproof_specs/specs/gcra.py`.

## Context

GCRA schedules a Theoretical Arrival Time (`tat`) per flow to enforce an average rate (`emissionInterval`) while permitting a burst window (`delayTolerance`). Because `cost * emissionInterval` can exceed 53 bits, implementations must hold internal `tat` without lossy clamping across subsequent arrivals even when wire outputs saturate `tatCapped`.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Internal `tat` arithmetic uses `Nat`, `u128`, `BigInt`, or Python `int`, while serialized states report `tatCapped = min(tat, 9007199254740991)` and `tatOverflowed = (tat > 9007199254740991)`.

- `Config`: `{ "emissionInterval": uint, "delayTolerance": uint }`
- `Request`: `{ "timestampMs": uint, "cost": uint }`
- `Outcome`: `"allowed" | "denied"`
- `WireState`: `{ "tatCapped": uint, "tatOverflowed": bool }`
- `Decision`: `{ "timestampMs": uint, "cost": uint, "outcome": Outcome, "tatCapped": uint, "tatOverflowed": bool }`
- `SpecInput`: `{ "config": Config, "requests": Request[] }`
- `SpecOutput`: `{ "finalState": WireState, "decisions": Decision[], "allowedCount": uint, "deniedCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState` initializes internal `tat` to `0`.
- **Rule 2 (Arrival check):** A request at `timestampMs` is allowed iff `timestampMs + config.delayTolerance >= max(timestampMs, tat)`.
- **Rule 3 (Allowed update):** On admission, internal `tat` becomes `max(timestampMs, tat) + request.cost * config.emissionInterval` in exact unbounded integer arithmetic.
- **Rule 4 (Denial):** When `timestampMs + config.delayTolerance < max(timestampMs, tat)`, the request returns `Outcome.denied` and internal `tat` stays fixed.
- **Rule 5 (Monotonic TAT):** Every transition keeps `tat <= nextTat`, even on out-of-order timestamps.
- **Rule 6 (Wire projection and accounting):** Emitted `tatCapped` equals `min(tat, 9007199254740991)` and `tatOverflowed` equals `tat > 9007199254740991`. `decisions` matches input order with `allowedCount + deniedCount == requests.length`.

## Acceptance tests

### Scenario: Burst admission, boundary pass, denial, and zero-cost pass

```text
Given config = { emissionInterval: 7, delayTolerance: 11 }
When  evaluating:
      1. { timestampMs: 100, cost: 3 }
      2. { timestampMs: 110, cost: 1 }
      3. { timestampMs: 116, cost: 1 }
      4. { timestampMs: 117, cost: 0 }
      5. { timestampMs: 140, cost: 2 }
Then  request 1 allows (max(100, 0) <= 111) and sets tat = 121
And   request 2 allows (110 + 11 == 121) and sets tat = 128
And   request 3 denies (116 + 11 == 127 < 128), keeping tat = 128
And   request 4 allows (117 + 11 == 128) and keeps tat = 128
And   request 5 allows (140 >= 128) and sets tat = 154
And   allowedCount = 4, deniedCount = 1, finalState = { tatCapped: 154, tatOverflowed: false }
```

### Scenario: Unclamped internal TAT exceeds MAX_SAFE_INT across steps

```text
Given config = { emissionInterval: 9007199254740991, delayTolerance: 5 }
When  evaluating:
      1. { timestampMs: 10, cost: 2 }
      2. { timestampMs: 9007199254740991, cost: 1 }
Then  request 1 allows with tatCapped = 9007199254740991 and tatOverflowed = true
And   request 2 compares against exact internal tat = 18014398509481992 > 9007199254740996 and emits "denied"
```

### Scenario: Zero emission interval and out-of-order arrival

```text
Given config = { emissionInterval: 0, delayTolerance: 3 }
When  evaluating [{ timestampMs: 50, cost: 99 }, { timestampMs: 40, cost: 5 }]
Then  request 1 sets tat = 50 and emits "allowed"
And   request 2 sees 40 + 3 < 50 and emits "denied" with tatCapped = 50
```
