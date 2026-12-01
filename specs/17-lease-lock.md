# Spec 17: Fenced Distributed Lease Lock

**Status:** Implemented
**Module:** `formal/Specs/LeaseLock.lean`, `src/specs/lease_lock.rs`, `ts/specs/leaseLock.ts`, `py/bluffproof_specs/specs/lease_lock.py`.

## Context

Lease managers serialize ownership with timed TTLs and monotonically increasing fencing tokens so storage servers can reject delayed writes from expired holders. Before evaluating `acquire`, `renew`, or `release`, the lock expires stale leases at `effNowMs >= expiresAtMs` and clamps `effNowMs + ttlMs` to `9007199254740991` so near-ceiling expiries do not overflow or grant zero-length active leases.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. `effNowMs + ttlMs` computes in `Nat`, `u128`, `BigInt`, or Python `int` before clamping to `9007199254740991`.

- `LeaseOpKind`: `"acquire" | "renew" | "release"`
- `LeaseOp`: `{ "op": LeaseOpKind, "clientId": uint, "nowMs": uint, "ttlMs": uint }`
- `LeaseOutcome`: `"acquired" | "renewed" | "released" | "rejected"`
- `LeaseState`: `{ "held": bool, "ownerId": uint, "fenceToken": uint, "expiresAtMs": uint, "lastTimeMs": uint }`
- `LeaseDecision`: `{ "op": LeaseOpKind, "clientId": uint, "outcome": LeaseOutcome, "held": bool, "ownerId": uint, "fenceToken": uint, "expiresAtMs": uint, "effectiveTimeMs": uint }`
- `SpecInput`: `{ "operations": LeaseOp[] }`
- `SpecOutput`: `{ "finalState": LeaseState, "decisions": LeaseDecision[], "acquiredCount": uint, "renewedCount": uint, "releasedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState` sets `held = false`, `ownerId = 0`, `fenceToken = 0`, `expiresAtMs = 0`, and `lastTimeMs = 0`.
- **Rule 2 (Clock and expiration):** Each step sets `effNowMs = max(state.lastTimeMs, op.nowMs)`. If `state.held` and `effNowMs >= state.expiresAtMs`, the lease clears before dispatch (`held = false`, `ownerId = 0`, `expiresAtMs = 0`, `fenceToken` unchanged).
- **Rule 3 (Acquire):** Compute `nextExpires = min(9007199254740991, effNowMs + op.ttlMs)`. If `!held` and `effNowMs < nextExpires`, set `held = true`, `ownerId = op.clientId`, `fenceToken = fenceToken + 1`, `expiresAtMs = nextExpires`, and emit `"acquired"`. Otherwise leave normalized state intact and emit `"rejected"`.
- **Rule 4 (Renew):** Compute `nextExpires = min(9007199254740991, effNowMs + op.ttlMs)`. If `held`, `ownerId == op.clientId`, and `effNowMs < nextExpires`, set `expiresAtMs = nextExpires` keeping `fenceToken` fixed and emit `"renewed"`. Otherwise emit `"rejected"`.
- **Rule 5 (Release):** If `held` and `ownerId == op.clientId`, reset `held = false`, `ownerId = 0`, and `expiresAtMs = 0`. Keep `fenceToken` fixed and emit `"released"`. Otherwise emit `"rejected"`.
- **Rule 6 (Decision parity and invariants):** Each `LeaseDecision` mirrors the post-step state (`effectiveTimeMs = state.lastTimeMs`). `lastTimeMs` and `fenceToken` never decrease, `finalState.fenceToken == acquiredCount`, `held == false` implies `ownerId == 0 && expiresAtMs == 0`, `held == true` implies `lastTimeMs < expiresAtMs`, and the four outcome counts sum to `operations.length`.

## Acceptance tests

### Scenario: Contention, renewal, and lease expiration

```text
Given operations:
      1. { op: "acquire", clientId: 1, nowMs: 100, ttlMs: 15 }
      2. { op: "renew", clientId: 2, nowMs: 105, ttlMs: 10 }
      3. { op: "renew", clientId: 1, nowMs: 108, ttlMs: 12 }
      4. { op: "acquire", clientId: 3, nowMs: 119, ttlMs: 5 }
      5. { op: "renew", clientId: 1, nowMs: 120, ttlMs: 10 }
      6. { op: "acquire", clientId: 3, nowMs: 120, ttlMs: 7 }
      7. { op: "release", clientId: 3, nowMs: 123, ttlMs: 0 }
Then  step 1 acquires (fenceToken = 1, expiresAtMs = 115)
And   step 2 rejects client 2, step 3 renews to expiresAtMs = 120 (fenceToken = 1)
And   step 4 rejects at 119, step 5 expires at 120 >= 120 and rejects renew
And   step 6 acquires for client 3 with fenceToken = 2, step 7 releases with fenceToken = 2
And   acquiredCount = 2, renewedCount = 1, releasedCount = 1, rejectedCount = 3
```

### Scenario: Clock skew and zero TTL

```text
Given operations:
      1. { op: "acquire", clientId: 0, nowMs: 50, ttlMs: 0 }
      2. { op: "acquire", clientId: 0, nowMs: 50, ttlMs: 20 }
      3. { op: "release", clientId: 1, nowMs: 40, ttlMs: 0 }
      4. { op: "renew", clientId: 0, nowMs: 30, ttlMs: 25 }
      5. { op: "release", clientId: 0, nowMs: 75, ttlMs: 0 }
Then  step 1 rejects ttlMs = 0, step 2 acquires for client 0 (expiresAtMs = 70)
And   steps 3 and 4 hold effectiveTimeMs = 50, extending expiresAtMs to 75
And   step 5 expires at 75 >= 75 and emits "rejected" with held = false
```

### Scenario: Clamping at MAX_SAFE_INT

```text
Given operations:
      1. { op: "acquire", clientId: 9007199254740991, nowMs: 9007199254740990, ttlMs: 9007199254740991 }
      2. { op: "acquire", clientId: 2, nowMs: 9007199254740991, ttlMs: 10 }
Then  step 1 acquires with expiresAtMs = 9007199254740991, fenceToken = 1
And   step 2 expires at 9007199254740991 and rejects because nextExpires <= effNowMs
```
