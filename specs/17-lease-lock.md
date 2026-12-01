# Spec 17: Fenced Distributed Lease Lock

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Distributed coordinators serialize access to shared resources using timed leases paired with monotonically increasing fencing tokens. Downstream storage nodes reject stale writers by comparing the presented token against the highest token observed. Every language implementation must execute the same deterministic state machine under clock skew, lease expiration, non-owner contention, and safe-integer TTL clamping.

## Wire Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`). Implementations must use `u128` (Rust), `BigInt` (TypeScript), `int` (Python), or `Nat` (Lean) when computing `effNowMs + ttlMs` before clamping to `MAX_SAFE_INT`. Field names use `camelCase` in JSON:

- `LeaseOpKind`: `"acquire" | "renew" | "release"`
- `LeaseOp`: `{ "op": LeaseOpKind, "clientId": uint, "nowMs": uint, "ttlMs": uint }`
- `LeaseOutcome`: `"acquired" | "renewed" | "released" | "rejected"`
- `LeaseState`: `{ "held": bool, "ownerId": uint, "fenceToken": uint, "expiresAtMs": uint, "lastTimeMs": uint }`
- `LeaseDecision`: `{ "op": LeaseOpKind, "clientId": uint, "outcome": LeaseOutcome, "held": bool, "ownerId": uint, "fenceToken": uint, "expiresAtMs": uint, "effectiveTimeMs": uint }`
- `SpecInput`: `{ "operations": LeaseOp[] }`
- `SpecOutput`: `{ "finalState": LeaseState, "decisions": LeaseDecision[], "acquiredCount": uint, "renewedCount": uint, "releasedCount": uint, "rejectedCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState` sets `held = false` and `ownerId = 0`. It also sets `fenceToken = 0`, `expiresAtMs = 0`, and `lastTimeMs = 0`.
- **Rule 2 (Monotonic clock and expiry normalization):** For every operation, `effNowMs = max(state.lastTimeMs, op.nowMs)`. If `state.held` is true and `effNowMs >= state.expiresAtMs`, the lease expires before the operation runs: `held` becomes `false`, `ownerId` resets to `0`, and `expiresAtMs` resets to `0` while `fenceToken` stays unchanged.
- **Rule 3 (Acquire with strictly increasing fence token):** On `"acquire"`, compute `nextExpires = min(9007199254740991, effNowMs + op.ttlMs)`. If the normalized lease is free (`held == false`) and `effNowMs < nextExpires` (which holds when `op.ttlMs > 0` and `effNowMs < 9007199254740991`), the lock becomes held by `op.clientId`, `fenceToken` increments by `1`, `expiresAtMs = nextExpires`, and `outcome = "acquired"`. If the lock is actively held or `nextExpires <= effNowMs`, `outcome = "rejected"` and the normalized state stays unchanged.
- **Rule 4 (Owner-only active renewal):** On `"renew"`, compute `nextExpires = min(9007199254740991, effNowMs + op.ttlMs)`. If the normalized lease is actively held (`held == true`), `state.ownerId == op.clientId`, and `effNowMs < nextExpires`, `expiresAtMs` updates to `nextExpires`, `fenceToken` stays unchanged, and `outcome = "renewed"`. Expired, unheld, non-owner, or zero-window renewals return `outcome = "rejected"`.
- **Rule 5 (Owner-only active release):** On `"release"`, if the normalized lease is actively held (`held == true`) and `state.ownerId == op.clientId`, the operation succeeds with `outcome = "released"`. In that case `held` resets to `false` and `ownerId` and `expiresAtMs` reset to `0`, while `fenceToken` stays unchanged. Otherwise `outcome = "rejected"`.
- **Rule 6 (Decision-state parity):** Every emitted `LeaseDecision` copies `held` and `ownerId` from the post-step `LeaseState`. It also copies `fenceToken`, `expiresAtMs`, and `lastTimeMs` (as `effectiveTimeMs`).
- **Rule 7 (Monotonicity and token accounting):** Across every step, `lastTimeMs` and `fenceToken` never decrease. For any input batch, `decisions.length == operations.length` and `finalState.fenceToken == acquiredCount`. The four outcome counts also sum to `operations.length`.
- **Rule 8 (Canonical free state and active window):** Every reachable state with `held == false` satisfies `ownerId == 0` and `expiresAtMs == 0`, and every reachable state with `held == true` satisfies `lastTimeMs < expiresAtMs`.

## Acceptance Scenarios

### Scenario 1: Contention, renewal, expiration, and fencing token increment

- **Given** `operations`:
  1. `{ op: "acquire", clientId: 1, nowMs: 100, ttlMs: 15 }`
  2. `{ op: "renew", clientId: 2, nowMs: 105, ttlMs: 10 }`
  3. `{ op: "renew", clientId: 1, nowMs: 108, ttlMs: 12 }`
  4. `{ op: "acquire", clientId: 3, nowMs: 119, ttlMs: 5 }`
  5. `{ op: "renew", clientId: 1, nowMs: 120, ttlMs: 10 }`
  6. `{ op: "acquire", clientId: 3, nowMs: 120, ttlMs: 7 }`
  7. `{ op: "release", clientId: 3, nowMs: 123, ttlMs: 0 }`
- **Then** step 1 yields `"acquired"` (`fenceToken = 1`, `expiresAtMs = 115`), step 2 rejects non-owner client `2`, step 3 returns `"renewed"` keeping `fenceToken = 1` and moving `expiresAtMs` to `120`, step 4 rejects while still active, step 5 rejects because `120 >= 120` expires the lease, step 6 acquires for client `3` with `fenceToken = 2`, and step 7 releases with `fenceToken = 2`. Final counts are `acquiredCount = 2`, `renewedCount = 1`, `releasedCount = 1`, and `rejectedCount = 3`.

### Scenario 2: Clock skew, client zero, and zero-TTL rejection

- **Given** `operations`:
  1. `{ op: "acquire", clientId: 0, nowMs: 50, ttlMs: 0 }`
  2. `{ op: "acquire", clientId: 0, nowMs: 50, ttlMs: 20 }`
  3. `{ op: "release", clientId: 1, nowMs: 40, ttlMs: 0 }`
  4. `{ op: "renew", clientId: 0, nowMs: 30, ttlMs: 25 }`
  5. `{ op: "release", clientId: 0, nowMs: 75, ttlMs: 0 }`
- **Then** step 1 rejects `ttlMs = 0`, step 2 acquires for `clientId = 0` (`expiresAtMs = 70`), step 3 keeps `effectiveTimeMs = 50` and rejects client `1`, step 4 keeps `effectiveTimeMs = 50` and extends `expiresAtMs` to `75`, and step 5 rejects release at `75 >= 75` while clearing `held` to `false`.

### Scenario 3: Safe-integer clamping at clock ceiling

- **Given** `operations`:
  1. `{ op: "acquire", clientId: 9007199254740991, nowMs: 9007199254740990, ttlMs: 9007199254740991 }`
  2. `{ op: "acquire", clientId: 2, nowMs: 9007199254740991, ttlMs: 10 }`
- **Then** step 1 acquires with `expiresAtMs = 9007199254740991` and `fenceToken = 1`, and step 2 expires that lease at `9007199254740991` and rejects new acquisition because `nextExpires <= effNowMs`.
