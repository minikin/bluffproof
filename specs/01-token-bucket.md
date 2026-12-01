# Spec 01: Idempotent Token Bucket Rate Limiter

**Status:** Implemented
**Module:** `formal/Specs/TokenBucket.lean`, `src/lib.rs`, `ts/tokenBucket.ts`, `py/bluffproof_specs/__init__.py`.

## Context

Quota gateways evaluate request batches against a token bucket with replay deduplication and a monotonic clock. Deduplication runs before timestamp comparison so replaying a processed `requestId` does not advance the clock or refill tokens. Denied requests leave `seenIds` untouched so callers can retry the same `requestId` after capacity refills.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. `(nowMs - lastRefillMs) * refillPerMs` can exceed `2^53 - 1` before clamping to `capacity`, so refill math widens to `Nat`, `u128`, `BigInt`, or Python `int`.

- `Config`: `{ "capacity": uint, "initialTokens": uint, "refillPerMs": uint, "initialTimeMs": uint }`
- `Request`: `{ "requestId": uint, "timestampMs": uint, "cost": uint }`
- `Outcome`: `"allowed" | "denied" | "duplicate"`
- `Decision`: `{ "requestId": uint, "outcome": Outcome, "remainingTokens": uint, "effectiveTimeMs": uint }`
- `BucketState`: `{ "tokens": uint, "lastRefillMs": uint, "seenIds": uint[] }`
- `OracleRequest`: `{ "config": Config, "requests": Request[] }`
- `OracleResponse`: `{ "finalState": BucketState, "decisions": Decision[], "allowedCount": uint, "deniedCount": uint, "duplicateCount": uint }`

## Rules

- **Rule 1 (Initial clamping):** `initState(config)` sets `tokens` to `min(config.initialTokens, config.capacity)`, sets `lastRefillMs` to `config.initialTimeMs`, and leaves `seenIds` empty.
- **Rule 2 (Capacity bound):** When `nowMs > state.lastRefillMs`, refill computes `gained = (nowMs - state.lastRefillMs) * config.refillPerMs` and clamps available tokens to `min(config.capacity, state.tokens + gained)`. Every reachable state satisfies `tokens <= config.capacity`.
- **Rule 3 (Clock monotonicity):** When `request.timestampMs <= state.lastRefillMs`, zero tokens refill, `lastRefillMs` stays fixed, and `effectiveTimeMs` equals `state.lastRefillMs`.
- **Rule 4 (Replay short-circuit):** Deduplication runs before refill. If `request.requestId` is in `state.seenIds`, `step` emits `Outcome.duplicate` with `remainingTokens = state.tokens` and `effectiveTimeMs = state.lastRefillMs`, leaving state unchanged.
- **Rule 5 (Zero-cost admission):** A fresh request with `cost == 0` always returns `Outcome.allowed` (including when `capacity == 0`), keeps post-refill tokens, and appends `requestId` to `seenIds`.
- **Rule 6 (Denial without poison):** A fresh request with `cost > avail` returns `Outcome.denied`, stores post-refill `tokens = avail` and `lastRefillMs = effectiveTimeMs`, and omits `requestId` from `seenIds` so retries can succeed later.
- **Rule 7 (Admission deduction):** A fresh request with `cost <= avail` returns `Outcome.allowed`, sets `tokens = avail - cost`, keeps prior IDs, and appends `requestId` to `seenIds`.
- **Rule 8 (Conservation and parity):** `evaluate(input)` emits one `Decision` per request in input order. `finalState.seenIds` has no duplicates, `finalState.seenIds.length == allowedCount`, and `allowedCount + deniedCount + duplicateCount == requests.length`.

## Acceptance tests

### Scenario: Refill with replay and retry

```text
Given config = { capacity: 10, initialTokens: 4, refillPerMs: 2, initialTimeMs: 100 }
When  evaluating:
      1. { requestId: 1, timestampMs: 102, cost: 6 }
      2. { requestId: 2, timestampMs: 102, cost: 5 }
      3. { requestId: 1, timestampMs: 105, cost: 1 }
      4. { requestId: 2, timestampMs: 104, cost: 5 }
Then  request 1 refills to 8, spends 6 -> "allowed", remainingTokens = 2, effectiveTimeMs = 102
And   request 2 sees avail = 2 < 5 -> "denied", remainingTokens = 2, requestId 2 omitted from seenIds
And   request 1 replay hits seenIds before clock advance -> "duplicate", effectiveTimeMs = 102
And   request 2 retry at 104 refills to 6, spends 5 -> "allowed", remainingTokens = 1, effectiveTimeMs = 104
And   finalState.seenIds = [1, 2], allowedCount = 2, deniedCount = 1, duplicateCount = 1
```

### Scenario: Initial tokens above capacity and backward timestamp

```text
Given config = { capacity: 5, initialTokens: 99, refillPerMs: 3, initialTimeMs: 50 }
When  evaluating [{ requestId: 7, timestampMs: 20, cost: 5 }]
Then  initState clamps tokens to 5
And   timestampMs 20 <= 50 adds 0 tokens and keeps effectiveTimeMs = 50
And   outcome = "allowed", remainingTokens = 0
```

### Scenario: Zero capacity with zero cost and wide refill clamping

```text
Given config = { capacity: 0, initialTokens: 0, refillPerMs: 9007199254740991, initialTimeMs: 0 }
When  evaluating [{ requestId: 1, timestampMs: 9007199254740991, cost: 0 }]
Then  intermediate refill math does not overflow or lose precision
And   avail clamps to 0, cost = 0 emits "allowed", remainingTokens = 0, seenIds = [1]
```
