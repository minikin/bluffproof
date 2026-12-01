# Spec 01: Idempotent Token Bucket Rate Limiter

**Status:** Draft
**Target Languages:** Rust, TypeScript, Python
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`)

## Context

Service gateways evaluate batches of quota requests against a token bucket with replay protection and a monotonic clock. Each implementation in Rust, TypeScript, and Python must match a single verified state machine so retries, clock skew, and large refill intervals produce identical decisions across languages.

## Data Model and JSON Contract

All numeric fields are unsigned integers in `0 .. 9007199254740991` (`2^53 - 1`) so JSON numbers decode without precision loss in TypeScript `number`, Rust `u64`, Python `int`, and Lean `Nat`. Intermediate products `(nowMs - lastRefillMs) * refillPerMs` can exceed `2^53 - 1` before clamping to `capacity`, so implementations must perform refill arithmetic in arbitrary precision (`Nat`, `int`, `BigInt`) or `u128` before clamping.

Field names use camelCase in JSON:

- `Config`: `{ "capacity": uint, "initialTokens": uint, "refillPerMs": uint, "initialTimeMs": uint }`
- `Request`: `{ "requestId": uint, "timestampMs": uint, "cost": uint }`
- `Outcome`: `"allowed" | "denied" | "duplicate"`
- `Decision`: `{ "requestId": uint, "outcome": Outcome, "remainingTokens": uint, "effectiveTimeMs": uint }`
- `BucketState`: `{ "tokens": uint, "lastRefillMs": uint, "seenIds": uint[] }`
- `OracleRequest`: `{ "config": Config, "requests": Request[] }`
- `OracleResponse`: `{ "finalState": BucketState, "decisions": Decision[], "allowedCount": uint, "deniedCount": uint, "duplicateCount": uint }`

## State Transition Rules

- **Rule 1 (Initial clamping):** `initState(config)` sets `tokens` to `min(config.initialTokens, config.capacity)`, sets `lastRefillMs` to `config.initialTimeMs`, and initializes `seenIds` to empty.
- **Rule 2 (Capacity upper bound):** Refill calculates `gained = (nowMs - state.lastRefillMs) * config.refillPerMs` when `nowMs > state.lastRefillMs`, clamping available tokens to `min(config.capacity, state.tokens + gained)`. Every reachable state and final state satisfies `tokens <= config.capacity`.
- **Rule 3 (Clock-skew monotonicity):** When `request.timestampMs <= state.lastRefillMs`, zero tokens refill, `lastRefillMs` does not decrease, and `effectiveTimeMs` equals the resulting `state.lastRefillMs`.
- **Rule 4 (Duplicate short-circuit idempotency):** Deduplication runs before clock evaluation and refill. If `request.requestId` is already present in `state.seenIds`, `step` returns `Outcome.duplicate` with `remainingTokens = state.tokens` and `effectiveTimeMs = state.lastRefillMs`, leaving `tokens`, `lastRefillMs`, and `seenIds` unchanged.
- **Rule 5 (Zero-cost admission):** A non-duplicate request with `cost == 0` always returns `Outcome.allowed` (even when `capacity == 0`), preserves post-refill tokens, and appends `requestId` to `seenIds`.
- **Rule 6 (Atomic denial and retryability):** A non-duplicate request with `cost > avail` returns `Outcome.denied`, keeps post-refill `tokens == avail` and `lastRefillMs == effectiveTimeMs`, and does not insert `requestId` into `seenIds`, allowing later retries of the same `requestId`.
- **Rule 7 (Exact deduction on admission):** A non-duplicate request with `cost <= avail` returns `Outcome.allowed`, sets `tokens = avail - cost` (`tokens + cost == avail`), keeps all previously seen IDs, and appends `requestId` to `seenIds`.
- **Rule 8 (Trace alignment and conservation):** `evaluate(input)` emits one `Decision` per request in input `requestId` order, and `allowedCount + deniedCount + duplicateCount == requests.length`.
- **Rule 9 (Duplicate-free seen log and count parity):** `finalState.seenIds` contains no duplicate IDs and `finalState.seenIds.length == allowedCount`.

## Acceptance Scenarios

### Scenario 1: Happy path, refill, denial, and retry

- **Given** `config = { capacity: 10, initialTokens: 4, refillPerMs: 2, initialTimeMs: 100 }`
- **When** evaluating:
  1. `{ requestId: 1, timestampMs: 102, cost: 6 }`
  2. `{ requestId: 2, timestampMs: 102, cost: 5 }`
  3. `{ requestId: 1, timestampMs: 105, cost: 1 }`
  4. `{ requestId: 2, timestampMs: 104, cost: 5 }`
- **Then**:
  - Request 1 refills `min(10, 4 + 2 * 2) = 8`, spends `6`, leaving `tokens = 2`, `effectiveTimeMs = 102`, `outcome = "allowed"`.
  - Request 2 sees `avail = 2 < 5`, returns `outcome = "denied"`, `remainingTokens = 2`, `effectiveTimeMs = 102`, and `requestId = 2` is not added to `seenIds`.
  - Request 1 replay hits `seenIds` before clock evaluation, returns `outcome = "duplicate"`, `remainingTokens = 2`, `effectiveTimeMs = 102` (clock stays at `102`).
  - Request 2 retry at `104` refills `min(10, 2 + 2 * 2) = 6`, spends `5`, leaving `tokens = 1`, `effectiveTimeMs = 104`, `outcome = "allowed"`.
  - Final state has `seenIds = [1, 2]`, `allowedCount = 2`, `deniedCount = 1`, `duplicateCount = 1`.

### Scenario 2: Initial tokens above capacity and clock skew

- **Given** `config = { capacity: 5, initialTokens: 99, refillPerMs: 3, initialTimeMs: 50 }`
- **When** evaluating `[{ requestId: 7, timestampMs: 20, cost: 5 }]`
- **Then** `initState` clamps tokens to `5`, the skewed timestamp `20 <= 50` adds `0` tokens with `effectiveTimeMs = 50`, and the request is `"allowed"` with `remainingTokens = 0`.

### Scenario 3: Zero capacity with zero-cost request and safe-integer refill clamping

- **Given** `config = { capacity: 0, initialTokens: 0, refillPerMs: 9007199254740991, initialTimeMs: 0 }`
- **When** evaluating `[{ requestId: 1, timestampMs: 9007199254740991, cost: 0 }]`
- **Then** intermediate product does not overflow or lose precision, `avail` clamps to `0`, and `cost = 0` succeeds with `outcome = "allowed"`, `remainingTokens = 0`, `seenIds = [1]`.
