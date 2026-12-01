# Spec 06: RFC 5681 AIMD Congestion Window and Exponential Backoff

**Status:** Implemented
**Module:** `formal/Specs/AimdBackoff.lean`, `src/specs/aimd_backoff.rs`, `ts/specs/aimdBackoff.ts`, `py/bluffproof_specs/specs/aimd_backoff.py`.

## Context

Transport senders pair RFC 5681 additive-increase multiplicative-decrease window control with capped exponential retry backoff. Because doubling large windows or retry delays can cross 53 bits before clamping, doubling requires widened integer arithmetic and consistent handling of inverted bounds where `minCwnd > maxCwnd` or `baseBackoffMs > maxBackoffMs`.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. `cwnd * 2` and `backoffMs * 2` widen to `Nat`, `u128`, `BigInt`, or Python `int` before clamping to `maxCwnd` or `maxBackoffMs`.

- `EventKind`: `"ack" | "loss"`
- `Config`: `{ "minCwnd": uint, "maxCwnd": uint, "initSsthresh": uint, "baseBackoffMs": uint, "maxBackoffMs": uint }`
- `AimdEvent`: `{ "kind": EventKind }`
- `SpecInput`: `{ "config": Config, "events": AimdEvent[] }`
- `AimdState`: `{ "cwnd": uint, "ssthresh": uint, "retryCount": uint, "backoffMs": uint }`
- `StepSnapshot`: `{ "kind": EventKind, "cwnd": uint, "ssthresh": uint, "retryCount": uint, "backoffMs": uint }`
- `SpecOutput`: `{ "finalState": AimdState, "steps": StepSnapshot[], "ackCount": uint, "lossCount": uint }`

## Rules

- **Rule 1 (Lower-bound clamping):** `loCwnd = min(config.minCwnd, config.maxCwnd)` and `loBackoff = min(config.baseBackoffMs, config.maxBackoffMs)`.
- **Rule 2 (Initial state):** `initState(config)` sets `cwnd = loCwnd`, `ssthresh = config.initSsthresh`, `retryCount = 0`, and `backoffMs = 0`.
- **Rule 3 (Slow start on ack):** On `"ack"` when `cwnd < ssthresh`, let `doubled = 1` if `cwnd == 0` else `cwnd * 2`. Next `cwnd` is `min(config.maxCwnd, min(ssthresh, doubled))`, leaving `ssthresh` unchanged.
- **Rule 4 (Congestion avoidance on ack):** On `"ack"` when `cwnd >= ssthresh`, `cwnd` becomes `min(config.maxCwnd, cwnd + 1)` leaving `ssthresh` unchanged.
- **Rule 5 (Ack resets backoff):** Every `"ack"` sets `retryCount = 0` and `backoffMs = 0`.
- **Rule 6 (Loss backoff and window drop):** On `"loss"`, `ssthresh` becomes `max(loCwnd, cwnd / 2)` (floor division), `cwnd` becomes `loCwnd`, and `retryCount` increments by `1`. If prior `retryCount == 0`, `backoffMs = loBackoff`. Otherwise `backoffMs = min(config.maxBackoffMs, backoffMs * 2)`.
- **Rule 7 (Bounds and trace accounting):** Every reachable state holds `loCwnd <= cwnd <= config.maxCwnd` and `backoffMs <= config.maxBackoffMs`, and `steps` preserves input order with `ackCount + lossCount == events.length`.

## Acceptance tests

### Scenario: Slow start, congestion avoidance, consecutive losses, and recovery

```text
Given config = { minCwnd: 2, maxCwnd: 12, initSsthresh: 7, baseBackoffMs: 100, maxBackoffMs: 350 }
When  evaluating [ack, ack, ack, ack, loss, loss, loss, ack]
Then  the first three acks set cwnd to 4, 7, 8 (retryCount = 0)
And   the fourth ack reaches cwnd = 9
And   three losses set ssthresh to 4, 2, 2, keep cwnd = 2, and step backoffMs to 100, 200, 350
And   the final ack resets retryCount = 0, backoffMs = 0, advances cwnd = 3
And   ackCount = 5, lossCount = 3
```

### Scenario: Clamped lower bounds above upper caps

```text
Given config = { minCwnd: 20, maxCwnd: 5, initSsthresh: 4, baseBackoffMs: 900, maxBackoffMs: 150 }
When  evaluating [loss, ack]
Then  initState sets cwnd = 5
And   loss sets ssthresh = 5, retryCount = 1, backoffMs = 150
And   ack resets retryCount = 0, backoffMs = 0, keeping cwnd = 5
```
