# Spec 06: RFC 5681 AIMD Congestion Window and Exponential Backoff

**Status:** Draft.
**Target Languages:** Rust, TypeScript, and Python.
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`).

## Context

Transport senders combine additive-increase multiplicative-decrease (AIMD) congestion control from RFC 5681 with capped exponential retry backoff. Every implementation in Rust, TypeScript, and Python must match one verified state machine across slow start, congestion avoidance, loss recovery, and boundary clamping.

## Wire Contract

All wire numbers are unsigned JSON integers in `0 .. 9007199254740991` (`2^53 - 1`), and all object keys use `camelCase`. Doubling calculations (`cwnd * 2` and `backoffMs * 2`) must widen to `Nat`, `u128`, `BigInt`, or `int` before clamping to `maxCwnd` or `maxBackoffMs` so intermediate products never overflow 53 bits.

- `EventKind`: `"ack" | "loss"`
- `Config`: `{ "minCwnd": uint, "maxCwnd": uint, "initSsthresh": uint, "baseBackoffMs": uint, "maxBackoffMs": uint }`
- `AimdEvent`: `{ "kind": EventKind }`
- `SpecInput`: `{ "config": Config, "events": AimdEvent[] }`
- `AimdState`: `{ "cwnd": uint, "ssthresh": uint, "retryCount": uint, "backoffMs": uint }`
- `StepSnapshot`: `{ "kind": EventKind, "cwnd": uint, "ssthresh": uint, "retryCount": uint, "backoffMs": uint }`
- `SpecOutput`: `{ "finalState": AimdState, "steps": StepSnapshot[], "ackCount": uint, "lossCount": uint }`

## Rules

- **Rule 1 (Window and backoff normalization):** Effective lower bounds clamp to upper caps via `loCwnd = min(config.minCwnd, config.maxCwnd)` and `loBackoff = min(config.baseBackoffMs, config.maxBackoffMs)`.
- **Rule 2 (Initial state):** `initState(config)` sets `cwnd = loCwnd`, `ssthresh = config.initSsthresh`, `retryCount = 0`, and `backoffMs = 0`.
- **Rule 3 (Slow start on ack):** When an `"ack"` arrives with `cwnd < ssthresh`, let `doubled = 1` if `cwnd == 0` else `cwnd * 2`. The next window is `min(config.maxCwnd, min(ssthresh, doubled))`, while `ssthresh` stays unchanged.
- **Rule 4 (Congestion avoidance on ack):** When an `"ack"` arrives with `cwnd >= ssthresh`, the window grows additively to `min(config.maxCwnd, cwnd + 1)` while `ssthresh` stays unchanged.
- **Rule 5 (Ack resets retry backoff):** Every `"ack"` resets `retryCount` to `0` and `backoffMs` to `0`.
- **Rule 6 (Multiplicative decrease on loss):** When a `"loss"` arrives, `ssthresh` updates to `max(loCwnd, cwnd / 2)` using integer floor division, and `cwnd` resets to `loCwnd`.
- **Rule 7 (Capped exponential backoff on loss):** On `"loss"`, `retryCount` increments by `1`. If prior `retryCount == 0`, `backoffMs` becomes `loBackoff`, otherwise `backoffMs` becomes `min(config.maxBackoffMs, backoffMs * 2)`.
- **Rule 8 (Invariants and trace accounting):** Every reachable state satisfies `loCwnd <= cwnd <= config.maxCwnd` and `backoffMs <= config.maxBackoffMs`. Output `steps` preserves input order with `ackCount + lossCount == events.length`.

## Acceptance Scenarios

### Scenario 1: Slow start, congestion avoidance, consecutive losses, and recovery

- **Given** `config = { minCwnd: 2, maxCwnd: 12, initSsthresh: 7, baseBackoffMs: 100, maxBackoffMs: 350 }`.
- **When** evaluating `ack, ack, ack, ack, loss, loss, loss, ack`.
- **Then**:
  - The first three acks grow `cwnd` through `4`, `7`, and `8` while `retryCount` stays `0`.
  - The fourth ack moves `cwnd` to `9` in congestion avoidance.
  - Three consecutive losses set `ssthresh` to `4` then `2`, keep `cwnd = 2`, and step `backoffMs` through `100`, `200`, and `350`.
  - The final ack resets `retryCount = 0` and `backoffMs = 0` and grows `cwnd` to `3` with `ackCount = 5` and `lossCount = 3`.

### Scenario 2: Degenerate bounds and zero window growth

- **Given** `config = { minCwnd: 20, maxCwnd: 5, initSsthresh: 4, baseBackoffMs: 900, maxBackoffMs: 150 }`.
- **When** evaluating `loss, ack`.
- **Then** `initState` clamps `cwnd` to `5`, the loss sets `ssthresh = 5`, `retryCount = 1`, and `backoffMs = 150`, and the ack resets `retryCount = 0` and `backoffMs = 0`.
