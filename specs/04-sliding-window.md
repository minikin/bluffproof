# Spec 04: Integer-Scaled Sliding Window Counter

**Status:** Implemented
**Module:** `formal/Specs/SlidingWindow.lean`, `src/specs/sliding_window.rs`, `ts/specs/slidingWindow.ts`, `py/bluffproof_specs/specs/sliding_window.py`.

## Context

Sliding window rate limiters approximate a rolling window by weighting the previous window's count by the remaining overlap fraction of the current window. Scaling weights to integer basis points (`10000`) with floor division avoids floating-point rounding drift across languages.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. Products `(prevCount * (windowMs - elapsed) * 10000) / windowMs + curCount * 10000` and `maxWeight * 10000` must use `Nat`, `u128`, `BigInt`, or Python `int`, while wire decisions expose `weightedBpsCapped = min(weighted, 9007199254740991)` and `weightedExceededSafe = (weighted > 9007199254740991)`.

- `Config`: `{ "windowMs": uint, "maxWeight": uint }`
- `Request`: `{ "timestampMs": uint, "cost": uint }`
- `Outcome`: `"allowed" | "denied"`
- `WindowState`: `{ "prevCount": uint, "curCount": uint, "windowStart": uint }`
- `Decision`: `{ "timestampMs": uint, "cost": uint, "outcome": Outcome, "prevCount": uint, "curCount": uint, "windowStart": uint, "weightedBpsCapped": uint, "weightedExceededSafe": bool }`
- `SpecInput`: `{ "config": Config, "requests": Request[] }`
- `SpecOutput`: `{ "finalState": WindowState, "decisions": Decision[], "allowedCount": uint, "deniedCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState` sets `prevCount = 0`, `curCount = 0`, and `windowStart = 0`.
- **Rule 2 (Zero-width window):** When `config.windowMs == 0`, `elapsed` and previous-window weight are `0`. If `timestampMs <= state.windowStart`, state stays unchanged. If `timestampMs > state.windowStart`, `prevCount` and `curCount` reset to `0` and `windowStart = timestampMs`.
- **Rule 3 (Backward clock skew):** When `config.windowMs > 0` and `timestampMs < state.windowStart`, state stays unchanged and `elapsed = 0`.
- **Rule 4 (Window rotation):** When `config.windowMs > 0` and `timestampMs >= state.windowStart`, let `delta = timestampMs - state.windowStart`, `steps = delta / config.windowMs`, and `elapsed = delta % config.windowMs`. For `steps == 0`, counters stay unchanged. For `steps == 1`, `prevCount = state.curCount`, `curCount = 0`, and `windowStart = state.windowStart + config.windowMs`. For `steps >= 2`, `prevCount = 0`, `curCount = 0`, and `windowStart = state.windowStart + steps * config.windowMs`.
- **Rule 5 (Basis-point weight):** After rotation, `weighted = (prevCount * (config.windowMs - elapsed) * 10000) / config.windowMs + curCount * 10000` via floor division when `config.windowMs > 0`, or `curCount * 10000` when `config.windowMs == 0`.
- **Rule 6 (Admission):** If `weighted + request.cost * 10000 <= config.maxWeight * 10000`, emit `Outcome.allowed` and add `request.cost` to `curCount`. Otherwise emit `Outcome.denied` keeping the rotated state.
- **Rule 7 (Monotonicity and bounds):** `windowStart` never decreases, reachable states keep `prevCount <= config.maxWeight` and `curCount <= config.maxWeight`, and `allowedCount + deniedCount == requests.length`.

## Acceptance tests

### Scenario: Fractional floor division, denial, and multi-window skip

```text
Given config = { windowMs: 7, maxWeight: 5 }
When  evaluating:
      1. { timestampMs: 2, cost: 3 }
      2. { timestampMs: 9, cost: 2 }
      3. { timestampMs: 10, cost: 3 }
      4. { timestampMs: 25, cost: 5 }
Then  request 1 admits cost 3 in window 0 (curCount = 3)
And   request 2 rotates 1 window to windowStart = 7, prevCount = 3, elapsed = 2
      with weighted = (3 * 5 * 10000) / 7 = 21428, and admits cost 2 (curCount = 2)
And   request 3 at elapsed = 3 computes weighted = 37142 and denies cost 3 (67142 > 50000)
And   request 4 skips 2 windows to windowStart = 21 with prevCount = 0, admits 5
And   allowedCount = 3, deniedCount = 1, finalState = { prevCount: 0, curCount: 5, windowStart: 21 }
```

### Scenario: Backward clock skew and boundary equality

```text
Given config = { windowMs: 100, maxWeight: 10 }
When  evaluating [{ timestampMs: 150, cost: 4 }, { timestampMs: 80, cost: 7 }, { timestampMs: 150, cost: 6 }]
Then  request 1 advances to windowStart = 100 and admits 4
And   request 2 (80 < 100) keeps windowStart = 100, elapsed = 0, and denies 7
And   request 3 admits 6, reaching curCount = 10
```

### Scenario: Wide basis-point scaling without overflow

```text
Given config = { windowMs: 9007199254740991, maxWeight: 9007199254740991 }
When  evaluating [{ timestampMs: 1, cost: 9007199254740991 }, { timestampMs: 9007199254740991, cost: 1 }]
Then  request 1 admits 9007199254740991
And   request 2 rotates to windowStart = 9007199254740991 with weighted = 9007199254740991 * 10000
And   decision 2 reports weightedBpsCapped = 9007199254740991, weightedExceededSafe = true, outcome = "denied"
```
