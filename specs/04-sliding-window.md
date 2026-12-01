# Spec 04: Integer-Scaled Sliding Window Counter

**Status:** Draft
**Target Languages:** Lean 4, Rust, TypeScript, Python
**Wire Format:** UTF-8 JSON with unsigned safe integers (`0 .. 9007199254740991`)

## Context

A sliding window counter approximates a rolling rate limit by weighting the previous fixed window count against the remaining fraction of the current window. Scaling weights to integer basis points (`10000`) eliminates floating-point rounding drift across Lean 4, Rust, TypeScript, and Python.

## Wire Contract

All numeric wire values are canonical unsigned JSON integers in `0 .. 9007199254740991` (`2^53 - 1`). Negative integers, `-0`, decimals, exponents, booleans, strings, and unknown object keys are rejected. Intermediate basis-point products can exceed `2^53 - 1`, so implementations compute `(prevCount * (windowMs - elapsed) * 10000) / windowMs + curCount * 10000` and `maxWeight * 10000` in arbitrary precision (`Nat`, `BigInt`, Python `int`) or `u128`, while wire decisions expose `weightedBpsCapped = min(weighted, 9007199254740991)` and `weightedExceededSafe = (weighted > 9007199254740991)`.

JSON fields use `camelCase`:

- `Config`: `{ "windowMs": uint, "maxWeight": uint }`
- `Request`: `{ "timestampMs": uint, "cost": uint }`
- `Outcome`: `"allowed" | "denied"`
- `WindowState`: `{ "prevCount": uint, "curCount": uint, "windowStart": uint }`
- `Decision`: `{ "timestampMs": uint, "cost": uint, "outcome": Outcome, "prevCount": uint, "curCount": uint, "windowStart": uint, "weightedBpsCapped": uint, "weightedExceededSafe": bool }`
- `SpecInput`: `{ "config": Config, "requests": Request[] }`
- `SpecOutput`: `{ "finalState": WindowState, "decisions": Decision[], "allowedCount": uint, "deniedCount": uint }`

## Rules

- **Rule 1 (Initial state):** `initState` sets `prevCount = 0`, `curCount = 0`, and `windowStart = 0`.
- **Rule 2 (Degenerate zero-width window):** When `config.windowMs == 0`, `elapsed` and the previous-window contribution are both `0`. If `timestampMs <= state.windowStart`, `prevCount`, `curCount`, and `windowStart` stay unchanged. If `timestampMs > state.windowStart`, `prevCount` and `curCount` reset to `0` and `windowStart` becomes `timestampMs`.
- **Rule 3 (Clock-skew stability):** When `config.windowMs > 0` and `timestampMs < state.windowStart`, `prevCount`, `curCount`, and `windowStart` stay unchanged with `elapsed = 0`.
- **Rule 4 (Window rotation):** When `config.windowMs > 0` and `timestampMs >= state.windowStart`, let `delta = timestampMs - state.windowStart`, `steps = delta / config.windowMs`, and `elapsed = delta % config.windowMs`. If `steps == 0`, state fields stay unchanged. If `steps == 1`, `prevCount` becomes `state.curCount`, `curCount` becomes `0`, and `windowStart` advances by `config.windowMs`. If `steps >= 2`, `prevCount` becomes `0`, `curCount` becomes `0`, and `windowStart` becomes `state.windowStart + steps * config.windowMs`.
- **Rule 5 (Basis-point weight):** After rotation, `weighted = (prevCount * (config.windowMs - elapsed) * 10000) / config.windowMs + curCount * 10000` when `config.windowMs > 0` (using floor integer division), and `weighted = curCount * 10000` when `config.windowMs == 0`.
- **Rule 6 (Admission and counter update):** If `weighted + request.cost * 10000 <= config.maxWeight * 10000`, the request returns `Outcome.allowed` and adds `request.cost` to `curCount`. Otherwise it returns `Outcome.denied` and leaves the rotated state unchanged.
- **Rule 7 (Monotonic window start and weight bound):** `windowStart` never decreases, and every reachable state satisfies `prevCount <= config.maxWeight` and `curCount <= config.maxWeight`.
- **Rule 8 (Trace accounting):** `evaluate(input)` emits one `Decision` per input request in input order, and `allowedCount + deniedCount == requests.length`.

## Acceptance Scenarios

### Scenario 1: Fractional integer division, denial, and multi-window jump

- **Given** `config = { windowMs: 7, maxWeight: 5 }`
- **When** evaluating:
  1. `{ timestampMs: 2, cost: 3 }`
  2. `{ timestampMs: 9, cost: 2 }`
  3. `{ timestampMs: 10, cost: 3 }`
  4. `{ timestampMs: 25, cost: 5 }`
- **Then**:
  - Request 1 (`t = 2`) enters window `0` with `weighted = 0`, admits `cost = 3`, and sets `curCount = 3`.
  - Request 2 (`t = 9`) rotates `1` window to `windowStart = 7`, `prevCount = 3`, `elapsed = 2`, computes `weighted = (3 * 5 * 10000) / 7 = 21428`, admits `cost = 2` (`41428 <= 50000`), and sets `curCount = 2`.
  - Request 3 (`t = 10`) has `elapsed = 3`, computes `weighted = (3 * 4 * 10000) / 7 + 20000 = 37142`, and returns `"denied"` (`67142 > 50000`) with `curCount = 2`.
  - Request 4 (`t = 25`) skips `2` windows to `windowStart = 21` with `prevCount = 0`, `curCount = 0`, and admits `cost = 5`.
  - Final output has `allowedCount = 3`, `deniedCount = 1`, and `finalState = { prevCount: 0, curCount: 5, windowStart: 21 }`.

### Scenario 2: Clock skew and boundary equality

- **Given** `config = { windowMs: 100, maxWeight: 10 }`
- **When** evaluating `[{ timestampMs: 150, cost: 4 }, { timestampMs: 80, cost: 7 }, { timestampMs: 150, cost: 6 }]`
- **Then** request 1 rotates to `windowStart = 100` and admits `4`, request 2 (`80 < 100`) keeps `windowStart = 100` and `elapsed = 0` and denies `7`, and request 3 admits `6` to reach `curCount = 10`.

### Scenario 3: Safe-integer scaling without overflow

- **Given** `config = { windowMs: 9007199254740991, maxWeight: 9007199254740991 }`
- **When** evaluating `[{ timestampMs: 1, cost: 9007199254740991 }, { timestampMs: 9007199254740991, cost: 1 }]`
- **Then** request 1 admits `9007199254740991`, and request 2 rotates to `windowStart = 9007199254740991` with `weighted = 9007199254740991 * 10000` (`weightedBpsCapped = 9007199254740991`, `weightedExceededSafe = true`) and returns `"denied"`.
