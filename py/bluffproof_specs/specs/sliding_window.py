from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "sliding-window"
BASIS_POINTS = 10_000

Outcome = Literal["allowed", "denied"]

_TOP_KEYS = frozenset({"config", "requests"})
_CONFIG_KEYS = frozenset({"windowMs", "maxWeight"})
_REQUEST_KEYS = frozenset({"timestampMs", "cost"})

@dataclass(frozen=True, slots=True)
class Config:
    window_ms: int
    max_weight: int

@dataclass(frozen=True, slots=True)
class Request:
    timestamp_ms: int
    cost: int

@dataclass(frozen=True, slots=True)
class WindowState:
    prev_count: int
    cur_count: int
    window_start: int

@dataclass(frozen=True, slots=True)
class Decision:
    timestamp_ms: int
    cost: int
    outcome: Outcome
    prev_count: int
    cur_count: int
    window_start: int
    weighted_bps_capped: int
    weighted_exceeded_safe: bool

def init_state() -> WindowState:
    return WindowState(prev_count=0, cur_count=0, window_start=0)

def rotate_window(
    config: Config, state: WindowState, now_ms: int
) -> tuple[WindowState, int]:
    if config.window_ms == 0:
        if now_ms <= state.window_start:
            return (state, 0)
        return (WindowState(prev_count=0, cur_count=0, window_start=now_ms), 0)
    if now_ms < state.window_start:
        return (state, 0)
    delta = now_ms - state.window_start
    steps = delta // config.window_ms
    elapsed = delta % config.window_ms
    if steps == 0:
        return (state, elapsed)
    if steps == 1:
        return (
            WindowState(
                prev_count=state.cur_count,
                cur_count=0,
                window_start=state.window_start + config.window_ms,
            ),
            elapsed,
        )
    return (
        WindowState(
            prev_count=0,
            cur_count=0,
            window_start=state.window_start + steps * config.window_ms,
        ),
        elapsed,
    )

def weighted_bps(config: Config, state: WindowState, elapsed: int) -> int:
    cur_term = state.cur_count * BASIS_POINTS
    if config.window_ms == 0:
        return cur_term
    prev_term = (state.prev_count * (config.window_ms - elapsed) * BASIS_POINTS) // config.window_ms
    return prev_term + cur_term

def step(
    config: Config, state: WindowState, request: Request
) -> tuple[WindowState, Decision]:
    rot, elapsed = rotate_window(config, state, request.timestamp_ms)
    weighted = weighted_bps(config, rot, elapsed)
    weighted_exceeded_safe = weighted > MAX_SAFE_INT
    weighted_bps_capped = min(weighted, MAX_SAFE_INT)

    if weighted + request.cost * BASIS_POINTS <= config.max_weight * BASIS_POINTS:
        next_state = WindowState(
            prev_count=rot.prev_count,
            cur_count=rot.cur_count + request.cost,
            window_start=rot.window_start,
        )
        return (
            next_state,
            Decision(
                timestamp_ms=request.timestamp_ms,
                cost=request.cost,
                outcome="allowed",
                prev_count=next_state.prev_count,
                cur_count=next_state.cur_count,
                window_start=next_state.window_start,
                weighted_bps_capped=weighted_bps_capped,
                weighted_exceeded_safe=weighted_exceeded_safe,
            ),
        )
    return (
        rot,
        Decision(
            timestamp_ms=request.timestamp_ms,
            cost=request.cost,
            outcome="denied",
            prev_count=rot.prev_count,
            cur_count=rot.cur_count,
            window_start=rot.window_start,
            weighted_bps_capped=weighted_bps_capped,
            weighted_exceeded_safe=weighted_exceeded_safe,
        ),
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg_raw = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    reqs_raw = top["requests"]
    if not isinstance(reqs_raw, list):
        raise ValueError("requests must be a list")

    cfg = Config(
        window_ms=require_safe_uint("config.windowMs", cfg_raw["windowMs"]),
        max_weight=require_safe_uint("config.maxWeight", cfg_raw["maxWeight"]),
    )
    reqs: list[Request] = []
    for idx, item in enumerate(reqs_raw):
        item_dict = check_dict_keys(item, _REQUEST_KEYS, f"requests[{idx}]")
        reqs.append(
            Request(
                timestamp_ms=require_safe_uint(
                    "request.timestampMs", item_dict["timestampMs"]
                ),
                cost=require_safe_uint("request.cost", item_dict["cost"]),
            )
        )

    state = init_state()
    decisions: list[Decision] = []
    allowed_count = 0
    denied_count = 0
    for req in reqs:
        state, dec = step(cfg, state, req)
        if dec.outcome == "allowed":
            allowed_count += 1
        else:
            denied_count += 1
        decisions.append(dec)

    return {
        "finalState": {
            "prevCount": state.prev_count,
            "curCount": state.cur_count,
            "windowStart": state.window_start,
        },
        "decisions": [
            {
                "timestampMs": d.timestamp_ms,
                "cost": d.cost,
                "outcome": d.outcome,
                "prevCount": d.prev_count,
                "curCount": d.cur_count,
                "windowStart": d.window_start,
                "weightedBpsCapped": d.weighted_bps_capped,
                "weightedExceededSafe": d.weighted_exceeded_safe,
            }
            for d in decisions
        ],
        "allowedCount": allowed_count,
        "deniedCount": denied_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
