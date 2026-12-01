from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "gcra"

Outcome = Literal["allowed", "denied"]

_TOP_KEYS = frozenset({"config", "requests"})
_CONFIG_KEYS = frozenset({"emissionInterval", "delayTolerance"})
_REQUEST_KEYS = frozenset({"timestampMs", "cost"})

@dataclass(frozen=True, slots=True)
class Config:
    emission_interval: int
    delay_tolerance: int

@dataclass(frozen=True, slots=True)
class Request:
    timestamp_ms: int
    cost: int

@dataclass(frozen=True, slots=True)
class Decision:
    timestamp_ms: int
    cost: int
    outcome: Outcome
    tat_capped: int
    tat_overflowed: bool

def _wire_state(tat: int) -> dict[str, object]:
    return {
        "tatCapped": min(tat, MAX_SAFE_INT),
        "tatOverflowed": tat > MAX_SAFE_INT,
    }

def step(config: Config, tat: int, request: Request) -> tuple[int, Decision]:
    base = max(request.timestamp_ms, tat)
    if request.timestamp_ms + config.delay_tolerance >= base:
        next_tat = base + request.cost * config.emission_interval
        return (
            next_tat,
            Decision(
                timestamp_ms=request.timestamp_ms,
                cost=request.cost,
                outcome="allowed",
                tat_capped=min(next_tat, MAX_SAFE_INT),
                tat_overflowed=next_tat > MAX_SAFE_INT,
            ),
        )
    return (
        tat,
        Decision(
            timestamp_ms=request.timestamp_ms,
            cost=request.cost,
            outcome="denied",
            tat_capped=min(tat, MAX_SAFE_INT),
            tat_overflowed=tat > MAX_SAFE_INT,
        ),
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg_raw = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    reqs_raw = top["requests"]
    if not isinstance(reqs_raw, list):
        raise ValueError("requests must be a list")

    cfg = Config(
        emission_interval=require_safe_uint(
            "config.emissionInterval", cfg_raw["emissionInterval"]
        ),
        delay_tolerance=require_safe_uint(
            "config.delayTolerance", cfg_raw["delayTolerance"]
        ),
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

    tat = 0
    decisions: list[Decision] = []
    allowed_count = 0
    denied_count = 0
    for req in reqs:
        tat, dec = step(cfg, tat, req)
        if dec.outcome == "allowed":
            allowed_count += 1
        else:
            denied_count += 1
        decisions.append(dec)

    return {
        "finalState": _wire_state(tat),
        "decisions": [
            {
                "timestampMs": d.timestamp_ms,
                "cost": d.cost,
                "outcome": d.outcome,
                "tatCapped": d.tat_capped,
                "tatOverflowed": d.tat_overflowed,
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
