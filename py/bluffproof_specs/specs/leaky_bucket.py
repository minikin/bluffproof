from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "leaky-bucket"

Outcome = Literal["accepted", "overflow"]

_TOP_KEYS = frozenset({"config", "ops"})
_CONFIG_KEYS = frozenset({"capacity", "leakPerMs", "initialTimeMs"})
_OP_KEYS = frozenset({"id", "timestampMs", "amount"})

@dataclass(frozen=True, slots=True)
class Config:
    capacity: int
    leak_per_ms: int
    initial_time_ms: int

@dataclass(frozen=True, slots=True)
class Op:
    id: int
    timestamp_ms: int
    amount: int

@dataclass(frozen=True, slots=True)
class BucketState:
    queue: int
    last_leak_ms: int

@dataclass(frozen=True, slots=True)
class Decision:
    id: int
    outcome: Outcome
    queue_after: int
    effective_time_ms: int

def init_state(config: Config) -> BucketState:
    return BucketState(queue=0, last_leak_ms=config.initial_time_ms)

def drain(config: Config, state: BucketState, now_ms: int) -> tuple[int, int]:
    if now_ms <= state.last_leak_ms:
        return (state.queue, state.last_leak_ms)
    elapsed = now_ms - state.last_leak_ms
    leaked = elapsed * config.leak_per_ms
    return (max(0, state.queue - leaked), now_ms)

def step(config: Config, state: BucketState, op: Op) -> tuple[BucketState, Decision]:
    drained, effective_time_ms = drain(config, state, op.timestamp_ms)
    if drained + op.amount <= config.capacity:
        queue_after = drained + op.amount
        return (
            BucketState(queue=queue_after, last_leak_ms=effective_time_ms),
            Decision(
                id=op.id,
                outcome="accepted",
                queue_after=queue_after,
                effective_time_ms=effective_time_ms,
            ),
        )
    return (
        BucketState(queue=drained, last_leak_ms=effective_time_ms),
        Decision(
            id=op.id,
            outcome="overflow",
            queue_after=drained,
            effective_time_ms=effective_time_ms,
        ),
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    cfg_raw = check_dict_keys(top["config"], _CONFIG_KEYS, "config")
    ops_raw = top["ops"]
    if not isinstance(ops_raw, list):
        raise ValueError("ops must be a list")

    cfg = Config(
        capacity=require_safe_uint("config.capacity", cfg_raw["capacity"]),
        leak_per_ms=require_safe_uint("config.leakPerMs", cfg_raw["leakPerMs"]),
        initial_time_ms=require_safe_uint("config.initialTimeMs", cfg_raw["initialTimeMs"]),
    )
    ops: list[Op] = []
    for idx, item in enumerate(ops_raw):
        item_dict = check_dict_keys(item, _OP_KEYS, f"ops[{idx}]")
        ops.append(
            Op(
                id=require_safe_uint("op.id", item_dict["id"]),
                timestamp_ms=require_safe_uint("op.timestampMs", item_dict["timestampMs"]),
                amount=require_safe_uint("op.amount", item_dict["amount"]),
            )
        )

    state = init_state(cfg)
    decisions: list[Decision] = []
    accepted_count = 0
    overflow_count = 0
    for op in ops:
        state, dec = step(cfg, state, op)
        if dec.outcome == "accepted":
            accepted_count += 1
        else:
            overflow_count += 1
        decisions.append(dec)

    return {
        "finalState": {
            "queue": state.queue,
            "lastLeakMs": state.last_leak_ms,
        },
        "decisions": [
            {
                "id": d.id,
                "outcome": d.outcome,
                "queueAfter": d.queue_after,
                "effectiveTimeMs": d.effective_time_ms,
            }
            for d in decisions
        ],
        "acceptedCount": accepted_count,
        "overflowCount": overflow_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
