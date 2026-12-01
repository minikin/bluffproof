from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "lww-register"

LwwOpKind = Literal["write", "merge"]
StepOutcome = Literal["applied", "ignored"]

_TOP_KEYS = frozenset({"initial", "operations"})
_STATE_KEYS = frozenset({"value", "timestamp", "nodeId"})
_OP_KEYS = frozenset({"op", "value", "timestamp", "nodeId"})
_VALID_OPS = frozenset({"write", "merge"})

@dataclass(frozen=True, slots=True)
class RegisterState:
    value: int
    timestamp: int
    node_id: int

@dataclass(frozen=True, slots=True)
class LwwOp:
    op: LwwOpKind
    value: int
    timestamp: int
    node_id: int

@dataclass(frozen=True, slots=True)
class LwwStep:
    op: LwwOpKind
    outcome: StepOutcome
    state: RegisterState

def rank_gt(a: RegisterState, b: RegisterState) -> bool:
    return (a.timestamp, a.node_id, a.value) > (b.timestamp, b.node_id, b.value)

def merge(a: RegisterState, b: RegisterState) -> RegisterState:
    return b if rank_gt(b, a) else a

def step(state: RegisterState, op: LwwOp) -> tuple[RegisterState, LwwStep]:
    candidate = RegisterState(value=op.value, timestamp=op.timestamp, node_id=op.node_id)
    if rank_gt(candidate, state):
        return candidate, LwwStep(op=op.op, outcome="applied", state=candidate)
    return state, LwwStep(op=op.op, outcome="ignored", state=state)

def _parse_state(raw: object, ctx: str) -> RegisterState:
    obj = check_dict_keys(raw, _STATE_KEYS, ctx)
    return RegisterState(
        value=require_safe_uint(f"{ctx}.value", obj["value"]),
        timestamp=require_safe_uint(f"{ctx}.timestamp", obj["timestamp"]),
        node_id=require_safe_uint(f"{ctx}.nodeId", obj["nodeId"]),
    )

def _state_to_json(state: RegisterState) -> dict[str, object]:
    return {
        "value": state.value,
        "timestamp": state.timestamp,
        "nodeId": state.node_id,
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    initial = _parse_state(top["initial"], "initial")
    ops_raw = top["operations"]
    if not isinstance(ops_raw, list):
        raise ValueError("operations must be a list")

    ops: list[LwwOp] = []
    for idx, item in enumerate(ops_raw):
        item_dict = check_dict_keys(item, _OP_KEYS, f"operations[{idx}]")
        op_kind = item_dict["op"]
        if not isinstance(op_kind, str) or op_kind not in _VALID_OPS:
            raise ValueError(f"operations[{idx}].op must be write or merge")
        kind: LwwOpKind = op_kind  # type: ignore[assignment]
        ops.append(
            LwwOp(
                op=kind,
                value=require_safe_uint(f"operations[{idx}].value", item_dict["value"]),
                timestamp=require_safe_uint(f"operations[{idx}].timestamp", item_dict["timestamp"]),
                node_id=require_safe_uint(f"operations[{idx}].nodeId", item_dict["nodeId"]),
            )
        )

    state = initial
    steps: list[dict[str, object]] = []
    applied_count = 0
    ignored_count = 0

    for op in ops:
        state, rec = step(state, op)
        if rec.outcome == "applied":
            applied_count += 1
        else:
            ignored_count += 1
        steps.append(
            {
                "op": rec.op,
                "outcome": rec.outcome,
                "state": _state_to_json(rec.state),
            }
        )

    return {
        "finalState": _state_to_json(state),
        "steps": steps,
        "appliedCount": applied_count,
        "ignoredCount": ignored_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
