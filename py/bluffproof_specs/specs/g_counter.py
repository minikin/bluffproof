from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "g-counter"

CounterOpKind = Literal["increment", "merge"]
StepOutcome = Literal["applied", "rejected"]

_TOP_KEYS = frozenset({"initial", "operations"})
_OP_KEYS = frozenset({"op", "replica", "delta", "peer"})
_VALID_OPS = frozenset({"increment", "merge"})

@dataclass(frozen=True, slots=True)
class CounterOp:
    op: CounterOpKind
    replica: int
    delta: int
    peer: tuple[int, ...]

@dataclass(frozen=True, slots=True)
class CounterStep:
    op: CounterOpKind
    outcome: StepOutcome
    state: tuple[int, ...]
    value: int

def merge(a: tuple[int, ...] | list[int], b: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    length = max(len(a), len(b))
    out: list[int] = []
    for i in range(length):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out.append(max(va, vb))
    return tuple(out)

def value(state: tuple[int, ...] | list[int]) -> int:
    return min(MAX_SAFE_INT, sum(state))

def step(state: tuple[int, ...], op: CounterOp) -> tuple[tuple[int, ...], CounterStep]:
    if op.op == "increment":
        if op.replica < len(state):
            mutable = list(state)
            mutable[op.replica] = min(MAX_SAFE_INT, mutable[op.replica] + op.delta)
            next_state = tuple(mutable)
            return (
                next_state,
                CounterStep(
                    op=op.op,
                    outcome="applied",
                    state=next_state,
                    value=value(next_state),
                ),
            )
        return (
            state,
            CounterStep(
                op=op.op,
                outcome="rejected",
                state=state,
                value=value(state),
            ),
        )

    next_state = merge(state, op.peer)
    return (
        next_state,
        CounterStep(
            op=op.op,
            outcome="applied",
            state=next_state,
            value=value(next_state),
        ),
    )

def _require_uint_list(raw: object, ctx: str) -> tuple[int, ...]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx} must be a list")
    return tuple(require_safe_uint(f"{ctx}[{idx}]", val) for idx, val in enumerate(raw))

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    initial = _require_uint_list(top["initial"], "initial")
    ops_raw = top["operations"]
    if not isinstance(ops_raw, list):
        raise ValueError("operations must be a list")

    ops: list[CounterOp] = []
    for idx, item in enumerate(ops_raw):
        item_dict = check_dict_keys(item, _OP_KEYS, f"operations[{idx}]")
        op_kind = item_dict["op"]
        if not isinstance(op_kind, str) or op_kind not in _VALID_OPS:
            raise ValueError(f"operations[{idx}].op must be increment or merge")
        kind: CounterOpKind = op_kind  # type: ignore[assignment]
        ops.append(
            CounterOp(
                op=kind,
                replica=require_safe_uint(f"operations[{idx}].replica", item_dict["replica"]),
                delta=require_safe_uint(f"operations[{idx}].delta", item_dict["delta"]),
                peer=_require_uint_list(item_dict["peer"], f"operations[{idx}].peer"),
            )
        )

    state = initial
    steps: list[dict[str, object]] = []
    applied_count = 0
    rejected_count = 0

    for op in ops:
        state, rec = step(state, op)
        if rec.outcome == "applied":
            applied_count += 1
        else:
            rejected_count += 1
        steps.append(
            {
                "op": rec.op,
                "outcome": rec.outcome,
                "state": list(rec.state),
                "value": rec.value,
            }
        )

    return {
        "finalState": list(state),
        "finalValue": value(state),
        "steps": steps,
        "appliedCount": applied_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
