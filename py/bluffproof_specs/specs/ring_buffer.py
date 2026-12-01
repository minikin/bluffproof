from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "ring-buffer"

OpKind = Literal["push", "pushOverwrite", "pop"]
StepOutcome = Literal["pushed", "overwritten", "popped", "rejectedFull", "rejectedEmpty"]

_TOP_KEYS = frozenset({"capacity", "ops"})
_OP_KEYS = frozenset({"kind", "value"})
_VALID_KINDS = frozenset({"push", "pushOverwrite", "pop"})

@dataclass(frozen=True, slots=True)
class RingOp:
    kind: OpKind
    value: int

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    capacity = require_safe_uint("payload.capacity", top["capacity"])
    ops_raw = top["ops"]
    if not isinstance(ops_raw, list):
        raise ValueError("ops must be a list")

    ops: list[RingOp] = []
    for idx, item in enumerate(ops_raw):
        item_dict = check_dict_keys(item, _OP_KEYS, f"ops[{idx}]")
        kind_raw = item_dict["kind"]
        if not isinstance(kind_raw, str) or kind_raw not in _VALID_KINDS:
            raise ValueError(f"ops[{idx}].kind must be push, pushOverwrite, or pop")
        kind: OpKind = kind_raw  # type: ignore[assignment]
        ops.append(
            RingOp(
                kind=kind,
                value=require_safe_uint(f"ops[{idx}].value", item_dict["value"]),
            )
        )

    queue: deque[int] = deque()
    popped_values: list[int] = []
    dropped_values: list[int] = []
    steps: list[dict[str, object]] = []
    pushed_count = 0
    overwritten_count = 0
    popped_count = 0
    rejected_count = 0

    for op in ops:
        if op.kind == "push":
            if len(queue) < capacity:
                queue.append(op.value)
                pushed_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "pushed",
                        "hasValue": False,
                        "value": 0,
                        "len": len(queue),
                    }
                )
            else:
                rejected_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "rejectedFull",
                        "hasValue": False,
                        "value": 0,
                        "len": len(queue),
                    }
                )
        elif op.kind == "pushOverwrite":
            if capacity == 0:
                rejected_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "rejectedFull",
                        "hasValue": False,
                        "value": 0,
                        "len": len(queue),
                    }
                )
            elif len(queue) < capacity:
                queue.append(op.value)
                pushed_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "pushed",
                        "hasValue": False,
                        "value": 0,
                        "len": len(queue),
                    }
                )
            elif queue:
                oldest = queue.popleft()
                queue.append(op.value)
                dropped_values.append(oldest)
                overwritten_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "overwritten",
                        "hasValue": True,
                        "value": oldest,
                        "len": len(queue),
                    }
                )
            else:
                rejected_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "rejectedFull",
                        "hasValue": False,
                        "value": 0,
                        "len": 0,
                    }
                )
        else:
            if queue:
                oldest = queue.popleft()
                popped_values.append(oldest)
                popped_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "popped",
                        "hasValue": True,
                        "value": oldest,
                        "len": len(queue),
                    }
                )
            else:
                rejected_count += 1
                steps.append(
                    {
                        "kind": op.kind,
                        "outcome": "rejectedEmpty",
                        "hasValue": False,
                        "value": 0,
                        "len": 0,
                    }
                )

    final_items = list(queue)
    return {
        "finalItems": final_items,
        "finalLen": len(final_items),
        "poppedValues": popped_values,
        "droppedValues": dropped_values,
        "steps": steps,
        "pushedCount": pushed_count,
        "overwrittenCount": overwritten_count,
        "poppedCount": popped_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
