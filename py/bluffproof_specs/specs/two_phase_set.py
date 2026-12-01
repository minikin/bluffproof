from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "two-phase-set"

SetOpKind = Literal["add", "remove", "lookup", "merge"]

_TOP_KEYS = frozenset({"initial", "operations"})
_STATE_KEYS = frozenset({"addSet", "removeSet"})
_OP_KEYS = frozenset({"op", "element", "peer"})
_VALID_OPS = frozenset({"add", "remove", "lookup", "merge"})

@dataclass(frozen=True, slots=True)
class TwoPhaseState:
    add_set: tuple[int, ...]
    remove_set: tuple[int, ...]

@dataclass(frozen=True, slots=True)
class SetOp:
    op: SetOpKind
    element: int
    peer: TwoPhaseState

@dataclass(frozen=True, slots=True)
class SetStep:
    op: SetOpKind
    element: int
    present: bool
    active_count: int
    state: TwoPhaseState

def normalize_set(values: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    return tuple(sorted(set(values)))

def normalize_state(state: TwoPhaseState) -> TwoPhaseState:
    return TwoPhaseState(
        add_set=normalize_set(state.add_set),
        remove_set=normalize_set(state.remove_set),
    )

def union_set(a: tuple[int, ...] | list[int], b: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    return tuple(sorted(set(a) | set(b)))

def merge_state(a: TwoPhaseState, b: TwoPhaseState) -> TwoPhaseState:
    return TwoPhaseState(
        add_set=union_set(a.add_set, b.add_set),
        remove_set=union_set(a.remove_set, b.remove_set),
    )

def lookup(state: TwoPhaseState, element: int) -> bool:
    return element in state.add_set and element not in state.remove_set

def visible_elements(state: TwoPhaseState) -> tuple[int, ...]:
    removed = set(state.remove_set)
    return tuple(x for x in normalize_set(state.add_set) if x not in removed)

def _make_step(op: SetOpKind, element: int, state: TwoPhaseState) -> SetStep:
    return SetStep(
        op=op,
        element=element,
        present=lookup(state, element),
        active_count=len(visible_elements(state)),
        state=state,
    )

def step(state: TwoPhaseState, op: SetOp) -> tuple[TwoPhaseState, SetStep]:
    if op.op == "add":
        next_state = TwoPhaseState(
            add_set=union_set(state.add_set, (op.element,)),
            remove_set=state.remove_set,
        )
        return next_state, _make_step(op.op, op.element, next_state)
    if op.op == "remove":
        next_state = TwoPhaseState(
            add_set=state.add_set,
            remove_set=union_set(state.remove_set, (op.element,)),
        )
        return next_state, _make_step(op.op, op.element, next_state)
    if op.op == "lookup":
        return state, _make_step(op.op, op.element, state)
    next_state = merge_state(state, op.peer)
    return next_state, _make_step(op.op, op.element, next_state)

def _require_uint_list(raw: object, ctx: str) -> tuple[int, ...]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx} must be a list")
    return tuple(require_safe_uint(f"{ctx}[{idx}]", val) for idx, val in enumerate(raw))

def _parse_state(raw: object, ctx: str) -> TwoPhaseState:
    obj = check_dict_keys(raw, _STATE_KEYS, ctx)
    return TwoPhaseState(
        add_set=_require_uint_list(obj["addSet"], f"{ctx}.addSet"),
        remove_set=_require_uint_list(obj["removeSet"], f"{ctx}.removeSet"),
    )

def _state_to_json(state: TwoPhaseState) -> dict[str, object]:
    return {
        "addSet": list(state.add_set),
        "removeSet": list(state.remove_set),
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    initial = _parse_state(top["initial"], "initial")
    ops_raw = top["operations"]
    if not isinstance(ops_raw, list):
        raise ValueError("operations must be a list")

    ops: list[SetOp] = []
    for idx, item in enumerate(ops_raw):
        item_dict = check_dict_keys(item, _OP_KEYS, f"operations[{idx}]")
        op_kind = item_dict["op"]
        if not isinstance(op_kind, str) or op_kind not in _VALID_OPS:
            raise ValueError(f"operations[{idx}].op must be add, remove, lookup, or merge")
        kind: SetOpKind = op_kind  # type: ignore[assignment]
        ops.append(
            SetOp(
                op=kind,
                element=require_safe_uint(f"operations[{idx}].element", item_dict["element"]),
                peer=_parse_state(item_dict["peer"], f"operations[{idx}].peer"),
            )
        )

    state = normalize_state(initial)
    steps: list[dict[str, object]] = []
    add_count = 0
    remove_count = 0
    lookup_true_count = 0
    lookup_false_count = 0
    merge_count = 0

    for op in ops:
        state, rec = step(state, op)
        if rec.op == "add":
            add_count += 1
        elif rec.op == "remove":
            remove_count += 1
        elif rec.op == "lookup":
            if rec.present:
                lookup_true_count += 1
            else:
                lookup_false_count += 1
        else:
            merge_count += 1
        steps.append(
            {
                "op": rec.op,
                "element": rec.element,
                "present": rec.present,
                "activeCount": rec.active_count,
                "state": _state_to_json(rec.state),
            }
        )

    elements = visible_elements(state)
    return {
        "finalState": _state_to_json(state),
        "elements": list(elements),
        "size": len(elements),
        "steps": steps,
        "addCount": add_count,
        "removeCount": remove_count,
        "lookupTrueCount": lookup_true_count,
        "lookupFalseCount": lookup_false_count,
        "mergeCount": merge_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
