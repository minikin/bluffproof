from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "pn-counter"

PnOpKind = Literal["increment", "decrement", "merge"]
StepOutcome = Literal["applied", "rejected"]

_TOP_KEYS = frozenset({"initial", "operations"})
_STATE_KEYS = frozenset({"p", "n"})
_OP_KEYS = frozenset({"op", "replica", "delta", "peer"})
_VALID_OPS = frozenset({"increment", "decrement", "merge"})

@dataclass(frozen=True, slots=True)
class PnState:
    p: tuple[int, ...]
    n: tuple[int, ...]

@dataclass(frozen=True, slots=True)
class PnOp:
    op: PnOpKind
    replica: int
    delta: int
    peer: PnState

@dataclass(frozen=True, slots=True)
class PnStep:
    op: PnOpKind
    outcome: StepOutcome
    state: PnState
    pos_sum: int
    neg_sum: int
    is_negative: bool
    magnitude: int

def merge_vec(a: tuple[int, ...] | list[int], b: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    length = max(len(a), len(b))
    out: list[int] = []
    for i in range(length):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out.append(max(va, vb))
    return tuple(out)

def merge_state(a: PnState, b: PnState) -> PnState:
    return PnState(p=merge_vec(a.p, b.p), n=merge_vec(a.n, b.n))

def clamped_sum(vec: tuple[int, ...] | list[int]) -> int:
    return min(MAX_SAFE_INT, sum(vec))

def _view_state(state: PnState) -> tuple[int, int, bool, int]:
    pos_sum = clamped_sum(state.p)
    neg_sum = clamped_sum(state.n)
    if neg_sum > pos_sum:
        return pos_sum, neg_sum, True, neg_sum - pos_sum
    return pos_sum, neg_sum, False, pos_sum - neg_sum

def _increment_vec(vec: tuple[int, ...], replica: int, delta: int) -> tuple[tuple[int, ...], bool]:
    if replica < len(vec):
        mutable = list(vec)
        mutable[replica] = min(MAX_SAFE_INT, mutable[replica] + delta)
        return tuple(mutable), True
    return vec, False

def _make_step(op: PnOpKind, outcome: StepOutcome, state: PnState) -> PnStep:
    pos_sum, neg_sum, is_negative, magnitude = _view_state(state)
    return PnStep(
        op=op,
        outcome=outcome,
        state=state,
        pos_sum=pos_sum,
        neg_sum=neg_sum,
        is_negative=is_negative,
        magnitude=magnitude,
    )

def step(state: PnState, op: PnOp) -> tuple[PnState, PnStep]:
    if op.op == "increment":
        next_p, applied = _increment_vec(state.p, op.replica, op.delta)
        next_state = PnState(p=next_p, n=state.n)
        outcome: StepOutcome = "applied" if applied else "rejected"
        return next_state, _make_step(op.op, outcome, next_state)
    if op.op == "decrement":
        next_n, applied = _increment_vec(state.n, op.replica, op.delta)
        next_state = PnState(p=state.p, n=next_n)
        outcome = "applied" if applied else "rejected"
        return next_state, _make_step(op.op, outcome, next_state)
    next_state = merge_state(state, op.peer)
    return next_state, _make_step(op.op, "applied", next_state)

def _require_uint_list(raw: object, ctx: str) -> tuple[int, ...]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx} must be a list")
    return tuple(require_safe_uint(f"{ctx}[{idx}]", val) for idx, val in enumerate(raw))

def _parse_state(raw: object, ctx: str) -> PnState:
    obj = check_dict_keys(raw, _STATE_KEYS, ctx)
    return PnState(
        p=_require_uint_list(obj["p"], f"{ctx}.p"),
        n=_require_uint_list(obj["n"], f"{ctx}.n"),
    )

def _state_to_json(state: PnState) -> dict[str, object]:
    return {"p": list(state.p), "n": list(state.n)}

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    initial = _parse_state(top["initial"], "initial")
    ops_raw = top["operations"]
    if not isinstance(ops_raw, list):
        raise ValueError("operations must be a list")

    ops: list[PnOp] = []
    for idx, item in enumerate(ops_raw):
        item_dict = check_dict_keys(item, _OP_KEYS, f"operations[{idx}]")
        op_kind = item_dict["op"]
        if not isinstance(op_kind, str) or op_kind not in _VALID_OPS:
            raise ValueError(f"operations[{idx}].op must be increment, decrement, or merge")
        kind: PnOpKind = op_kind  # type: ignore[assignment]
        ops.append(
            PnOp(
                op=kind,
                replica=require_safe_uint(f"operations[{idx}].replica", item_dict["replica"]),
                delta=require_safe_uint(f"operations[{idx}].delta", item_dict["delta"]),
                peer=_parse_state(item_dict["peer"], f"operations[{idx}].peer"),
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
                "state": _state_to_json(rec.state),
                "posSum": rec.pos_sum,
                "negSum": rec.neg_sum,
                "isNegative": rec.is_negative,
                "magnitude": rec.magnitude,
            }
        )

    pos_sum, neg_sum, is_negative, magnitude = _view_state(state)
    return {
        "finalState": _state_to_json(state),
        "posSum": pos_sum,
        "negSum": neg_sum,
        "isNegative": is_negative,
        "magnitude": magnitude,
        "steps": steps,
        "appliedCount": applied_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
