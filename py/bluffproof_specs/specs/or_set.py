from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "or-set"

OrSetOpKind = Literal["add", "remove", "merge"]
StepOutcome = Literal["applied", "rejected"]

_TOP_KEYS = frozenset({"initial", "operations"})
_STATE_KEYS = frozenset({"live", "tombstones"})
_PAIR_KEYS = frozenset({"elem", "tag"})
_OP_KEYS = frozenset({"kind", "elem", "peerLive", "peerTombstones"})
_VALID_KINDS = frozenset({"add", "remove", "merge"})

@dataclass(frozen=True, order=True, slots=True)
class TagPair:
    elem: int
    tag: int

    def to_dict(self) -> dict[str, int]:
        return {"elem": self.elem, "tag": self.tag}

@dataclass(frozen=True, slots=True)
class OrSetOp:
    kind: OrSetOpKind
    elem: int
    peer_live: tuple[TagPair, ...]
    peer_tombstones: tuple[TagPair, ...]

@dataclass(frozen=True, slots=True)
class OrSetState:
    live: tuple[TagPair, ...]
    tombstones: tuple[TagPair, ...]

def normalize_pairs(pairs: tuple[TagPair, ...] | list[TagPair]) -> tuple[TagPair, ...]:
    return tuple(sorted(set(pairs)))

def union_pairs(a: tuple[TagPair, ...], b: tuple[TagPair, ...]) -> tuple[TagPair, ...]:
    return tuple(sorted(set(a) | set(b)))

def diff_pairs(live: tuple[TagPair, ...], tombstones: tuple[TagPair, ...]) -> tuple[TagPair, ...]:
    tom_set = set(tombstones)
    return tuple(pair for pair in live if pair not in tom_set)

def elements_of(live: tuple[TagPair, ...]) -> list[int]:
    return sorted({pair.elem for pair in live})

def max_tag(state: OrSetState) -> int:
    max_live = max((pair.tag for pair in state.live), default=0)
    max_tomb = max((pair.tag for pair in state.tombstones), default=0)
    return max(max_live, max_tomb)

def merge_states(a: OrSetState, b: OrSetState) -> OrSetState:
    tombstones = union_pairs(a.tombstones, b.tombstones)
    live = diff_pairs(union_pairs(a.live, b.live), tombstones)
    return OrSetState(live=live, tombstones=tombstones)

def init_state(initial: OrSetState) -> OrSetState:
    return merge_states(initial, OrSetState(live=(), tombstones=()))

def step(state: OrSetState, op: OrSetOp) -> tuple[OrSetState, dict[str, object]]:
    if op.kind == "add":
        current_max = max_tag(state)
        if current_max < MAX_SAFE_INT:
            fresh_tag = current_max + 1
            next_live = union_pairs(state.live, (TagPair(elem=op.elem, tag=fresh_tag),))
            next_state = OrSetState(live=next_live, tombstones=state.tombstones)
            return (
                next_state,
                {
                    "kind": "add",
                    "outcome": "applied",
                    "elem": op.elem,
                    "assignedTag": fresh_tag,
                    "removedCount": 0,
                    "elements": elements_of(next_live),
                    "liveCount": len(next_live),
                    "tombstoneCount": len(next_state.tombstones),
                },
            )
        return (
            state,
            {
                "kind": "add",
                "outcome": "rejected",
                "elem": op.elem,
                "assignedTag": 0,
                "removedCount": 0,
                "elements": elements_of(state.live),
                "liveCount": len(state.live),
                "tombstoneCount": len(state.tombstones),
            },
        )

    if op.kind == "remove":
        observed = tuple(pair for pair in state.live if pair.elem == op.elem)
        if not observed:
            return (
                state,
                {
                    "kind": "remove",
                    "outcome": "rejected",
                    "elem": op.elem,
                    "assignedTag": 0,
                    "removedCount": 0,
                    "elements": elements_of(state.live),
                    "liveCount": len(state.live),
                    "tombstoneCount": len(state.tombstones),
                },
            )
        next_live = tuple(pair for pair in state.live if pair.elem != op.elem)
        next_tombstones = union_pairs(state.tombstones, observed)
        next_state = OrSetState(live=next_live, tombstones=next_tombstones)
        return (
            next_state,
            {
                "kind": "remove",
                "outcome": "applied",
                "elem": op.elem,
                "assignedTag": 0,
                "removedCount": len(observed),
                "elements": elements_of(next_live),
                "liveCount": len(next_live),
                "tombstoneCount": len(next_tombstones),
            },
        )

    next_state = merge_states(state, OrSetState(live=op.peer_live, tombstones=op.peer_tombstones))
    return (
        next_state,
        {
            "kind": "merge",
            "outcome": "applied",
            "elem": op.elem,
            "assignedTag": 0,
            "removedCount": 0,
            "elements": elements_of(next_state.live),
            "liveCount": len(next_state.live),
            "tombstoneCount": len(next_state.tombstones),
        },
    )

def _parse_pair_list(raw: object, ctx: str) -> tuple[TagPair, ...]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx} must be a list")
    pairs: list[TagPair] = []
    for idx, item in enumerate(raw):
        item_ctx = f"{ctx}[{idx}]"
        pair_dict = check_dict_keys(item, _PAIR_KEYS, item_ctx)
        elem = require_safe_uint(f"{item_ctx}.elem", pair_dict["elem"])
        tag = require_safe_uint(f"{item_ctx}.tag", pair_dict["tag"])
        pairs.append(TagPair(elem=elem, tag=tag))
    return tuple(pairs)

def _parse_state(raw: object, ctx: str) -> OrSetState:
    state_dict = check_dict_keys(raw, _STATE_KEYS, ctx)
    return OrSetState(
        live=_parse_pair_list(state_dict["live"], f"{ctx}.live"),
        tombstones=_parse_pair_list(state_dict["tombstones"], f"{ctx}.tombstones"),
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    initial = _parse_state(top["initial"], "initial")
    ops_raw = top["operations"]
    if not isinstance(ops_raw, list):
        raise ValueError("operations must be a list")

    ops: list[OrSetOp] = []
    for idx, item in enumerate(ops_raw):
        ctx = f"operations[{idx}]"
        op_dict = check_dict_keys(item, _OP_KEYS, ctx)
        kind_raw = op_dict["kind"]
        if not isinstance(kind_raw, str) or kind_raw not in _VALID_KINDS:
            raise ValueError(f"{ctx}.kind must be add, remove, or merge")
        kind: OrSetOpKind = kind_raw  # type: ignore[assignment]
        ops.append(
            OrSetOp(
                kind=kind,
                elem=require_safe_uint(f"{ctx}.elem", op_dict["elem"]),
                peer_live=_parse_pair_list(op_dict["peerLive"], f"{ctx}.peerLive"),
                peer_tombstones=_parse_pair_list(
                    op_dict["peerTombstones"], f"{ctx}.peerTombstones"
                ),
            )
        )

    state = init_state(initial)
    steps: list[dict[str, object]] = []
    applied_count = 0
    rejected_count = 0

    for op in ops:
        state, rec = step(state, op)
        if rec["outcome"] == "applied":
            applied_count += 1
        else:
            rejected_count += 1
        steps.append(rec)

    return {
        "finalState": {
            "live": [p.to_dict() for p in state.live],
            "tombstones": [p.to_dict() for p in state.tombstones],
        },
        "finalElements": elements_of(state.live),
        "steps": steps,
        "appliedCount": applied_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
