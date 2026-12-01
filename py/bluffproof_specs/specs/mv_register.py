from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "mv-register"
MAX_REPLICAS = 32

RegisterOpKind = Literal["write", "merge"]
StepOutcome = Literal["applied", "rejected"]

_TOP_KEYS = frozenset({"nodeCount", "initial", "operations"})
_SIBLING_KEYS = frozenset({"value", "versionClock"})
_OP_KEYS = frozenset({"kind", "replica", "value", "peer"})
_VALID_KINDS = frozenset({"write", "merge"})

@dataclass(frozen=True, order=True, slots=True)
class Sibling:
    value: int
    version_clock: tuple[int, ...]

    def to_dict(self) -> dict[str, object]:
        return {"value": self.value, "versionClock": list(self.version_clock)}

@dataclass(frozen=True, slots=True)
class RegisterOp:
    kind: RegisterOpKind
    replica: int
    value: int
    peer: tuple[Sibling, ...]

def normalize_clock(node_count: int, clock: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    return tuple(clock[i] if i < len(clock) else 0 for i in range(node_count))

def clock_le(a: tuple[int, ...], b: tuple[int, ...]) -> bool:
    return len(a) == len(b) and all(x <= y for x, y in zip(a, b))

def clock_lt(a: tuple[int, ...], b: tuple[int, ...]) -> bool:
    return clock_le(a, b) and not clock_le(b, a)

def prune_siblings(node_count: int, siblings: tuple[Sibling, ...] | list[Sibling]) -> tuple[Sibling, ...]:
    norm = [
        Sibling(value=s.value, version_clock=normalize_clock(node_count, s.version_clock))
        for s in siblings
    ]
    survivors = {
        a
        for a in norm
        if not any(clock_lt(a.version_clock, b.version_clock) for b in norm)
    }
    return tuple(sorted(survivors))

def merge_siblings(
    node_count: int, a: tuple[Sibling, ...], b: tuple[Sibling, ...]
) -> tuple[Sibling, ...]:
    return prune_siblings(node_count, (*a, *b))

def values_of(siblings: tuple[Sibling, ...]) -> list[int]:
    return sorted({s.value for s in siblings})

def _merge_all_clocks(node_count: int, siblings: tuple[Sibling, ...]) -> list[int]:
    acc = [0] * node_count
    for sib in siblings:
        norm = normalize_clock(node_count, sib.version_clock)
        for idx, coord in enumerate(norm):
            if coord > acc[idx]:
                acc[idx] = coord
    return acc

def step(
    eff_nodes: int, siblings: tuple[Sibling, ...], op: RegisterOp
) -> tuple[tuple[Sibling, ...], dict[str, object]]:
    if op.kind == "write":
        if op.replica < eff_nodes:
            base_clock = _merge_all_clocks(eff_nodes, siblings)
            if base_clock[op.replica] < MAX_SAFE_INT:
                base_clock[op.replica] += 1
                next_sib = Sibling(value=op.value, version_clock=tuple(base_clock))
                next_siblings = (next_sib,)
                return (
                    next_siblings,
                    {
                        "kind": "write",
                        "outcome": "applied",
                        "siblings": [next_sib.to_dict()],
                        "values": [op.value],
                        "siblingCount": 1,
                    },
                )
        return (
            siblings,
            {
                "kind": "write",
                "outcome": "rejected",
                "siblings": [s.to_dict() for s in siblings],
                "values": values_of(siblings),
                "siblingCount": len(siblings),
            },
        )

    next_siblings = merge_siblings(eff_nodes, siblings, op.peer)
    return (
        next_siblings,
        {
            "kind": "merge",
            "outcome": "applied",
            "siblings": [s.to_dict() for s in next_siblings],
            "values": values_of(next_siblings),
            "siblingCount": len(next_siblings),
        },
    )

def _parse_siblings(raw: object, ctx: str) -> tuple[Sibling, ...]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx} must be a list")
    out: list[Sibling] = []
    for idx, item in enumerate(raw):
        item_ctx = f"{ctx}[{idx}]"
        sib_dict = check_dict_keys(item, _SIBLING_KEYS, item_ctx)
        value = require_safe_uint(f"{item_ctx}.value", sib_dict["value"])
        raw_clock = sib_dict["versionClock"]
        if not isinstance(raw_clock, list):
            raise ValueError(f"{item_ctx}.versionClock must be a list")
        clock = tuple(
            require_safe_uint(f"{item_ctx}.versionClock[{c_idx}]", coord)
            for c_idx, coord in enumerate(raw_clock)
        )
        out.append(Sibling(value=value, version_clock=clock))
    return tuple(out)

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    node_count = require_safe_uint("payload.nodeCount", top["nodeCount"])
    initial = _parse_siblings(top["initial"], "initial")
    ops_raw = top["operations"]
    if not isinstance(ops_raw, list):
        raise ValueError("operations must be a list")

    ops: list[RegisterOp] = []
    for idx, item in enumerate(ops_raw):
        ctx = f"operations[{idx}]"
        op_dict = check_dict_keys(item, _OP_KEYS, ctx)
        kind_raw = op_dict["kind"]
        if not isinstance(kind_raw, str) or kind_raw not in _VALID_KINDS:
            raise ValueError(f"{ctx}.kind must be write or merge")
        kind: RegisterOpKind = kind_raw  # type: ignore[assignment]
        ops.append(
            RegisterOp(
                kind=kind,
                replica=require_safe_uint(f"{ctx}.replica", op_dict["replica"]),
                value=require_safe_uint(f"{ctx}.value", op_dict["value"]),
                peer=_parse_siblings(op_dict["peer"], f"{ctx}.peer"),
            )
        )

    eff_nodes = min(MAX_REPLICAS, node_count)
    siblings = prune_siblings(eff_nodes, initial)
    steps: list[dict[str, object]] = []
    applied_count = 0
    rejected_count = 0

    for op in ops:
        siblings, rec = step(eff_nodes, siblings, op)
        if rec["outcome"] == "applied":
            applied_count += 1
        else:
            rejected_count += 1
        steps.append(rec)

    return {
        "effectiveNodeCount": eff_nodes,
        "finalSiblings": [s.to_dict() for s in siblings],
        "finalValues": values_of(siblings),
        "steps": steps,
        "appliedCount": applied_count,
        "rejectedCount": rejected_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
