from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "lru-cache"

CacheOpKind = Literal["get", "put"]
StepOutcome = Literal["hit", "miss", "inserted", "updated", "evicted", "ignored"]

_TOP_KEYS = frozenset({"capacity", "ops"})
_OP_KEYS = frozenset({"kind", "key", "value"})
_VALID_KINDS = frozenset({"get", "put"})

@dataclass(frozen=True, slots=True)
class CacheOp:
    kind: CacheOpKind
    key: int
    value: int

@dataclass(frozen=True, slots=True)
class CacheEntry:
    key: int
    value: int

    def to_dict(self) -> dict[str, int]:
        return {"key": self.key, "value": self.value}

def step(
    capacity: int, entries: list[CacheEntry], op: CacheOp
) -> tuple[list[CacheEntry], dict[str, object]]:
    nxt = list(entries)
    if op.kind == "get":
        for idx, entry in enumerate(nxt):
            if entry.key == op.key:
                found = nxt.pop(idx)
                nxt.insert(0, found)
                return (
                    nxt,
                    {
                        "kind": "get",
                        "key": op.key,
                        "outcome": "hit",
                        "foundValue": found.value,
                        "evictedKey": None,
                        "orderKeys": [e.key for e in nxt],
                    },
                )
        return (
            nxt,
            {
                "kind": "get",
                "key": op.key,
                "outcome": "miss",
                "foundValue": None,
                "evictedKey": None,
                "orderKeys": [e.key for e in nxt],
            },
        )

    if capacity == 0:
        return (
            nxt,
            {
                "kind": "put",
                "key": op.key,
                "outcome": "ignored",
                "foundValue": None,
                "evictedKey": None,
                "orderKeys": [e.key for e in nxt],
            },
        )

    for idx, entry in enumerate(nxt):
        if entry.key == op.key:
            nxt.pop(idx)
            nxt.insert(0, CacheEntry(key=op.key, value=op.value))
            return (
                nxt,
                {
                    "kind": "put",
                    "key": op.key,
                    "outcome": "updated",
                    "foundValue": None,
                    "evictedKey": None,
                    "orderKeys": [e.key for e in nxt],
                },
            )

    if len(nxt) < capacity:
        nxt.insert(0, CacheEntry(key=op.key, value=op.value))
        return (
            nxt,
            {
                "kind": "put",
                "key": op.key,
                "outcome": "inserted",
                "foundValue": None,
                "evictedKey": None,
                "orderKeys": [e.key for e in nxt],
            },
        )

    evicted = nxt.pop()
    nxt.insert(0, CacheEntry(key=op.key, value=op.value))
    return (
        nxt,
        {
            "kind": "put",
            "key": op.key,
            "outcome": "evicted",
            "foundValue": None,
            "evictedKey": evicted.key,
            "orderKeys": [e.key for e in nxt],
        },
    )

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    capacity = require_safe_uint("payload.capacity", top["capacity"])
    ops_raw = top["ops"]
    if not isinstance(ops_raw, list):
        raise ValueError("ops must be a list")

    ops: list[CacheOp] = []
    for idx, item in enumerate(ops_raw):
        ctx = f"ops[{idx}]"
        op_dict = check_dict_keys(item, _OP_KEYS, ctx)
        kind_raw = op_dict["kind"]
        if not isinstance(kind_raw, str) or kind_raw not in _VALID_KINDS:
            raise ValueError(f"{ctx}.kind must be get or put")
        kind: CacheOpKind = kind_raw  # type: ignore[assignment]
        ops.append(
            CacheOp(
                kind=kind,
                key=require_safe_uint(f"{ctx}.key", op_dict["key"]),
                value=require_safe_uint(f"{ctx}.value", op_dict["value"]),
            )
        )

    entries: list[CacheEntry] = []
    steps: list[dict[str, object]] = []
    hit_count = 0
    miss_count = 0
    eviction_count = 0

    for op in ops:
        entries, rec = step(capacity, entries, op)
        outcome = rec["outcome"]
        if outcome == "hit":
            hit_count += 1
        elif outcome == "miss":
            miss_count += 1
        elif outcome == "evicted":
            eviction_count += 1
        steps.append(rec)

    return {
        "capacity": capacity,
        "entries": [e.to_dict() for e in entries],
        "orderKeys": [e.key for e in entries],
        "steps": steps,
        "hitCount": hit_count,
        "missCount": miss_count,
        "evictionCount": eviction_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
