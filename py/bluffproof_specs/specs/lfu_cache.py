from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "lfu-cache"

OpKind = Literal["get", "put"]
OpOutcome = Literal[
    "hit",
    "missed",
    "updated",
    "inserted",
    "evictedAndInserted",
    "ignored",
]

_TOP_KEYS = frozenset({"capacity", "ops"})
_OP_KEYS = frozenset({"kind", "key", "value"})
_VALID_KINDS = frozenset({"get", "put"})

@dataclass(frozen=True, slots=True)
class CacheOp:
    kind: OpKind
    key: int
    value: int

@dataclass(frozen=True, slots=True)
class CacheEntry:
    key: int
    value: int
    freq: int
    seq: int

def _evict_better(cand: CacheEntry, cur: CacheEntry) -> bool:
    return cand.freq < cur.freq or (cand.freq == cur.freq and cand.seq < cur.seq)

def _find_victim_key(entries: list[CacheEntry]) -> int | None:
    if not entries:
        return None
    best = entries[0]
    for entry in entries[1:]:
        if _evict_better(entry, best):
            best = entry
    return best.key

def _entry_to_dict(entry: CacheEntry) -> dict[str, int]:
    return {
        "key": entry.key,
        "value": entry.value,
        "freq": entry.freq,
        "seq": entry.seq,
    }

def _step_get(entries: list[CacheEntry], seq: int, key: int) -> tuple[list[CacheEntry], int, dict[str, object]]:
    for idx, entry in enumerate(entries):
        if entry.key == key:
            next_seq = seq + 1
            updated = CacheEntry(key=entry.key, value=entry.value, freq=entry.freq + 1, seq=next_seq)
            next_entries = list(entries)
            next_entries[idx] = updated
            return (
                next_entries,
                next_seq,
                {
                    "kind": "get",
                    "key": key,
                    "outcome": "hit",
                    "foundValue": entry.value,
                    "evictedKey": None,
                    "cacheLen": len(next_entries),
                },
            )
    return (
        entries,
        seq,
        {
            "kind": "get",
            "key": key,
            "outcome": "missed",
            "foundValue": None,
            "evictedKey": None,
            "cacheLen": len(entries),
        },
    )

def _step_put(
    capacity: int, entries: list[CacheEntry], seq: int, key: int, value: int
) -> tuple[list[CacheEntry], int, dict[str, object]]:
    if capacity == 0:
        return (
            entries,
            seq,
            {
                "kind": "put",
                "key": key,
                "outcome": "ignored",
                "foundValue": None,
                "evictedKey": None,
                "cacheLen": len(entries),
            },
        )

    next_seq = seq + 1
    for idx, entry in enumerate(entries):
        if entry.key == key:
            updated = CacheEntry(key=key, value=value, freq=entry.freq + 1, seq=next_seq)
            next_entries = list(entries)
            next_entries[idx] = updated
            return (
                next_entries,
                next_seq,
                {
                    "kind": "put",
                    "key": key,
                    "outcome": "updated",
                    "foundValue": None,
                    "evictedKey": None,
                    "cacheLen": len(next_entries),
                },
            )

    new_entry = CacheEntry(key=key, value=value, freq=1, seq=next_seq)
    if len(entries) < capacity:
        next_entries = [*entries, new_entry]
        return (
            next_entries,
            next_seq,
            {
                "kind": "put",
                "key": key,
                "outcome": "inserted",
                "foundValue": None,
                "evictedKey": None,
                "cacheLen": len(next_entries),
            },
        )

    victim_key = _find_victim_key(entries)
    if victim_key is not None:
        next_entries = [e for e in entries if e.key != victim_key] + [new_entry]
        return (
            next_entries,
            next_seq,
            {
                "kind": "put",
                "key": key,
                "outcome": "evictedAndInserted",
                "foundValue": None,
                "evictedKey": victim_key,
                "cacheLen": len(next_entries),
            },
        )

    return (
        entries,
        seq,
        {
            "kind": "put",
            "key": key,
            "outcome": "ignored",
            "foundValue": None,
            "evictedKey": None,
            "cacheLen": 0,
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
        item_dict = check_dict_keys(item, _OP_KEYS, f"ops[{idx}]")
        kind_raw = item_dict["kind"]
        if not isinstance(kind_raw, str) or kind_raw not in _VALID_KINDS:
            raise ValueError(f"ops[{idx}].kind must be get or put")
        kind: OpKind = kind_raw  # type: ignore[assignment]
        ops.append(
            CacheOp(
                kind=kind,
                key=require_safe_uint(f"ops[{idx}].key", item_dict["key"]),
                value=require_safe_uint(f"ops[{idx}].value", item_dict["value"]),
            )
        )

    entries: list[CacheEntry] = []
    seq = 0
    steps: list[dict[str, object]] = []
    hit_count = 0
    miss_count = 0
    eviction_count = 0

    for op in ops:
        if op.kind == "get":
            entries, seq, rec = _step_get(entries, seq, op.key)
        else:
            entries, seq, rec = _step_put(capacity, entries, seq, op.key, op.value)
        outcome = rec["outcome"]
        if outcome == "hit":
            hit_count += 1
        elif outcome == "missed":
            miss_count += 1
        elif outcome == "evictedAndInserted":
            eviction_count += 1
        steps.append(rec)

    return {
        "finalEntries": [_entry_to_dict(e) for e in entries],
        "finalLen": len(entries),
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
