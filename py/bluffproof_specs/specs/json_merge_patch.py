from __future__ import annotations

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "json-merge-patch"

_VALID_KINDS = frozenset({"uint", "str", "bool"})
_VALID_OPS = frozenset({"setUint", "setStr", "setBool", "deleteNull"})
_TOP_KEYS = frozenset({"target", "patch"})
_TARGET_KEYS = frozenset({"key", "kind", "uintVal", "strVal", "boolVal"})
_PATCH_KEYS = frozenset({"key", "op", "uintVal", "strVal", "boolVal"})

def _normalize_entry(entry: dict[str, object]) -> dict[str, object]:
    kind = entry["kind"]
    if kind == "uint":
        return {
            "key": entry["key"],
            "kind": "uint",
            "uintVal": entry["uintVal"],
            "strVal": "",
            "boolVal": False,
        }
    if kind == "str":
        return {
            "key": entry["key"],
            "kind": "str",
            "uintVal": 0,
            "strVal": entry["strVal"],
            "boolVal": False,
        }
    return {
        "key": entry["key"],
        "kind": "bool",
        "uintVal": 0,
        "strVal": "",
        "boolVal": entry["boolVal"],
    }

def _patch_to_entry(patch: dict[str, object]) -> dict[str, object]:
    op = patch["op"]
    if op == "setUint":
        return {
            "key": patch["key"],
            "kind": "uint",
            "uintVal": patch["uintVal"],
            "strVal": "",
            "boolVal": False,
        }
    if op == "setStr":
        return {
            "key": patch["key"],
            "kind": "str",
            "uintVal": 0,
            "strVal": patch["strVal"],
            "boolVal": False,
        }
    if op == "setBool":
        return {
            "key": patch["key"],
            "kind": "bool",
            "uintVal": 0,
            "strVal": "",
            "boolVal": patch["boolVal"],
        }
    return {
        "key": patch["key"],
        "kind": "uint",
        "uintVal": 0,
        "strVal": "",
        "boolVal": False,
    }

def _upsert_sorted(entries: list[dict[str, object]], entry: dict[str, object]) -> bool:
    key = entry["key"]
    assert isinstance(key, str)
    for idx, existing in enumerate(entries):
        existing_key = existing["key"]
        assert isinstance(existing_key, str)
        if key < existing_key:
            entries.insert(idx, entry)
            return True
        if key == existing_key:
            entries[idx] = entry
            return False
    entries.append(entry)
    return True

def _delete_sorted(entries: list[dict[str, object]], key: str) -> bool:
    for idx, existing in enumerate(entries):
        existing_key = existing["key"]
        assert isinstance(existing_key, str)
        if key < existing_key:
            return False
        if key == existing_key:
            entries.pop(idx)
            return True
    return False

def _validate_target(raw_target: object) -> list[dict[str, object]]:
    if not isinstance(raw_target, list):
        raise ValueError("payload.target must be a list")
    out: list[dict[str, object]] = []
    for idx, item in enumerate(raw_target):
        ctx = f"target[{idx}]"
        entry = check_dict_keys(item, _TARGET_KEYS, ctx)
        key = entry["key"]
        if not isinstance(key, str):
            raise ValueError(f"{ctx}.key must be a str")
        kind = entry["kind"]
        if not isinstance(kind, str) or kind not in _VALID_KINDS:
            raise ValueError(f"{ctx}.kind must be a valid ValueKind")
        uint_val = require_safe_uint(f"{ctx}.uintVal", entry["uintVal"])
        str_val = entry["strVal"]
        if not isinstance(str_val, str):
            raise ValueError(f"{ctx}.strVal must be a str")
        bool_val = entry["boolVal"]
        if not isinstance(bool_val, bool):
            raise ValueError(f"{ctx}.boolVal must be a bool")
        out.append(
            {
                "key": key,
                "kind": kind,
                "uintVal": uint_val,
                "strVal": str_val,
                "boolVal": bool_val,
            }
        )
    return out

def _validate_patch(raw_patch: object) -> list[dict[str, object]]:
    if not isinstance(raw_patch, list):
        raise ValueError("payload.patch must be a list")
    out: list[dict[str, object]] = []
    for idx, item in enumerate(raw_patch):
        ctx = f"patch[{idx}]"
        entry = check_dict_keys(item, _PATCH_KEYS, ctx)
        key = entry["key"]
        if not isinstance(key, str):
            raise ValueError(f"{ctx}.key must be a str")
        op = entry["op"]
        if not isinstance(op, str) or op not in _VALID_OPS:
            raise ValueError(f"{ctx}.op must be a valid PatchOp")
        uint_val = require_safe_uint(f"{ctx}.uintVal", entry["uintVal"])
        str_val = entry["strVal"]
        if not isinstance(str_val, str):
            raise ValueError(f"{ctx}.strVal must be a str")
        bool_val = entry["boolVal"]
        if not isinstance(bool_val, bool):
            raise ValueError(f"{ctx}.boolVal must be a bool")
        out.append(
            {
                "key": key,
                "op": op,
                "uintVal": uint_val,
                "strVal": str_val,
                "boolVal": bool_val,
            }
        )
    return out

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    target = _validate_target(top["target"])
    patch_list = _validate_patch(top["patch"])

    entries: list[dict[str, object]] = []
    for item in target:
        _upsert_sorted(entries, _normalize_entry(item))
    initial_entry_count = len(entries)

    traces: list[dict[str, object]] = []
    added_count = 0
    updated_count = 0
    removed_count = 0
    noop_delete_count = 0

    for patch in patch_list:
        key = patch["key"]
        op = patch["op"]
        assert isinstance(key, str)
        assert isinstance(op, str)
        if op == "deleteNull":
            if _delete_sorted(entries, key):
                removed_count += 1
                outcome = "removed"
            else:
                noop_delete_count += 1
                outcome = "noopDelete"
        elif _upsert_sorted(entries, _patch_to_entry(patch)):
            added_count += 1
            outcome = "added"
        else:
            updated_count += 1
            outcome = "updated"
        traces.append({"key": key, "op": op, "outcome": outcome})

    return {
        "initialEntryCount": initial_entry_count,
        "finalEntries": entries,
        "finalEntryCount": len(entries),
        "traces": traces,
        "addedCount": added_count,
        "updatedCount": updated_count,
        "removedCount": removed_count,
        "noopDeleteCount": noop_delete_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a dict")
    return evaluate(parsed)
