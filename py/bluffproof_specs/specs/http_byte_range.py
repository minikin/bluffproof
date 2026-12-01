from __future__ import annotations

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "http-byte-range"

_VALID_KINDS = frozenset({"bounds", "suffix", "open"})
_INPUT_KEYS = frozenset({"entityLen", "kind", "start", "end"})

def _mk_unsatisfiable(reason: str) -> dict[str, object]:
    return {
        "status": "unsatisfiable",
        "satisfiable": False,
        "reason": reason,
        "resolvedStart": 0,
        "resolvedEnd": 0,
        "byteLength": 0,
    }

def _mk_satisfiable(resolved_start: int, resolved_end: int) -> dict[str, object]:
    return {
        "status": "satisfiable",
        "satisfiable": True,
        "reason": "none",
        "resolvedStart": resolved_start,
        "resolvedEnd": resolved_end,
        "byteLength": resolved_end - resolved_start + 1,
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    obj = check_dict_keys(payload, _INPUT_KEYS, "payload")
    entity_len = require_safe_uint("payload.entityLen", obj["entityLen"])
    kind = obj["kind"]
    if not isinstance(kind, str) or kind not in _VALID_KINDS:
        raise ValueError(f"payload.kind must be 'bounds', 'suffix', or 'open', got {kind!r}")
    start = require_safe_uint("payload.start", obj["start"])
    end = require_safe_uint("payload.end", obj["end"])

    if kind == "bounds":
        if end < start:
            return _mk_unsatisfiable("invertedBounds")
        if entity_len == 0:
            return _mk_unsatisfiable("emptyEntity")
        if start >= entity_len:
            return _mk_unsatisfiable("startOutOfRange")
        return _mk_satisfiable(start, min(end, entity_len - 1))

    if kind == "suffix":
        if end == 0:
            return _mk_unsatisfiable("zeroSuffix")
        if entity_len == 0:
            return _mk_unsatisfiable("emptyEntity")
        resolved_start = 0 if end >= entity_len else entity_len - end
        return _mk_satisfiable(resolved_start, entity_len - 1)

    if entity_len == 0:
        return _mk_unsatisfiable("emptyEntity")
    if start >= entity_len:
        return _mk_unsatisfiable("startOutOfRange")
    return _mk_satisfiable(start, entity_len - 1)

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
