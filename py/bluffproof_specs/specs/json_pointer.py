from __future__ import annotations

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "json-pointer"

_VALID_KINDS = frozenset({"null", "bool", "uint", "str", "arr", "obj"})
_TOP_KEYS = frozenset({"nodes", "rootIdx", "pointer", "rawTokens"})
_NODE_KEYS = frozenset({"kind", "boolVal", "uintVal", "strVal", "arrElems", "objEntries"})
_ENTRY_KEYS = frozenset({"key", "nodeIdx"})

def _escape_token(token: str) -> str:
    out: list[str] = []
    for ch in token:
        if ch == "~":
            out.append("~0")
        elif ch == "/":
            out.append("~1")
        else:
            out.append(ch)
    return "".join(out)

def _format_pointer(tokens: list[str]) -> str:
    return "".join("/" + _escape_token(tok) for tok in tokens)

def _unescape_token(raw: str) -> tuple[bool, str]:
    out: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == "~":
            if i + 1 >= n:
                return (False, "invalidEscape")
            nxt = raw[i + 1]
            if nxt == "0":
                out.append("~")
            elif nxt == "1":
                out.append("/")
            else:
                return (False, "invalidEscape")
            i += 2
        else:
            out.append(ch)
            i += 1
    return (True, "".join(out))

def _parse_pointer(pointer: str) -> tuple[bool, list[str] | str]:
    if pointer == "":
        return (True, [])
    if not pointer.startswith("/"):
        return (False, "invalidPointer")
    tokens: list[str] = []
    for part in pointer[1:].split("/"):
        ok, val = _unescape_token(part)
        if not ok:
            return (False, val)
        tokens.append(val)
    return (True, tokens)

def _resolve_array_index(token: str, arr_len: int) -> tuple[bool, int | str]:
    if token == "-":
        return (False, "notFound")
    if token == "0":
        return (True, 0) if arr_len > 0 else (False, "outOfBounds")
    if not token or not ("1" <= token[0] <= "9"):
        return (False, "invalidIndex")
    if not all("0" <= ch <= "9" for ch in token[1:]):
        return (False, "invalidIndex")
    # Compare digit count before int() so >4,300-digit valid indices resolve to outOfBounds.
    if len(token) > len(str(arr_len)):
        return (False, "outOfBounds")
    idx = int(token)
    if idx >= arr_len:
        return (False, "outOfBounds")
    return (True, idx)

def _project_failure(
    status: str,
    parsed_tokens: list[str],
    escaped_pointer: str,
    round_trip_ok: bool,
) -> dict[str, object]:
    return {
        "status": status,
        "found": False,
        "matchedNodeIdx": 0,
        "matchedKind": "null",
        "matchedBoolVal": False,
        "matchedUintVal": 0,
        "matchedStrVal": "",
        "parsedTokens": parsed_tokens,
        "escapedPointer": escaped_pointer,
        "roundTripOk": round_trip_ok,
    }

def _validate_nodes(nodes_raw: object) -> list[dict[str, object]]:
    if not isinstance(nodes_raw, list):
        raise ValueError("payload.nodes must be a list")
    nodes: list[dict[str, object]] = []
    for idx, raw_node in enumerate(nodes_raw):
        ctx = f"nodes[{idx}]"
        node = check_dict_keys(raw_node, _NODE_KEYS, ctx)
        kind = node["kind"]
        if not isinstance(kind, str) or kind not in _VALID_KINDS:
            raise ValueError(f"{ctx}.kind must be a valid ValueKind")
        bool_val = node["boolVal"]
        if not isinstance(bool_val, bool):
            raise ValueError(f"{ctx}.boolVal must be a bool")
        uint_val = require_safe_uint(f"{ctx}.uintVal", node["uintVal"])
        str_val = node["strVal"]
        if not isinstance(str_val, str):
            raise ValueError(f"{ctx}.strVal must be a str")
        arr_raw = node["arrElems"]
        if not isinstance(arr_raw, list):
            raise ValueError(f"{ctx}.arrElems must be a list")
        arr_elems = [
            require_safe_uint(f"{ctx}.arrElems[{elem_idx}]", elem)
            for elem_idx, elem in enumerate(arr_raw)
        ]
        entries_raw = node["objEntries"]
        if not isinstance(entries_raw, list):
            raise ValueError(f"{ctx}.objEntries must be a list")
        obj_entries: list[dict[str, object]] = []
        for entry_idx, raw_entry in enumerate(entries_raw):
            entry_ctx = f"{ctx}.objEntries[{entry_idx}]"
            entry = check_dict_keys(raw_entry, _ENTRY_KEYS, entry_ctx)
            key = entry["key"]
            if not isinstance(key, str):
                raise ValueError(f"{entry_ctx}.key must be a str")
            node_idx = require_safe_uint(f"{entry_ctx}.nodeIdx", entry["nodeIdx"])
            obj_entries.append({"key": key, "nodeIdx": node_idx})
        nodes.append(
            {
                "kind": kind,
                "boolVal": bool_val,
                "uintVal": uint_val,
                "strVal": str_val,
                "arrElems": arr_elems,
                "objEntries": obj_entries,
            }
        )
    return nodes

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    root_idx = require_safe_uint("payload.rootIdx", top["rootIdx"])
    pointer = top["pointer"]
    if not isinstance(pointer, str):
        raise ValueError("payload.pointer must be a str")
    raw_tokens_obj = top["rawTokens"]
    if not isinstance(raw_tokens_obj, list):
        raise ValueError("payload.rawTokens must be a list")
    raw_tokens: list[str] = []
    for idx, tok in enumerate(raw_tokens_obj):
        if not isinstance(tok, str):
            raise ValueError(f"payload.rawTokens[{idx}] must be a str")
        raw_tokens.append(tok)
    nodes = _validate_nodes(top["nodes"])

    escaped_pointer = _format_pointer(raw_tokens)
    rt_ok, rt_val = _parse_pointer(escaped_pointer)
    round_trip_ok = rt_ok and isinstance(rt_val, list) and rt_val == raw_tokens

    ok_parse, parsed_or_err = _parse_pointer(pointer)
    if not ok_parse or not isinstance(parsed_or_err, list):
        assert isinstance(parsed_or_err, str)
        return _project_failure(parsed_or_err, [], escaped_pointer, round_trip_ok)

    parsed_tokens = parsed_or_err
    cur_idx = root_idx
    for tok in parsed_tokens:
        if cur_idx >= len(nodes):
            return _project_failure("danglingRef", parsed_tokens, escaped_pointer, round_trip_ok)
        node = nodes[cur_idx]
        kind = node["kind"]
        if kind == "obj":
            entries = node["objEntries"]
            assert isinstance(entries, list)
            matched = next((e for e in entries if e["key"] == tok), None)
            if matched is None:
                return _project_failure("notFound", parsed_tokens, escaped_pointer, round_trip_ok)
            next_idx = matched["nodeIdx"]
            assert isinstance(next_idx, int)
            cur_idx = next_idx
        elif kind == "arr":
            arr_elems = node["arrElems"]
            assert isinstance(arr_elems, list)
            idx_ok, idx_or_err = _resolve_array_index(tok, len(arr_elems))
            if not idx_ok or not isinstance(idx_or_err, int):
                assert isinstance(idx_or_err, str)
                return _project_failure(idx_or_err, parsed_tokens, escaped_pointer, round_trip_ok)
            cur_idx = arr_elems[idx_or_err]
        else:
            return _project_failure("typeMismatch", parsed_tokens, escaped_pointer, round_trip_ok)

    if cur_idx >= len(nodes):
        return _project_failure("danglingRef", parsed_tokens, escaped_pointer, round_trip_ok)

    final_node = nodes[cur_idx]
    final_kind = final_node["kind"]
    return {
        "status": "ok",
        "found": True,
        "matchedNodeIdx": cur_idx,
        "matchedKind": final_kind,
        "matchedBoolVal": final_node["boolVal"] if final_kind == "bool" else False,
        "matchedUintVal": final_node["uintVal"] if final_kind == "uint" else 0,
        "matchedStrVal": final_node["strVal"] if final_kind == "str" else "",
        "parsedTokens": parsed_tokens,
        "escapedPointer": escaped_pointer,
        "roundTripOk": round_trip_ok,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a dict")
    return evaluate(parsed)
