from __future__ import annotations

import json

MAX_SAFE_INT = 9_007_199_254_740_991

_HEX_CHARS = frozenset("0123456789abcdefABCDEF")


def _parse_hex4(segment: str) -> int | None:
    if len(segment) != 4 or not all(ch in _HEX_CHARS for ch in segment):
        return None
    return int(segment, 16)


def _validate_string_literal(raw: str, start: int) -> int:
    i = start + 1
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == '"':
            return i + 1
        cp_lit = ord(ch)
        if 0xD800 <= cp_lit <= 0xDFFF:
            raise ValueError("unpaired surrogate code point in JSON string")
        if ch == "\\":
            if i + 1 >= n:
                raise ValueError("trailing '\\' in JSON string")
            if raw[i + 1] == "u":
                cp = _parse_hex4(raw[i + 2 : i + 6])
                if cp is None:
                    raise ValueError("invalid or truncated \\uXXXX escape in JSON string")
                if 0xDC00 <= cp <= 0xDFFF:
                    raise ValueError("unpaired low UTF-16 surrogate escape in JSON string")
                if 0xD800 <= cp <= 0xDBFF:
                    if raw[i + 6 : i + 8] != "\\u":
                        raise ValueError("unpaired high UTF-16 surrogate escape in JSON string")
                    low = _parse_hex4(raw[i + 8 : i + 12])
                    if low is None or not (0xDC00 <= low <= 0xDFFF):
                        raise ValueError("unpaired high UTF-16 surrogate escape in JSON string")
                    i += 12
                else:
                    i += 6
            else:
                i += 2
        else:
            i += 1
    raise ValueError("unterminated JSON string literal")


def _reject_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"duplicate object key '{key}'")
        out[key] = val
    return out


def validate_strict_integer_json_tokens(raw: str, allow_signed: bool = False) -> None:
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == '"':
            i = _validate_string_literal(raw, i)
        elif ch == "-":
            if not allow_signed:
                raise ValueError("negative or '-0' integer token is not allowed")
            i += 1
            if i >= n:
                raise ValueError("trailing '-' in number token")
            if raw[i] == "0":
                raise ValueError("'-0' or '-0...' integer token is not allowed")
            if not ("0" <= raw[i] <= "9"):
                raise ValueError("invalid '-' outside string literal")
            while i < n and "0" <= raw[i] <= "9":
                i += 1
            if i < n and raw[i] in (".", "e", "E", "+", "-"):
                raise ValueError(f"non-canonical integer number token containing '{raw[i]}'")
        elif "0" <= ch <= "9":
            i += 1
            while i < n and "0" <= raw[i] <= "9":
                i += 1
            if i < n and raw[i] in (".", "e", "E", "+", "-"):
                raise ValueError(f"non-canonical integer number token containing '{raw[i]}'")
        else:
            i += 1


def loads_strict_unsigned_json(raw: str) -> object:
    validate_strict_integer_json_tokens(raw, allow_signed=False)
    return json.loads(raw, object_pairs_hook=_reject_duplicate_keys)


def require_safe_uint(field: str, value: object) -> int:
    # Reject bool explicitly because bool subclasses int in Python.
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"field '{field}' must be an int, got {type(value).__name__}")
    if value < 0 or value > MAX_SAFE_INT:
        raise ValueError(f"field '{field}' value {value} out of bounds 0 .. {MAX_SAFE_INT}")
    return value


def check_dict_keys(obj: object, expected: frozenset[str], context: str) -> dict[str, object]:
    if not isinstance(obj, dict):
        raise ValueError(f"{context} must be a dict")
    keys = set(obj.keys())
    missing = expected - keys
    if missing:
        raise ValueError(f"{context} missing keys: {sorted(missing)}")
    extra = keys - expected
    if extra:
        raise ValueError(f"{context} unexpected keys: {sorted(extra)}")
    return obj
