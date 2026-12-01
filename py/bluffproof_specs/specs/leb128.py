from __future__ import annotations

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "leb128"

_TOP_KEYS = frozenset({"value", "bytes"})

def encode_u64(value: int) -> list[int]:
    require_safe_uint("value", value)
    out: list[int] = []
    remaining = value
    while True:
        if remaining < 128:
            out.append(remaining)
            break
        out.append((remaining % 128) + 128)
        remaining //= 128
    return out

def _check_structure(octets: list[int]) -> str:
    prev_has_cont = False
    n = len(octets)
    for idx, byte in enumerate(octets):
        if byte < 128:
            if idx + 1 < n:
                return "trailingBytes"
            if prev_has_cont and byte == 0:
                return "overlongEncoding"
            return "ok"
        prev_has_cont = True
    return "truncated"

def decode_bytes(octets: list[int]) -> tuple[bool, int, str]:
    if not octets:
        return (False, 0, "emptyInput")
    for idx, b in enumerate(octets):
        require_safe_uint(f"bytes[{idx}]", b)
    if any(b > 255 for b in octets):
        return (False, 0, "byteOutOfRange")
    status = _check_structure(octets)
    if status != "ok":
        return (False, 0, status)
    if len(octets) > 8:
        return (False, 0, "valueOverflow")

    pow_val = 1
    acc = 0
    for byte in octets:
        acc += (byte % 128) * pow_val
        pow_val *= 128
    if acc > MAX_SAFE_INT:
        return (False, 0, "valueOverflow")
    return (True, acc, "ok")

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    value = require_safe_uint("value", top["value"])
    raw_bytes = top["bytes"]
    if not isinstance(raw_bytes, list):
        raise ValueError("payload.bytes must be a list")
    octets = [require_safe_uint(f"bytes[{idx}]", item) for idx, item in enumerate(raw_bytes)]

    encoded = encode_u64(value)
    dec_valid, dec_val, dec_status = decode_bytes(octets)
    rt_valid, rt_val, _ = decode_bytes(encoded)
    return {
        "encodedBytes": encoded,
        "decodedValid": dec_valid,
        "decodedValue": dec_val,
        "decodeStatus": dec_status,
        "roundTripValue": rt_val,
        "roundTripOk": rt_valid and rt_val == value,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
