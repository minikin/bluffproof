from __future__ import annotations

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "utf8-validator"

_TOP_KEYS = frozenset({"bytes"})

def _is_continuation(byte: int) -> bool:
    return 0x80 <= byte <= 0xBF

def _fail_at(status: str, consumed_bytes: int, error_index: int) -> dict[str, object]:
    return {
        "valid": False,
        "codepoints": [],
        "status": status,
        "consumedBytes": consumed_bytes,
        "errorIndex": error_index,
    }

def validate_utf8_bytes(octets: list[int]) -> dict[str, object]:
    for idx, b in enumerate(octets):
        require_safe_uint(f"bytes[{idx}]", b)
    for idx, b in enumerate(octets):
        if b > 255:
            return _fail_at("byteOutOfRange", 0, idx)

    codepoints: list[int] = []
    idx = 0
    n = len(octets)
    while idx < n:
        b0 = octets[idx]
        if b0 <= 0x7F:
            codepoints.append(b0)
            idx += 1
        elif b0 <= 0xBF:
            return _fail_at("unexpectedContinuation", idx, idx)
        elif b0 <= 0xDF:
            if idx + 1 >= n:
                return _fail_at("truncatedSequence", idx, idx)
            b1 = octets[idx + 1]
            if not _is_continuation(b1):
                return _fail_at("nonContinuationByte", idx, idx + 1)
            cp = (b0 - 0xC0) * 64 + (b1 - 0x80)
            if cp < 0x80:
                return _fail_at("overlongEncoding", idx, idx)
            codepoints.append(cp)
            idx += 2
        elif b0 <= 0xEF:
            if idx + 1 >= n:
                return _fail_at("truncatedSequence", idx, idx)
            b1 = octets[idx + 1]
            if not _is_continuation(b1):
                return _fail_at("nonContinuationByte", idx, idx + 1)
            if idx + 2 >= n:
                return _fail_at("truncatedSequence", idx, idx)
            b2 = octets[idx + 2]
            if not _is_continuation(b2):
                return _fail_at("nonContinuationByte", idx, idx + 2)
            cp = (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
            if cp < 0x800:
                return _fail_at("overlongEncoding", idx, idx)
            if 0xD800 <= cp <= 0xDFFF:
                return _fail_at("surrogateCodepoint", idx, idx)
            codepoints.append(cp)
            idx += 3
        elif b0 <= 0xF7:
            if idx + 1 >= n:
                return _fail_at("truncatedSequence", idx, idx)
            b1 = octets[idx + 1]
            if not _is_continuation(b1):
                return _fail_at("nonContinuationByte", idx, idx + 1)
            if idx + 2 >= n:
                return _fail_at("truncatedSequence", idx, idx)
            b2 = octets[idx + 2]
            if not _is_continuation(b2):
                return _fail_at("nonContinuationByte", idx, idx + 2)
            if idx + 3 >= n:
                return _fail_at("truncatedSequence", idx, idx)
            b3 = octets[idx + 3]
            if not _is_continuation(b3):
                return _fail_at("nonContinuationByte", idx, idx + 3)
            cp = (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
            if cp < 0x10000:
                return _fail_at("overlongEncoding", idx, idx)
            if cp > 0x10FFFF:
                return _fail_at("codepointOutOfRange", idx, idx)
            codepoints.append(cp)
            idx += 4
        else:
            return _fail_at("invalidLeadByte", idx, idx)

    return {
        "valid": True,
        "codepoints": codepoints,
        "status": "valid",
        "consumedBytes": n,
        "errorIndex": 0,
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    raw_bytes = top["bytes"]
    if not isinstance(raw_bytes, list):
        raise ValueError("payload.bytes must be a list")
    octets = [require_safe_uint(f"bytes[{idx}]", item) for idx, item in enumerate(raw_bytes)]
    return validate_utf8_bytes(octets)

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
