from __future__ import annotations

from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "luhn-checksum"

LuhnStatus = Literal["ok", "emptyInput", "digitOutOfRange", "checksumMismatch"]

_TOP_KEYS = frozenset({"payload", "candidate"})

def _all_digits(digits: list[int]) -> bool:
    return all(d <= 9 for d in digits)

def _double_digit(d: int) -> int:
    twice = 2 * d
    return twice - 9 if twice > 9 else twice

def _luhn_sum_rev(digits: list[int], start_double: bool) -> int:
    double_next = start_double
    total = 0
    for d in reversed(digits):
        total += _double_digit(d) if double_next else d
        double_next = not double_next
    return total

def luhn_sum(digits: list[int]) -> int:
    return _luhn_sum_rev(digits, False)

def compute_check_digit(payload: list[int]) -> int:
    rem = _luhn_sum_rev(payload, True) % 10
    return (10 - rem) % 10

def is_valid_luhn(digits: list[int]) -> bool:
    return len(digits) > 0 and _all_digits(digits) and luhn_sum(digits) % 10 == 0

def _require_uint_list(raw: object, ctx: str) -> list[int]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx} must be a list")
    return [require_safe_uint(f"{ctx}[{idx}]", val) for idx, val in enumerate(raw)]

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    digits_payload = _require_uint_list(top["payload"], "payload")
    candidate = _require_uint_list(top["candidate"], "candidate")

    if _all_digits(digits_payload):
        cd = compute_check_digit(digits_payload)
        with_check_digit = [*digits_payload, cd]
        with_check_digit_valid = is_valid_luhn(with_check_digit)
        payload_status: LuhnStatus = "ok"
    else:
        cd = 0
        with_check_digit = []
        with_check_digit_valid = False
        payload_status = "digitOutOfRange"

    if not candidate:
        candidate_status: LuhnStatus = "emptyInput"
        candidate_valid = False
        candidate_sum_mod10 = 0
    elif not _all_digits(candidate):
        candidate_status = "digitOutOfRange"
        candidate_valid = False
        candidate_sum_mod10 = 0
    else:
        rem = luhn_sum(candidate) % 10
        if rem == 0:
            candidate_status = "ok"
            candidate_valid = True
            candidate_sum_mod10 = 0
        else:
            candidate_status = "checksumMismatch"
            candidate_valid = False
            candidate_sum_mod10 = rem

    return {
        "payloadStatus": payload_status,
        "checkDigit": cd,
        "withCheckDigit": with_check_digit,
        "withCheckDigitValid": with_check_digit_valid,
        "candidateStatus": candidate_status,
        "candidateValid": candidate_valid,
        "candidateSumMod10": candidate_sum_mod10,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
