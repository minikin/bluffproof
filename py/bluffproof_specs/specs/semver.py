from __future__ import annotations

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "semver"

_TOP_KEYS = frozenset({"left", "right", "caretBase", "bumpKind"})
_VERSION_KEYS = frozenset({"major", "minor", "patch"})
_BUMP_KINDS = frozenset({"major", "minor", "patch"})

def _parse_version(raw: object, ctx: str) -> tuple[int, int, int]:
    obj = check_dict_keys(raw, _VERSION_KEYS, ctx)
    return (
        require_safe_uint(f"{ctx}.major", obj["major"]),
        require_safe_uint(f"{ctx}.minor", obj["minor"]),
        require_safe_uint(f"{ctx}.patch", obj["patch"]),
    )

def _sat_inc(n: int) -> int:
    return n + 1 if n < MAX_SAFE_INT else MAX_SAFE_INT

def compare_versions(left: tuple[int, int, int], right: tuple[int, int, int]) -> str:
    if left < right:
        return "lt"
    if left > right:
        return "gt"
    return "eq"

def bump_version(version: tuple[int, int, int], kind: str) -> tuple[int, int, int]:
    major, minor, patch = version
    if kind == "major":
        return (_sat_inc(major), 0, 0)
    if kind == "minor":
        return (major, _sat_inc(minor), 0)
    return (major, minor, _sat_inc(patch))

def matches_caret(candidate: tuple[int, int, int], base: tuple[int, int, int]) -> bool:
    c_maj, c_min, c_pat = candidate
    b_maj, b_min, b_pat = base
    if b_maj > 0:
        return c_maj == b_maj and (c_min > b_min or (c_min == b_min and c_pat >= b_pat))
    if b_min > 0:
        return c_maj == 0 and c_min == b_min and c_pat >= b_pat
    return c_maj == 0 and c_min == 0 and c_pat == b_pat

def _version_dict(version: tuple[int, int, int]) -> dict[str, object]:
    return {"major": version[0], "minor": version[1], "patch": version[2]}

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    left = _parse_version(top["left"], "left")
    right = _parse_version(top["right"], "right")
    caret_base = _parse_version(top["caretBase"], "caretBase")
    bump_kind = top["bumpKind"]
    if not isinstance(bump_kind, str) or bump_kind not in _BUMP_KINDS:
        raise ValueError(f"field 'bumpKind' must be 'major', 'minor', or 'patch', got {bump_kind!r}")

    bumped = bump_version(left, bump_kind)
    return {
        "comparison": compare_versions(left, right),
        "bumpedLeft": _version_dict(bumped),
        "leftMatchesCaret": matches_caret(left, caret_base),
        "rightMatchesCaret": matches_caret(right, caret_base),
        "bumpedMatchesCaret": matches_caret(bumped, caret_base),
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
