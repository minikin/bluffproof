from __future__ import annotations

from typing import Literal

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "ipv4-cidr"

CidrStatus = Literal["valid", "invalidOctet", "invalidPrefix", "nonZeroHostBits"]
AddrStatus = Literal["valid", "invalidOctet"]

_TOP_KEYS = frozenset({"primary", "other", "probeIp"})
_CIDR_KEYS = frozenset({"addr", "prefix"})
_ADDR_KEYS = frozenset({"a", "b", "c", "d"})

def _parse_addr(obj: object, ctx: str) -> tuple[int, int, int, int]:
    d = check_dict_keys(obj, _ADDR_KEYS, ctx)
    return (
        require_safe_uint(f"{ctx}.a", d["a"]),
        require_safe_uint(f"{ctx}.b", d["b"]),
        require_safe_uint(f"{ctx}.c", d["c"]),
        require_safe_uint(f"{ctx}.d", d["d"]),
    )

def _parse_cidr(obj: object, ctx: str) -> tuple[tuple[int, int, int, int], int]:
    d = check_dict_keys(obj, _CIDR_KEYS, ctx)
    return (
        _parse_addr(d["addr"], f"{ctx}.addr"),
        require_safe_uint(f"{ctx}.prefix", d["prefix"]),
    )

def _is_valid_addr(addr: tuple[int, int, int, int]) -> bool:
    return all(octet <= 255 for octet in addr)

def _to_u32(addr: tuple[int, int, int, int]) -> int:
    a, b, c, d = addr
    return a * 16_777_216 + b * 65_536 + c * 256 + d

def _from_u32(value: int) -> dict[str, int]:
    return {
        "a": (value // 16_777_216) % 256,
        "b": (value // 65_536) % 256,
        "c": (value // 256) % 256,
        "d": value % 256,
    }

def _block_size(prefix: int) -> int:
    return 1 << (32 - prefix)

def _validate_cidr(addr: tuple[int, int, int, int], prefix: int) -> CidrStatus:
    if not _is_valid_addr(addr):
        return "invalidOctet"
    if prefix > 32:
        return "invalidPrefix"
    if _to_u32(addr) % _block_size(prefix) != 0:
        return "nonZeroHostBits"
    return "valid"

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    prim_addr, prim_prefix = _parse_cidr(top["primary"], "primary")
    other_addr, other_prefix = _parse_cidr(top["other"], "other")
    probe_addr = _parse_addr(top["probeIp"], "probeIp")

    primary_status = _validate_cidr(prim_addr, prim_prefix)
    other_status = _validate_cidr(other_addr, other_prefix)
    probe_status: AddrStatus = "valid" if _is_valid_addr(probe_addr) else "invalidOctet"

    if primary_status != "valid":
        zero = {"a": 0, "b": 0, "c": 0, "d": 0}
        return {
            "primaryStatus": primary_status,
            "otherStatus": other_status,
            "probeStatus": probe_status,
            "network": zero,
            "networkU32": 0,
            "broadcast": dict(zero),
            "broadcastU32": 0,
            "size": 0,
            "containsProbe": False,
            "overlapsOther": False,
        }

    net_u32 = _to_u32(prim_addr)
    size = _block_size(prim_prefix)
    bcast_u32 = net_u32 + size - 1

    contains_probe = False
    if probe_status == "valid":
        probe_u32 = _to_u32(probe_addr)
        contains_probe = net_u32 <= probe_u32 <= bcast_u32

    overlaps_other = False
    if other_status == "valid":
        other_net_u32 = _to_u32(other_addr)
        other_bcast_u32 = other_net_u32 + _block_size(other_prefix) - 1
        overlaps_other = net_u32 <= other_bcast_u32 and other_net_u32 <= bcast_u32

    return {
        "primaryStatus": primary_status,
        "otherStatus": other_status,
        "probeStatus": probe_status,
        "network": _from_u32(net_u32),
        "networkU32": net_u32,
        "broadcast": _from_u32(bcast_u32),
        "broadcastU32": bcast_u32,
        "size": size,
        "containsProbe": contains_probe,
        "overlapsOther": overlaps_other,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
