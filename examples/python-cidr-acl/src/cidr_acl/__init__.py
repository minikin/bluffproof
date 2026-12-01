from __future__ import annotations

from typing import Any

import netaddr

MAX_IPV4 = 4294967295
VALID_ACTIONS = frozenset({"allow", "deny"})

__all__ = ["MAX_IPV4", "VALID_ACTIONS", "evaluate", "normalize_rule"]


def _require_uint(value: Any, field: str, max_value: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{field} must be an integer")
    if value < 0 or value > max_value:
        raise ValueError(f"{field} must be between 0 and {max_value}")
    return value


def _require_exact_keys(mapping: Any, expected: set[str], ctx: str) -> dict[str, Any]:
    if not isinstance(mapping, dict):
        raise ValueError(f"{ctx} must be an object")
    keys = set(mapping.keys())
    if keys != expected:
        missing = sorted(expected - keys)
        extra = sorted(keys - expected)
        raise ValueError(f"{ctx} key mismatch: missing={missing}, extra={extra}")
    return mapping


def normalize_rule(rule: Any, index: int = 0) -> tuple[netaddr.IPNetwork, dict[str, Any]]:
    ctx = f"payload.rules[{index}]"
    obj = _require_exact_keys(rule, {"addr", "prefixLen", "action"}, ctx)
    addr = _require_uint(obj["addr"], f"{ctx}.addr", MAX_IPV4)
    prefix_len = _require_uint(obj["prefixLen"], f"{ctx}.prefixLen", 32)
    action = obj["action"]
    if not isinstance(action, str) or action not in VALID_ACTIONS:
        raise ValueError(f"{ctx}.action must be 'allow' or 'deny'")

    # Construct an explicit IPv4 address first so netaddr never infers IPv6 from 0/0 or integer width.
    ip_addr = netaddr.IPAddress(addr, version=4)
    network = netaddr.IPNetwork((int(ip_addr), prefix_len), version=4).cidr
    normalized = {
        "network": int(network.first),
        "broadcast": int(network.last),
        "prefixLen": prefix_len,
        "action": action,
    }
    return network, normalized


def evaluate(payload: Any) -> dict[str, Any]:
    obj = _require_exact_keys(payload, {"rules", "packetIp"}, "payload")
    raw_rules = obj["rules"]
    if not isinstance(raw_rules, list):
        raise ValueError("payload.rules must be a list")

    packet_ip = _require_uint(obj["packetIp"], "payload.packetIp", MAX_IPV4)
    packet_addr = netaddr.IPAddress(packet_ip, version=4)

    decision = "deny"
    matched_index: int | None = None
    normalized: list[dict[str, Any]] = []

    for idx, raw_rule in enumerate(raw_rules):
        net, norm_rule = normalize_rule(raw_rule, idx)
        normalized.append(norm_rule)
        if matched_index is None and packet_addr in net:
            decision = norm_rule["action"]
            matched_index = idx

    return {
        "decision": decision,
        "matchedIndex": matched_index,
        "normalized": normalized,
    }
