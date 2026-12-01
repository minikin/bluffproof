from __future__ import annotations

from dataclasses import dataclass

from bluffproof_specs.wire import (
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "consistent-hash"

_TOP_KEYS = frozenset({"vnodes", "keyHash", "replicationFactor"})
_VNODE_KEYS = frozenset({"hash", "nodeId"})

@dataclass(frozen=True, slots=True)
class VNode:
    hash: int
    node_id: int

def _find_start(key_hash: int, ring: list[VNode]) -> tuple[int, bool]:
    if not ring:
        return (0, False)
    for idx, vnode in enumerate(ring):
        if key_hash <= vnode.hash:
            return (idx, False)
    return (0, True)

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    vnodes_raw = top["vnodes"]
    if not isinstance(vnodes_raw, list):
        raise ValueError("vnodes must be a list")

    vnodes: list[VNode] = []
    for idx, item in enumerate(vnodes_raw):
        vnode_dict = check_dict_keys(item, _VNODE_KEYS, f"vnodes[{idx}]")
        vnodes.append(
            VNode(
                hash=require_safe_uint(f"vnodes[{idx}].hash", vnode_dict["hash"]),
                node_id=require_safe_uint(f"vnodes[{idx}].nodeId", vnode_dict["nodeId"]),
            )
        )

    key_hash = require_safe_uint("payload.keyHash", top["keyHash"])
    replication_factor = require_safe_uint("payload.replicationFactor", top["replicationFactor"])

    ring = sorted(vnodes, key=lambda v: v.hash)
    start_index, wrapped_start = _find_start(key_hash, ring)

    distinct_nodes = {v.node_id for v in ring}
    distinct_node_count = len(distinct_nodes)
    limit = min(replication_factor, distinct_node_count)

    replicas: list[int] = []
    if limit > 0 and ring:
        selected: set[int] = set()
        rotated = ring[start_index:] + ring[:start_index]
        for vnode in rotated:
            if len(replicas) >= limit:
                break
            if vnode.node_id not in selected:
                selected.add(vnode.node_id)
                replicas.append(vnode.node_id)

    return {
        "replicas": replicas,
        "distinctNodeCount": distinct_node_count,
        "returnedCount": len(replicas),
        "startIndex": start_index,
        "wrappedStart": wrapped_start,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
