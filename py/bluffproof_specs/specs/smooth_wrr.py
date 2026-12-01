from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "smooth-wrr"

ConfigStatus = Literal["valid", "emptyNodes", "zeroWeight"]
WeightSign = Literal["nonNegative", "negative"]

_TOP_KEYS = frozenset({"nodes", "requests"})
_NODE_KEYS = frozenset({"nodeId", "weight"})
_REQ_KEYS = frozenset({"requestId"})

@dataclass(frozen=True, slots=True)
class NodeWeight:
    node_id: int
    weight: int

@dataclass(frozen=True, slots=True)
class RouteRequest:
    request_id: int

def to_signed_weight(value: int) -> dict[str, object]:
    sign: WeightSign = "negative" if value < 0 else "nonNegative"
    mag = abs(value)
    return {
        "sign": sign,
        "magnitudeCapped": min(mag, MAX_SAFE_INT),
        "overflowed": mag > MAX_SAFE_INT,
    }

def _step_weights(nodes: list[NodeWeight], total_weight: int, cw: list[int]) -> int:
    for idx, node in enumerate(nodes):
        cw[idx] += node.weight
    best_idx = 0
    best_val = cw[0]
    for idx in range(1, len(cw)):
        if cw[idx] > best_val:
            best_idx = idx
            best_val = cw[idx]
    cw[best_idx] -= total_weight
    return best_idx

def _empty_output(status: ConfigStatus) -> dict[str, object]:
    return {
        "status": status,
        "totalWeightCapped": 0,
        "totalWeightOverflowed": False,
        "selectedNodeIds": [],
        "finalWeights": [],
        "steps": [],
        "zeroSumInvariant": True,
    }

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    nodes_raw = top["nodes"]
    if not isinstance(nodes_raw, list):
        raise ValueError("nodes must be a list")
    reqs_raw = top["requests"]
    if not isinstance(reqs_raw, list):
        raise ValueError("requests must be a list")

    nodes: list[NodeWeight] = []
    for idx, item in enumerate(nodes_raw):
        item_dict = check_dict_keys(item, _NODE_KEYS, f"nodes[{idx}]")
        nodes.append(
            NodeWeight(
                node_id=require_safe_uint(f"nodes[{idx}].nodeId", item_dict["nodeId"]),
                weight=require_safe_uint(f"nodes[{idx}].weight", item_dict["weight"]),
            )
        )

    requests: list[RouteRequest] = []
    for idx, item in enumerate(reqs_raw):
        item_dict = check_dict_keys(item, _REQ_KEYS, f"requests[{idx}]")
        requests.append(
            RouteRequest(
                request_id=require_safe_uint(f"requests[{idx}].requestId", item_dict["requestId"]),
            )
        )

    if not nodes:
        return _empty_output("emptyNodes")
    if any(n.weight == 0 for n in nodes):
        return _empty_output("zeroWeight")

    total_weight = sum(n.weight for n in nodes)
    cw = [0] * len(nodes)
    selected_node_ids: list[int] = []
    steps: list[dict[str, object]] = []

    for req in requests:
        best_idx = _step_weights(nodes, total_weight, cw)
        node_id = nodes[best_idx].node_id
        selected_node_ids.append(node_id)
        steps.append(
            {
                "requestId": req.request_id,
                "selectedIndex": best_idx,
                "selectedNodeId": node_id,
                "currentWeights": [to_signed_weight(w) for w in cw],
            }
        )

    return {
        "status": "valid",
        "totalWeightCapped": min(total_weight, MAX_SAFE_INT),
        "totalWeightOverflowed": total_weight > MAX_SAFE_INT,
        "selectedNodeIds": selected_node_ids,
        "finalWeights": [to_signed_weight(w) for w in cw],
        "steps": steps,
        "zeroSumInvariant": sum(cw) == 0,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
