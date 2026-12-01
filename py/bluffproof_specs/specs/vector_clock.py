from __future__ import annotations

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "vector-clock"

_TOP_KEYS = frozenset({"initialClocks", "operations"})
_OP_KEYS = frozenset({"kind", "nodeA", "nodeB"})
_OP_KINDS = frozenset({"tick", "merge", "compare"})

def _normalize_clock(n: int, row: list[int]) -> list[int]:
    return [row[i] if i < len(row) else 0 for i in range(n)]

def _safe_succ(v: int) -> int:
    return v + 1 if v < MAX_SAFE_INT else v

def _merge_clocks(a: list[int], b: list[int]) -> list[int]:
    min_len = min(len(a), len(b))
    out = [max(a[i], b[i]) for i in range(min_len)]
    if len(a) > min_len:
        out.extend(a[min_len:])
    elif len(b) > min_len:
        out.extend(b[min_len:])
    return out

def _le_clock(a: list[int], b: list[int]) -> bool:
    return len(a) == len(b) and all(x <= y for x, y in zip(a, b))

def _compare_clocks(a: list[int], b: list[int]) -> str:
    a_le_b = _le_clock(a, b)
    b_le_a = _le_clock(b, a)
    if a_le_b and b_le_a:
        return "equal"
    if a_le_b:
        return "before"
    if b_le_a:
        return "after"
    return "concurrent"

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    raw_clocks = top["initialClocks"]
    if not isinstance(raw_clocks, list):
        raise ValueError("payload.initialClocks must be a list")
    require_safe_uint("nodeCount", len(raw_clocks))

    parsed_clocks: list[list[int]] = []
    for r_idx, row in enumerate(raw_clocks):
        if not isinstance(row, list):
            raise ValueError(f"initialClocks[{r_idx}] must be a list")
        parsed_row: list[int] = []
        for c_idx, val in enumerate(row):
            parsed_row.append(require_safe_uint(f"initialClocks[{r_idx}][{c_idx}]", val))
        parsed_clocks.append(parsed_row)

    raw_ops = top["operations"]
    if not isinstance(raw_ops, list):
        raise ValueError("payload.operations must be a list")
    require_safe_uint("operations.length", len(raw_ops))

    ops: list[tuple[str, int, int]] = []
    for idx, op_raw in enumerate(raw_ops):
        ctx = f"operations[{idx}]"
        op_dict = check_dict_keys(op_raw, _OP_KEYS, ctx)
        kind = op_dict["kind"]
        if not isinstance(kind, str) or kind not in _OP_KINDS:
            raise ValueError(f"{ctx}.kind must be 'tick', 'merge', or 'compare'")
        node_a = require_safe_uint(f"{ctx}.nodeA", op_dict["nodeA"])
        node_b = require_safe_uint(f"{ctx}.nodeB", op_dict["nodeB"])
        ops.append((kind, node_a, node_b))

    node_count = len(parsed_clocks)
    clocks = [_normalize_clock(node_count, row) for row in parsed_clocks]
    steps: list[dict[str, object]] = []
    applied_count = 0
    before_count = 0
    after_count = 0
    equal_count = 0
    concurrent_count = 0

    for kind, node_a, node_b in ops:
        if kind == "tick":
            if node_a < node_count:
                nxt = list(clocks[node_a])
                nxt[node_a] = _safe_succ(nxt[node_a])
                clocks[node_a] = nxt
                applied_count += 1
                steps.append(
                    {
                        "kind": kind,
                        "nodeA": node_a,
                        "nodeB": node_b,
                        "applied": True,
                        "order": None,
                        "clock": list(nxt),
                    }
                )
            else:
                steps.append(
                    {
                        "kind": kind,
                        "nodeA": node_a,
                        "nodeB": node_b,
                        "applied": False,
                        "order": None,
                        "clock": [],
                    }
                )
        elif kind == "merge":
            if node_a < node_count and node_b < node_count:
                merged = _merge_clocks(clocks[node_a], clocks[node_b])
                clocks[node_a] = merged
                applied_count += 1
                steps.append(
                    {
                        "kind": kind,
                        "nodeA": node_a,
                        "nodeB": node_b,
                        "applied": True,
                        "order": None,
                        "clock": list(merged),
                    }
                )
            else:
                steps.append(
                    {
                        "kind": kind,
                        "nodeA": node_a,
                        "nodeB": node_b,
                        "applied": False,
                        "order": None,
                        "clock": [],
                    }
                )
        else:
            if node_a < node_count and node_b < node_count:
                order = _compare_clocks(clocks[node_a], clocks[node_b])
                applied_count += 1
                if order == "before":
                    before_count += 1
                elif order == "after":
                    after_count += 1
                elif order == "equal":
                    equal_count += 1
                else:
                    concurrent_count += 1
                steps.append(
                    {
                        "kind": kind,
                        "nodeA": node_a,
                        "nodeB": node_b,
                        "applied": True,
                        "order": order,
                        "clock": list(clocks[node_a]),
                    }
                )
            else:
                steps.append(
                    {
                        "kind": kind,
                        "nodeA": node_a,
                        "nodeB": node_b,
                        "applied": False,
                        "order": None,
                        "clock": [],
                    }
                )

    return {
        "nodeCount": node_count,
        "finalClocks": clocks,
        "steps": steps,
        "appliedCount": applied_count,
        "beforeCount": before_count,
        "afterCount": after_count,
        "equalCount": equal_count,
        "concurrentCount": concurrent_count,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a JSON object")
    return evaluate(parsed)
