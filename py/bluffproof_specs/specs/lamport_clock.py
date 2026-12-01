from __future__ import annotations

from bluffproof_specs.wire import (
    MAX_SAFE_INT,
    check_dict_keys,
    loads_strict_unsigned_json,
    require_safe_uint,
)

SPEC_SLUG = "lamport-clock"

_VALID_KINDS = frozenset({"local", "send", "recv"})
_TOP_KEYS = frozenset({"initialClocks", "events"})
_EVENT_KEYS = frozenset({"nodeIdx", "kind", "remoteClock"})

def evaluate(payload: dict[str, object]) -> dict[str, object]:
    top = check_dict_keys(payload, _TOP_KEYS, "payload")
    raw_clocks = top["initialClocks"]
    if not isinstance(raw_clocks, list):
        raise ValueError("payload.initialClocks must be a list")
    clocks = [
        require_safe_uint(f"initialClocks[{idx}]", item)
        for idx, item in enumerate(raw_clocks)
    ]

    raw_events = top["events"]
    if not isinstance(raw_events, list):
        raise ValueError("payload.events must be a list")
    events: list[tuple[int, str, int]] = []
    for idx, raw_ev in enumerate(raw_events):
        ctx = f"events[{idx}]"
        ev = check_dict_keys(raw_ev, _EVENT_KEYS, ctx)
        node_idx = require_safe_uint(f"{ctx}.nodeIdx", ev["nodeIdx"])
        kind = ev["kind"]
        if not isinstance(kind, str) or kind not in _VALID_KINDS:
            raise ValueError(f"{ctx}.kind must be a valid EventKind")
        remote_clock = require_safe_uint(f"{ctx}.remoteClock", ev["remoteClock"])
        events.append((node_idx, kind, remote_clock))

    traces: list[dict[str, object]] = []
    applied_count = 0
    invalid_node_count = 0
    overflow_count = 0

    for node_idx, kind, remote_clock in events:
        if node_idx >= len(clocks):
            invalid_node_count += 1
            traces.append(
                {
                    "nodeIdx": node_idx,
                    "kind": kind,
                    "remoteClock": remote_clock,
                    "status": "invalidNode",
                    "prevClock": 0,
                    "nextClock": 0,
                }
            )
            continue

        prev = clocks[node_idx]
        base = max(prev, remote_clock) if kind == "recv" else prev
        if base < MAX_SAFE_INT:
            nxt = base + 1
            clocks[node_idx] = nxt
            applied_count += 1
            traces.append(
                {
                    "nodeIdx": node_idx,
                    "kind": kind,
                    "remoteClock": remote_clock,
                    "status": "applied",
                    "prevClock": prev,
                    "nextClock": nxt,
                }
            )
        else:
            overflow_count += 1
            traces.append(
                {
                    "nodeIdx": node_idx,
                    "kind": kind,
                    "remoteClock": remote_clock,
                    "status": "overflow",
                    "prevClock": prev,
                    "nextClock": prev,
                }
            )

    max_clock = max(clocks) if clocks else 0
    return {
        "finalClocks": clocks,
        "traces": traces,
        "appliedCount": applied_count,
        "invalidNodeCount": invalid_node_count,
        "overflowCount": overflow_count,
        "maxClock": max_clock,
    }

def evaluate_wire(raw_input_json: str) -> dict[str, object]:
    parsed = loads_strict_unsigned_json(raw_input_json)
    if not isinstance(parsed, dict):
        raise ValueError("payload must be a dict")
    return evaluate(parsed)
