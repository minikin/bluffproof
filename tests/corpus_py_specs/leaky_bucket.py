from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.leaky_bucket import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100},"ops":[{"id":1,"timestampMs":100,"amount":7},{"id":2,"timestampMs":102,"amount":5},{"id":3,"timestampMs":102,"amount":6},{"id":4,"timestampMs":95,"amount":3}]}',
    '{"config":{"capacity":0,"leakPerMs":9007199254740991,"initialTimeMs":10},"ops":[{"id":1,"timestampMs":9007199254740991,"amount":0},{"id":2,"timestampMs":9007199254740991,"amount":1}]}',
    '{"config":{"capacity":15,"leakPerMs":4,"initialTimeMs":50},"ops":[{"id":10,"timestampMs":51,"amount":11},{"id":11,"timestampMs":56,"amount":5},{"id":12,"timestampMs":58,"amount":16}]}',
    '{"config":{"capacity":0,"leakPerMs":0,"initialTimeMs":9007199254740991},"ops":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100,"extra":1},"ops":[]}',
    '{"config":{"capacity":9007199254740992,"leakPerMs":3,"initialTimeMs":100},"ops":[]}',
    '{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100},"ops":[{"id":1,"timestampMs":100,"amount":-1}]}',
    '{"config":{"capacity":10,"leakPerMs":1.5,"initialTimeMs":100},"ops":[]}',
    '{"config":{"capacity":10,"leakPerMs":1e1,"initialTimeMs":100},"ops":[]}',
    '{"config":{"capacity":10,"leakPerMs":-0,"initialTimeMs":100},"ops":[]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, 2, 10, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=128),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    capacity = draw(_SAFE_UINTS)
    leak_per_ms = draw(_SAFE_UINTS)
    initial_time_ms = draw(_SAFE_UINTS)
    num_ops = draw(st.integers(min_value=0, max_value=24))
    ops: list[dict[str, int]] = []
    highest_ms = initial_time_ms

    for _ in range(num_ops):
        op_id = draw(st.one_of(st.integers(min_value=0, max_value=5), _SAFE_UINTS))
        mode = draw(st.sampled_from(("equal", "backward", "forward", "arbitrary")))
        if mode == "equal":
            timestamp_ms = highest_ms
        elif mode == "backward" and highest_ms > 0:
            timestamp_ms = draw(st.integers(min_value=0, max_value=highest_ms - 1))
        elif mode == "forward" and highest_ms < MAX_SAFE_INT:
            max_delta = min(100, MAX_SAFE_INT - highest_ms)
            timestamp_ms = highest_ms + draw(st.integers(min_value=1, max_value=max_delta))
        else:
            timestamp_ms = draw(_SAFE_UINTS)
        if timestamp_ms > highest_ms:
            highest_ms = timestamp_ms

        near_cap = min(MAX_SAFE_INT, capacity + 10)
        amount = draw(
            st.one_of(
                st.sampled_from((0, 1, capacity)),
                st.integers(min_value=0, max_value=near_cap),
                _SAFE_UINTS,
            )
        )
        ops.append({"id": op_id, "timestampMs": timestamp_ms, "amount": amount})

    payload = {
        "config": {
            "capacity": capacity,
            "leakPerMs": leak_per_ms,
            "initialTimeMs": initial_time_ms,
        },
        "ops": ops,
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
