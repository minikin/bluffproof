from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.sliding_window import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"config":{"windowMs":7,"maxWeight":5},"requests":[{"timestampMs":2,"cost":3},{"timestampMs":9,"cost":2},{"timestampMs":10,"cost":3},{"timestampMs":25,"cost":5}]}',
    '{"config":{"windowMs":100,"maxWeight":10},"requests":[{"timestampMs":150,"cost":4},{"timestampMs":80,"cost":7},{"timestampMs":150,"cost":6}]}',
    '{"config":{"windowMs":9007199254740991,"maxWeight":9007199254740991},"requests":[{"timestampMs":1,"cost":9007199254740991},{"timestampMs":9007199254740991,"cost":1}]}',
    '{"config":{"windowMs":0,"maxWeight":4},"requests":[{"timestampMs":10,"cost":2},{"timestampMs":10,"cost":3},{"timestampMs":11,"cost":4}]}',
]

INVALID_INPUTS: list[str] = [
    '{"config":{"windowMs":7,"maxWeight":5,"extra":1},"requests":[]}',
    '{"config":{"windowMs":9007199254740992,"maxWeight":5},"requests":[]}',
    '{"config":{"windowMs":7,"maxWeight":5},"requests":[{"timestampMs":2,"cost":-1}]}',
    '{"config":{"windowMs":7.5,"maxWeight":5},"requests":[]}',
    '{"config":{"windowMs":1e1,"maxWeight":5},"requests":[]}',
    '{"config":{"windowMs":-0,"maxWeight":5},"requests":[]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, 2, 10, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=128),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    window_ms = draw(
        st.one_of(
            st.sampled_from((0, MAX_SAFE_INT)),
            st.integers(min_value=1, max_value=500),
            _SAFE_UINTS,
        )
    )
    max_weight = draw(
        st.one_of(
            st.sampled_from((0, MAX_SAFE_INT)),
            st.integers(min_value=0, max_value=50),
            _SAFE_UINTS,
        )
    )
    num_reqs = draw(st.integers(min_value=0, max_value=24))
    requests: list[dict[str, int]] = []
    cursor_ms = draw(st.integers(min_value=0, max_value=1_000))
    span = max(1, min(1_000, window_ms))

    for _ in range(num_reqs):
        mode = draw(st.sampled_from(("equal", "backward", "forward", "arbitrary")))
        if mode == "equal":
            timestamp_ms = cursor_ms
        elif mode == "backward" and cursor_ms > 0:
            max_back = min(span, cursor_ms)
            timestamp_ms = cursor_ms - draw(st.integers(min_value=1, max_value=max_back))
        elif mode == "forward" and cursor_ms < MAX_SAFE_INT:
            max_delta = min(span * 3, MAX_SAFE_INT - cursor_ms)
            timestamp_ms = cursor_ms + draw(st.integers(min_value=0, max_value=max_delta))
        else:
            timestamp_ms = draw(_SAFE_UINTS)
        if timestamp_ms > cursor_ms:
            cursor_ms = timestamp_ms

        near_max = min(MAX_SAFE_INT, max_weight + 5)
        cost = draw(
            st.one_of(
                st.sampled_from((0, 1)),
                st.integers(min_value=0, max_value=near_max),
                _SAFE_UINTS,
            )
        )
        requests.append({"timestampMs": timestamp_ms, "cost": cost})

    payload = {
        "config": {
            "windowMs": window_ms,
            "maxWeight": max_weight,
        },
        "requests": requests,
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
