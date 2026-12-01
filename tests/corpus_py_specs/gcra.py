from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.gcra import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"config":{"emissionInterval":7,"delayTolerance":11},"requests":[{"timestampMs":100,"cost":3},{"timestampMs":110,"cost":1},{"timestampMs":116,"cost":1},{"timestampMs":117,"cost":0},{"timestampMs":140,"cost":2}]}',
    '{"config":{"emissionInterval":9007199254740991,"delayTolerance":5},"requests":[{"timestampMs":10,"cost":2},{"timestampMs":9007199254740991,"cost":1}]}',
    '{"config":{"emissionInterval":0,"delayTolerance":3},"requests":[{"timestampMs":50,"cost":99},{"timestampMs":40,"cost":5}]}',
    '{"config":{"emissionInterval":9007199254740991,"delayTolerance":0},"requests":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"config":{"emissionInterval":7,"delayTolerance":11,"extra":1},"requests":[]}',
    '{"config":{"emissionInterval":9007199254740992,"delayTolerance":11},"requests":[]}',
    '{"config":{"emissionInterval":7,"delayTolerance":11},"requests":[{"timestampMs":100,"cost":-1}]}',
    '{"config":{"emissionInterval":1.5,"delayTolerance":11},"requests":[]}',
    '{"config":{"emissionInterval":1e1,"delayTolerance":11},"requests":[]}',
    '{"config":{"emissionInterval":-0,"delayTolerance":11},"requests":[]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, 2, 10, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=128),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    emission_interval = draw(
        st.one_of(
            st.sampled_from((0, MAX_SAFE_INT)),
            st.integers(min_value=0, max_value=64),
            _SAFE_UINTS,
        )
    )
    delay_tolerance = draw(
        st.one_of(
            st.sampled_from((0, MAX_SAFE_INT)),
            st.integers(min_value=0, max_value=256),
            _SAFE_UINTS,
        )
    )
    num_reqs = draw(st.integers(min_value=0, max_value=24))
    requests: list[dict[str, int]] = []
    cursor_ms = draw(st.integers(min_value=0, max_value=1_000))

    for _ in range(num_reqs):
        mode = draw(st.sampled_from(("equal", "backward", "forward", "arbitrary")))
        if mode == "equal":
            timestamp_ms = cursor_ms
        elif mode == "backward" and cursor_ms > 0:
            timestamp_ms = draw(st.integers(min_value=0, max_value=cursor_ms - 1))
        elif mode == "forward" and cursor_ms < MAX_SAFE_INT:
            max_delta = min(100, MAX_SAFE_INT - cursor_ms)
            timestamp_ms = cursor_ms + draw(st.integers(min_value=1, max_value=max_delta))
        else:
            timestamp_ms = draw(_SAFE_UINTS)
        if timestamp_ms > cursor_ms:
            cursor_ms = timestamp_ms

        cost = draw(
            st.one_of(
                st.sampled_from((0, 1)),
                st.integers(min_value=0, max_value=16),
                _SAFE_UINTS,
            )
        )
        requests.append({"timestampMs": timestamp_ms, "cost": cost})

    payload = {
        "config": {
            "emissionInterval": emission_interval,
            "delayTolerance": delay_tolerance,
        },
        "requests": requests,
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
