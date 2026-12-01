from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.interval_merge import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"intervals":[{"start":10,"stop":15},{"start":2,"stop":5},{"start":4,"stop":4},{"start":9,"stop":3},{"start":5,"stop":8},{"start":12,"stop":14}]}',
    '{"intervals":[{"start":0,"stop":0},{"start":7,"stop":7},{"start":12,"stop":5}]}',
    '{"intervals":[{"start":9007199254740985,"stop":9007199254740991},{"start":0,"stop":9007199254740985}]}',
    '{"intervals":[{"start":3,"stop":7},{"start":3,"stop":5},{"start":8,"stop":9},{"start":1,"stop":2}]}',
    '{"intervals":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"intervals":[],"extra":1}',
    '{"intervals":[{"start":0,"stop":9007199254740992}]}',
    '{"intervals":[{"start":-1,"stop":5}]}',
    '{"intervals":[{"start":1.5,"stop":5}]}',
    '{"intervals":[{"start":1e1,"stop":20}]}',
    '{"intervals":[{"start":-0,"stop":5}]}',
    '{"intervals":[{"start":1,"stop":5,"extra":0}]}',
]

_ENDPOINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=40),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    count = draw(st.integers(min_value=0, max_value=18))
    intervals: list[dict[str, int]] = []
    for _ in range(count):
        start = draw(_ENDPOINTS)
        mode = draw(st.integers(min_value=0, max_value=5))
        if mode == 0:
            stop = start
        elif mode == 1:
            stop = draw(_ENDPOINTS)
        else:
            delta = draw(st.integers(min_value=0, max_value=20))
            stop = min(MAX_SAFE_INT, start + delta)
        intervals.append({"start": start, "stop": stop})
    return json.dumps({"intervals": intervals}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
