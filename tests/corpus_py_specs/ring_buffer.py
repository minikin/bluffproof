from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.ring_buffer import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"capacity":3,"ops":[{"kind":"push","value":10},{"kind":"push","value":20},{"kind":"push","value":30},{"kind":"push","value":40},{"kind":"pushOverwrite","value":50},{"kind":"pop","value":0},{"kind":"pop","value":0},{"kind":"pop","value":0},{"kind":"pop","value":0}]}',
    '{"capacity":0,"ops":[{"kind":"push","value":1},{"kind":"pushOverwrite","value":2},{"kind":"pop","value":0}]}',
    '{"capacity":2,"ops":[{"kind":"pushOverwrite","value":7},{"kind":"pushOverwrite","value":8},{"kind":"pushOverwrite","value":9},{"kind":"pop","value":0}]}',
    '{"capacity":9007199254740991,"ops":[{"kind":"push","value":9007199254740991},{"kind":"pushOverwrite","value":42},{"kind":"pop","value":0}]}',
]

INVALID_INPUTS: list[str] = [
    '{"capacity":2,"ops":[],"extra":1}',
    '{"capacity":9007199254740992,"ops":[]}',
    '{"capacity":2,"ops":[{"kind":"push","value":-1}]}',
    '{"capacity":2.5,"ops":[]}',
    '{"capacity":1e1,"ops":[{"kind":"pop","value":-0}]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=200),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    capacity = draw(
        st.one_of(
            st.just(0),
            st.integers(min_value=1, max_value=6),
            st.just(MAX_SAFE_INT),
            _SAFE_UINTS,
        )
    )
    n_ops = draw(st.integers(min_value=0, max_value=24))
    ops: list[dict[str, object]] = []
    for _ in range(n_ops):
        ops.append(
            {
                "kind": draw(st.sampled_from(("push", "pushOverwrite", "pop"))),
                "value": draw(_SAFE_UINTS),
            }
        )
    return json.dumps({"capacity": capacity, "ops": ops}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
