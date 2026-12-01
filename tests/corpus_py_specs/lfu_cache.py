from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.lfu_cache import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"capacity":3,"ops":[]}',
    '{"capacity":2,"ops":[{"kind":"put","key":1,"value":10},{"kind":"put","key":2,"value":20},{"kind":"get","key":1,"value":0},{"kind":"put","key":3,"value":30},{"kind":"get","key":2,"value":0},{"kind":"put","key":3,"value":35},{"kind":"put","key":4,"value":40}]}',
    '{"capacity":0,"ops":[{"kind":"put","key":7,"value":99},{"kind":"get","key":7,"value":0}]}',
    '{"capacity":1,"ops":[{"kind":"put","key":9007199254740991,"value":9007199254740990},{"kind":"get","key":9007199254740991,"value":0},{"kind":"put","key":5,"value":12}]}',
]

INVALID_INPUTS: list[str] = [
    '{"capacity":2,"ops":[],"extra":1}',
    '{"capacity":9007199254740992,"ops":[]}',
    '{"capacity":1,"ops":[{"kind":"put","key":-1,"value":5}]}',
    '{"capacity":1.5,"ops":[]}',
    '{"capacity":1,"ops":[{"kind":"get","key":1e1,"value":-0}]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=12),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    capacity = draw(
        st.one_of(
            st.just(0),
            st.integers(min_value=1, max_value=5),
            _SAFE_UINTS,
        )
    )
    n_ops = draw(st.integers(min_value=0, max_value=24))
    ops: list[dict[str, object]] = []
    for _ in range(n_ops):
        kind = draw(st.sampled_from(("get", "put")))
        key = draw(st.one_of(st.integers(min_value=0, max_value=7), _SAFE_UINTS))
        value = draw(_SAFE_UINTS)
        ops.append({"kind": kind, "key": key, "value": value})
    return json.dumps({"capacity": capacity, "ops": ops}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
