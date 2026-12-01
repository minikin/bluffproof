from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.lww_register import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initial":{"value":7,"timestamp":3,"nodeId":2},"operations":[]}',
    '{"initial":{"value":10,"timestamp":5,"nodeId":2},"operations":[{"op":"write","value":20,"timestamp":4,"nodeId":9},{"op":"write","value":30,"timestamp":5,"nodeId":1},{"op":"merge","value":40,"timestamp":5,"nodeId":4},{"op":"write","value":50,"timestamp":5,"nodeId":4},{"op":"merge","value":15,"timestamp":8,"nodeId":0}]}',
    '{"initial":{"value":100,"timestamp":1,"nodeId":3},"operations":[{"op":"merge","value":99,"timestamp":1,"nodeId":3},{"op":"write","value":100,"timestamp":1,"nodeId":3},{"op":"write","value":0,"timestamp":2,"nodeId":0}]}',
    '{"initial":{"value":0,"timestamp":9007199254740990,"nodeId":1},"operations":[{"op":"write","value":9007199254740991,"timestamp":9007199254740990,"nodeId":5},{"op":"merge","value":42,"timestamp":9007199254740991,"nodeId":0},{"op":"write","value":99,"timestamp":9007199254740991,"nodeId":0}]}',
]

INVALID_INPUTS: list[str] = [
    '{"initial":{"value":1,"timestamp":0,"nodeId":0},"operations":[],"extra":1}',
    '{"initial":{"value":9007199254740992,"timestamp":0,"nodeId":0},"operations":[]}',
    '{"initial":{"value":1,"timestamp":0,"nodeId":0},"operations":[{"op":"write","value":1,"timestamp":-1,"nodeId":0}]}',
    '{"initial":{"value":1.5,"timestamp":0,"nodeId":0},"operations":[]}',
    '{"initial":{"value":0,"timestamp":0,"nodeId":0},"operations":[{"op":"merge","value":1,"timestamp":1e1,"nodeId":-0}]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=100),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_SMALL_OR_SAFE = st.one_of(st.integers(min_value=0, max_value=12), _SAFE_UINTS)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    initial = {
        "value": draw(_SAFE_UINTS),
        "timestamp": draw(_SMALL_OR_SAFE),
        "nodeId": draw(_SMALL_OR_SAFE),
    }
    n_ops = draw(st.integers(min_value=0, max_value=24))
    operations: list[dict[str, object]] = []
    for _ in range(n_ops):
        operations.append(
            {
                "op": draw(st.sampled_from(("write", "merge"))),
                "value": draw(_SAFE_UINTS),
                "timestamp": draw(_SMALL_OR_SAFE),
                "nodeId": draw(_SMALL_OR_SAFE),
            }
        )
    return json.dumps({"initial": initial, "operations": operations}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
