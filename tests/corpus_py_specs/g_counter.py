from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.g_counter import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initial":[2,5,1],"operations":[]}',
    '{"initial":[1,0,2],"operations":[{"op":"increment","replica":1,"delta":4,"peer":[]},{"op":"increment","replica":5,"delta":3,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[0,7,1]},{"op":"merge","replica":0,"delta":0,"peer":[3,2,2,5]},{"op":"increment","replica":3,"delta":2,"peer":[]}]}',
    '{"initial":[],"operations":[{"op":"increment","replica":0,"delta":2,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[4,1]},{"op":"increment","replica":0,"delta":0,"peer":[]}]}',
    '{"initial":[9007199254740990,5],"operations":[{"op":"increment","replica":0,"delta":10,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[1,100]}]}',
]

INVALID_INPUTS: list[str] = [
    '{"initial":[1],"operations":[],"extra":1}',
    '{"initial":[9007199254740992],"operations":[]}',
    '{"initial":[1],"operations":[{"op":"increment","replica":0,"delta":-1,"peer":[]}]}',
    '{"initial":[1.5],"operations":[]}',
    '{"initial":[0],"operations":[{"op":"merge","replica":1e1,"delta":-0,"peer":[]}]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=100),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_VECS = st.lists(_SAFE_UINTS, min_size=0, max_size=6)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    initial = draw(_VECS)
    n_ops = draw(st.integers(min_value=0, max_value=20))
    operations: list[dict[str, object]] = []
    for _ in range(n_ops):
        op_kind = draw(st.sampled_from(("increment", "merge")))
        replica = draw(st.one_of(st.integers(min_value=0, max_value=7), _SAFE_UINTS))
        delta = draw(_SAFE_UINTS)
        peer = draw(_VECS)
        operations.append(
            {
                "op": op_kind,
                "replica": replica,
                "delta": delta,
                "peer": peer,
            }
        )
    return json.dumps({"initial": initial, "operations": operations}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
