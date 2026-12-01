from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.pn_counter import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initial":{"p":[5,1],"n":[2,8]},"operations":[]}',
    '{"initial":{"p":[2,0],"n":[1,0]},"operations":[{"op":"increment","replica":1,"delta":5,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":0,"delta":9,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":4,"delta":3,"peer":{"p":[],"n":[]}},{"op":"merge","replica":0,"delta":0,"peer":{"p":[1,7,2],"n":[3,1]}},{"op":"increment","replica":2,"delta":4,"peer":{"p":[],"n":[]}}]}',
    '{"initial":{"p":[],"n":[]},"operations":[{"op":"increment","replica":0,"delta":2,"peer":{"p":[],"n":[]}},{"op":"merge","replica":0,"delta":0,"peer":{"p":[1,3],"n":[5]}},{"op":"decrement","replica":0,"delta":2,"peer":{"p":[],"n":[]}}]}',
    '{"initial":{"p":[9007199254740990,4],"n":[10]},"operations":[{"op":"increment","replica":0,"delta":5,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":0,"delta":2,"peer":{"p":[],"n":[]}}]}',
]

INVALID_INPUTS: list[str] = [
    '{"initial":{"p":[1],"n":[0]},"operations":[],"extra":1}',
    '{"initial":{"p":[9007199254740992],"n":[0]},"operations":[]}',
    '{"initial":{"p":[1],"n":[0]},"operations":[{"op":"increment","replica":0,"delta":-1,"peer":{"p":[],"n":[]}}]}',
    '{"initial":{"p":[1.5],"n":[0]},"operations":[]}',
    '{"initial":{"p":[0],"n":[0]},"operations":[{"op":"merge","replica":1e1,"delta":-0,"peer":{"p":[],"n":[]}}]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=100),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_VECS = st.lists(_SAFE_UINTS, min_size=0, max_size=5)
_STATES = st.fixed_dictionaries({"p": _VECS, "n": _VECS})


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    initial = draw(_STATES)
    n_ops = draw(st.integers(min_value=0, max_value=16))
    operations: list[dict[str, object]] = []
    for _ in range(n_ops):
        op_kind = draw(st.sampled_from(("increment", "decrement", "merge")))
        replica = draw(st.one_of(st.integers(min_value=0, max_value=6), _SAFE_UINTS))
        delta = draw(_SAFE_UINTS)
        peer = draw(_STATES)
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
