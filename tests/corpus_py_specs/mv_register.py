from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.mv_register import (SPEC_SLUG, evaluate_wire, MAX_REPLICAS)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"nodeCount":2,"initial":[],"operations":[{"kind":"write","replica":0,"value":10,"peer":[]},{"kind":"merge","replica":0,"value":0,"peer":[{"value":20,"versionClock":[0,1]}]},{"kind":"merge","replica":0,"value":0,"peer":[{"value":5,"versionClock":[1,0]},{"value":30,"versionClock":[1,1]}]},{"kind":"write","replica":1,"value":40,"peer":[]},{"kind":"write","replica":2,"value":99,"peer":[]}]}',
    '{"nodeCount":2,"initial":[{"value":25,"versionClock":[1,2,99]},{"value":15,"versionClock":[1]},{"value":15,"versionClock":[1,2]}],"operations":[]}',
    '{"nodeCount":1,"initial":[{"value":7,"versionClock":[9007199254740991]}],"operations":[{"kind":"write","replica":0,"value":8,"peer":[]}]}',
    '{"nodeCount":100,"initial":[{"value":3,"versionClock":[1,2]}],"operations":[{"kind":"write","replica":0,"value":9,"peer":[]}]}',
]

INVALID_INPUTS: list[str] = [
    '{"nodeCount":2,"initial":[],"operations":[],"extra":1}',
    '{"nodeCount":2,"initial":[{"value":9007199254740992,"versionClock":[0,0]}],"operations":[]}',
    '{"nodeCount":2,"initial":[],"operations":[{"kind":"write","replica":-1,"value":1,"peer":[]}]}',
    '{"nodeCount":1.5,"initial":[],"operations":[]}',
    '{"nodeCount":2,"initial":[{"value":1,"versionClock":[1e1,-0]}],"operations":[]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=20),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_SIBLINGS = st.fixed_dictionaries(
    {
        "value": _SAFE_UINTS,
        "versionClock": st.lists(_SAFE_UINTS, min_size=0, max_size=5),
    }
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    node_count = draw(
        st.one_of(
            st.sampled_from((0, MAX_REPLICAS, MAX_SAFE_INT)),
            st.integers(min_value=1, max_value=5),
        )
    )
    initial = draw(st.lists(_SIBLINGS, min_size=0, max_size=4))
    n_ops = draw(st.integers(min_value=0, max_value=12))
    operations: list[dict[str, object]] = []
    for _ in range(n_ops):
        operations.append(
            {
                "kind": draw(st.sampled_from(("write", "merge"))),
                "replica": draw(st.one_of(st.integers(min_value=0, max_value=5), _SAFE_UINTS)),
                "value": draw(_SAFE_UINTS),
                "peer": draw(st.lists(_SIBLINGS, min_size=0, max_size=4)),
            }
        )
    return json.dumps(
        {"nodeCount": node_count, "initial": initial, "operations": operations},
        separators=(",", ":"),
    )


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
