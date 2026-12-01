from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.consistent_hash import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"vnodes":[{"hash":10,"nodeId":2},{"hash":25,"nodeId":1},{"hash":40,"nodeId":2},{"hash":70,"nodeId":3}],"keyHash":30,"replicationFactor":3}',
    '{"vnodes":[{"hash":5,"nodeId":10},{"hash":15,"nodeId":10},{"hash":30,"nodeId":20}],"keyHash":99,"replicationFactor":5}',
    '{"vnodes":[],"keyHash":42,"replicationFactor":3}',
    '{"vnodes":[{"hash":100,"nodeId":7},{"hash":9007199254740991,"nodeId":9}],"keyHash":9007199254740991,"replicationFactor":0}',
]

INVALID_INPUTS: list[str] = [
    '{"vnodes":[],"keyHash":0,"replicationFactor":1,"extra":1}',
    '{"vnodes":[{"hash":9007199254740992,"nodeId":1}],"keyHash":0,"replicationFactor":1}',
    '{"vnodes":[{"hash":10,"nodeId":-1}],"keyHash":0,"replicationFactor":1}',
    '{"vnodes":[{"hash":10.5,"nodeId":1}],"keyHash":0,"replicationFactor":1}',
    '{"vnodes":[],"keyHash":1e1,"replicationFactor":-0}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=200),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_NODE_IDS = st.one_of(st.integers(min_value=0, max_value=5), _SAFE_UINTS)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    n_vnodes = draw(st.integers(min_value=0, max_value=16))
    vnodes: list[dict[str, int]] = []
    for _ in range(n_vnodes):
        vnodes.append(
            {
                "hash": draw(_SAFE_UINTS),
                "nodeId": draw(_NODE_IDS),
            }
        )
    if draw(st.booleans()):
        vnodes.sort(key=lambda v: v["hash"])
    key_hash = draw(_SAFE_UINTS)
    rep = draw(
        st.one_of(
            st.just(0),
            st.integers(min_value=1, max_value=8),
            _SAFE_UINTS,
        )
    )
    return json.dumps(
        {
            "vnodes": vnodes,
            "keyHash": key_hash,
            "replicationFactor": rep,
        },
        separators=(",", ":"),
    )


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
