from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.smooth_wrr import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"nodes":[{"nodeId":10,"weight":5},{"nodeId":20,"weight":1},{"nodeId":30,"weight":1}],"requests":[{"requestId":1},{"requestId":2},{"requestId":3},{"requestId":4},{"requestId":5},{"requestId":6},{"requestId":7}]}',
    '{"nodes":[{"nodeId":1,"weight":3},{"nodeId":2,"weight":0}],"requests":[{"requestId":1}]}',
    '{"nodes":[{"nodeId":101,"weight":9007199254740991},{"nodeId":102,"weight":9007199254740991}],"requests":[{"requestId":9}]}',
    '{"nodes":[],"requests":[{"requestId":1}]}',
]

INVALID_INPUTS: list[str] = [
    '{"nodes":[],"requests":[],"extra":1}',
    '{"nodes":[{"nodeId":1,"weight":9007199254740992}],"requests":[]}',
    '{"nodes":[{"nodeId":1,"weight":-1}],"requests":[]}',
    '{"nodes":[{"nodeId":1,"weight":1.5}],"requests":[]}',
    '{"nodes":[{"nodeId":1e1,"weight":1}],"requests":[{"requestId":-0}]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=1, max_value=20),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    n_nodes = draw(st.integers(min_value=0, max_value=6))
    nodes: list[dict[str, int]] = []
    for _ in range(n_nodes):
        node_id = draw(_SAFE_UINTS)
        weight = draw(
            st.one_of(
                st.just(0),
                st.integers(min_value=1, max_value=20),
                st.sampled_from((MAX_SAFE_INT - 1, MAX_SAFE_INT)),
            )
        )
        nodes.append({"nodeId": node_id, "weight": weight})

    n_reqs = draw(st.integers(min_value=0, max_value=20))
    requests = [{"requestId": draw(_SAFE_UINTS)} for _ in range(n_reqs)]
    return json.dumps({"nodes": nodes, "requests": requests}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
