from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.vector_clock import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initialClocks":[[0,0,0],[0,0,0],[0,0,0]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"tick","nodeA":1,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"merge","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":2,"nodeB":2},{"kind":"merge","nodeA":2,"nodeB":1},{"kind":"tick","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":2},{"kind":"compare","nodeA":1,"nodeB":2},{"kind":"tick","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":2}]}',
    '{"initialClocks":[[9007199254740991,2,99],[1]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"tick","nodeA":5,"nodeB":0},{"kind":"merge","nodeA":1,"nodeB":0},{"kind":"tick","nodeA":1,"nodeB":0},{"kind":"compare","nodeA":1,"nodeB":0}]}',
    '{"initialClocks":[],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"merge","nodeA":0,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":0}]}',
    '{"initialClocks":[[2,5],[7,1]],"operations":[{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"merge","nodeA":0,"nodeB":1},{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"compare","nodeA":1,"nodeB":0}]}',
]

INVALID_INPUTS: list[str] = [
    '{"initialClocks":[[0]],"operations":[],"extra":1}',
    '{"initialClocks":[[9007199254740992]],"operations":[]}',
    '{"initialClocks":[[-1]],"operations":[]}',
    '{"initialClocks":[[1.5]],"operations":[]}',
    '{"initialClocks":[[1e1]],"operations":[]}',
    '{"initialClocks":[[-0]],"operations":[]}',
    '{"initialClocks":[[0]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0,"extra":1}]}',
]

_SAFE_VAL = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=32),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    node_count = draw(st.integers(min_value=0, max_value=5))
    initial_clocks: list[list[int]] = []
    for _ in range(node_count):
        ragged = draw(st.integers(min_value=0, max_value=4)) == 0
        row_len = draw(st.integers(min_value=0, max_value=node_count + 2)) if ragged else node_count
        initial_clocks.append(draw(st.lists(_SAFE_VAL, min_size=row_len, max_size=row_len)))

    op_count = draw(st.integers(min_value=0, max_value=16))
    operations: list[dict[str, object]] = []
    for _ in range(op_count):
        kind = draw(st.sampled_from(("tick", "merge", "compare")))
        if node_count == 0:
            node_a = draw(st.integers(min_value=0, max_value=2))
            node_b = draw(st.integers(min_value=0, max_value=2))
        else:
            node_a = draw(
                st.one_of(
                    st.integers(min_value=0, max_value=node_count - 1),
                    st.integers(min_value=0, max_value=node_count + 2),
                )
            )
            node_b = draw(
                st.one_of(
                    st.integers(min_value=0, max_value=node_count - 1),
                    st.integers(min_value=0, max_value=node_count + 2),
                )
            )
        operations.append({"kind": kind, "nodeA": node_a, "nodeB": node_b})

    return json.dumps({"initialClocks": initial_clocks, "operations": operations}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
