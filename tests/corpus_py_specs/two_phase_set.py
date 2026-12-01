from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.two_phase_set import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initial":{"addSet":[5,2,5,1],"removeSet":[2,9]},"operations":[]}',
    '{"initial":{"addSet":[10],"removeSet":[]},"operations":[{"op":"add","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"remove","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"merge","element":20,"peer":{"addSet":[20,30],"removeSet":[10]}},{"op":"lookup","element":30,"peer":{"addSet":[],"removeSet":[]}}]}',
    '{"initial":{"addSet":[],"removeSet":[]},"operations":[{"op":"remove","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":3,"peer":{"addSet":[],"removeSet":[]}}]}',
    '{"initial":{"addSet":[9007199254740991,0],"removeSet":[]},"operations":[{"op":"lookup","element":9007199254740991,"peer":{"addSet":[],"removeSet":[]}},{"op":"merge","element":9007199254740991,"peer":{"addSet":[1],"removeSet":[9007199254740991]}},{"op":"lookup","element":9007199254740991,"peer":{"addSet":[],"removeSet":[]}}]}',
]

INVALID_INPUTS: list[str] = [
    '{"initial":{"addSet":[1],"removeSet":[]},"operations":[],"extra":1}',
    '{"initial":{"addSet":[9007199254740992],"removeSet":[]},"operations":[]}',
    '{"initial":{"addSet":[1],"removeSet":[]},"operations":[{"op":"add","element":-1,"peer":{"addSet":[],"removeSet":[]}}]}',
    '{"initial":{"addSet":[1.5],"removeSet":[]},"operations":[]}',
    '{"initial":{"addSet":[0],"removeSet":[]},"operations":[{"op":"lookup","element":1e1,"peer":{"addSet":[],"removeSet":[-0]}}]}',
]

_ELEMS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=15),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_SET_LISTS = st.lists(_ELEMS, min_size=0, max_size=5)
_STATES = st.fixed_dictionaries({"addSet": _SET_LISTS, "removeSet": _SET_LISTS})


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    initial = draw(_STATES)
    n_ops = draw(st.integers(min_value=0, max_value=18))
    operations: list[dict[str, object]] = []
    for _ in range(n_ops):
        operations.append(
            {
                "op": draw(st.sampled_from(("add", "remove", "lookup", "merge"))),
                "element": draw(_ELEMS),
                "peer": draw(_STATES),
            }
        )
    return json.dumps({"initial": initial, "operations": operations}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
