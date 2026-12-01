from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.lamport_clock import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initialClocks":[0,5,2],"events":[{"nodeIdx":0,"kind":"local","remoteClock":99},{"nodeIdx":0,"kind":"send","remoteClock":40},{"nodeIdx":1,"kind":"recv","remoteClock":2},{"nodeIdx":2,"kind":"recv","remoteClock":10}]}',
    f'{{"initialClocks":[{MAX_SAFE_INT},3],"events":[{{"nodeIdx":0,"kind":"local","remoteClock":0}},{{"nodeIdx":1,"kind":"recv","remoteClock":{MAX_SAFE_INT}}},{{"nodeIdx":2,"kind":"send","remoteClock":0}}]}}',
    '{"initialClocks":[],"events":[{"nodeIdx":0,"kind":"local","remoteClock":0}]}',
    f'{{"initialClocks":[0,{MAX_SAFE_INT}],"events":[{{"nodeIdx":0,"kind":"recv","remoteClock":{MAX_SAFE_INT - 1}}}]}}',
]

INVALID_INPUTS: list[str] = [
    '{"initialClocks":[],"events":[],"extra":1}',
    '{"initialClocks":[9007199254740992],"events":[]}',
    '{"initialClocks":[-1],"events":[]}',
    '{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":1.5}]}',
    '{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":1e1}]}',
    '{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":-0}]}',
]

_SAFE_CLOCK_STRAT = st.one_of(
    st.sampled_from([0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT]),
    st.integers(min_value=0, max_value=100),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_payload_strategy(draw: st.DrawFn) -> str:
    node_count = draw(st.integers(min_value=0, max_value=6))
    node_idx_strat = (
        st.integers(min_value=0, max_value=2)
        if node_count == 0
        else st.integers(min_value=0, max_value=node_count)
    )
    initial_clocks = draw(
        st.lists(_SAFE_CLOCK_STRAT, min_size=node_count, max_size=node_count)
    )
    events = draw(
        st.lists(
            st.fixed_dictionaries(
                {
                    "nodeIdx": node_idx_strat,
                    "kind": st.sampled_from(["local", "send", "recv"]),
                    "remoteClock": _SAFE_CLOCK_STRAT,
                }
            ),
            min_size=0,
            max_size=10,
        )
    )
    return json.dumps(
        {"initialClocks": initial_clocks, "events": events},
        separators=(",", ":"),
    )


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_payload_strategy()
