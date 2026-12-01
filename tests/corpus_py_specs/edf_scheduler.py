from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.edf_scheduler import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"tasks":[{"taskId":20,"deadline":10,"execTime":3},{"taskId":10,"deadline":5,"execTime":2},{"taskId":5,"deadline":10,"execTime":4},{"taskId":99,"deadline":1,"execTime":0}],"stepTicks":7}',
    '{"tasks":[{"taskId":3,"deadline":4,"execTime":3}],"stepTicks":10}',
    '{"tasks":[{"taskId":8,"deadline":2,"execTime":5},{"taskId":2,"deadline":2,"execTime":0}],"stepTicks":0}',
    '{"tasks":[{"taskId":1,"deadline":9007199254740991,"execTime":9007199254740991}],"stepTicks":9007199254740990}',
    '{"tasks":[],"stepTicks":5}',
]

INVALID_INPUTS: list[str] = [
    '{"tasks":[],"stepTicks":5,"extra":1}',
    '{"tasks":[{"taskId":1,"deadline":2,"execTime":9007199254740992}],"stepTicks":1}',
    '{"tasks":[{"taskId":1,"deadline":-1,"execTime":2}],"stepTicks":1}',
    '{"tasks":[],"stepTicks":1.5}',
    '{"tasks":[{"taskId":1e1,"deadline":1,"execTime":1}],"stepTicks":-0}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=25),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    n_tasks = draw(st.integers(min_value=0, max_value=10))
    tasks: list[dict[str, int]] = []
    for _ in range(n_tasks):
        task_id = draw(st.one_of(st.integers(min_value=0, max_value=10), _SAFE_UINTS))
        deadline = draw(st.one_of(st.integers(min_value=0, max_value=15), _SAFE_UINTS))
        exec_time = draw(
            st.one_of(
                st.just(0),
                st.integers(min_value=1, max_value=20),
                _SAFE_UINTS,
            )
        )
        tasks.append({"taskId": task_id, "deadline": deadline, "execTime": exec_time})

    step_ticks = draw(
        st.one_of(
            st.just(0),
            st.integers(min_value=1, max_value=50),
            _SAFE_UINTS,
        )
    )
    return json.dumps({"tasks": tasks, "stepTicks": step_ticks}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
