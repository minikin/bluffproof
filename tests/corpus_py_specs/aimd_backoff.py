from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.aimd_backoff import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[{"kind":"ack"},{"kind":"ack"},{"kind":"ack"},{"kind":"ack"},{"kind":"loss"},{"kind":"loss"},{"kind":"loss"},{"kind":"ack"}]}',
    '{"config":{"minCwnd":20,"maxCwnd":5,"initSsthresh":4,"baseBackoffMs":900,"maxBackoffMs":150},"events":[{"kind":"loss"},{"kind":"ack"}]}',
    '{"config":{"minCwnd":0,"maxCwnd":5,"initSsthresh":3,"baseBackoffMs":0,"maxBackoffMs":50},"events":[{"kind":"ack"},{"kind":"loss"},{"kind":"loss"}]}',
    '{"config":{"minCwnd":3,"maxCwnd":9007199254740991,"initSsthresh":9007199254740991,"baseBackoffMs":5000000000000000,"maxBackoffMs":9007199254740991},"events":[{"kind":"loss"},{"kind":"loss"}]}',
]

INVALID_INPUTS: list[str] = [
    '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350,"extra":1},"events":[]}',
    '{"config":{"minCwnd":2,"maxCwnd":9007199254740992,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[]}',
    '{"config":{"minCwnd":-1,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[]}',
    '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":1.5,"maxBackoffMs":350},"events":[]}',
    '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":1e1,"maxBackoffMs":350},"events":[]}',
    '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":-0,"maxBackoffMs":350},"events":[]}',
]


def _safe_uint(small_cap: int) -> st.SearchStrategy[int]:
    return st.one_of(
        st.sampled_from((0, 1, MAX_SAFE_INT)),
        st.integers(min_value=0, max_value=small_cap),
        st.integers(min_value=0, max_value=MAX_SAFE_INT),
    )


@st.composite
def _aimd_backoff_json(draw: st.DrawFn) -> str:
    cfg = {
        "minCwnd": draw(_safe_uint(32)),
        "maxCwnd": draw(_safe_uint(128)),
        "initSsthresh": draw(_safe_uint(128)),
        "baseBackoffMs": draw(_safe_uint(500)),
        "maxBackoffMs": draw(_safe_uint(5_000)),
    }
    events = draw(
        st.lists(
            st.fixed_dictionaries({"kind": st.sampled_from(("ack", "loss"))}),
            min_size=0,
            max_size=24,
        )
    )
    return json.dumps({"config": cfg, "events": events}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _aimd_backoff_json()
