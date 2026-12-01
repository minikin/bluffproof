from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.circuit_breaker import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[{"kind":"probe","timestampMs":10},{"kind":"failure","timestampMs":20},{"kind":"failure","timestampMs":35},{"kind":"probe","timestampMs":84},{"kind":"success","timestampMs":84},{"kind":"probe","timestampMs":85},{"kind":"success","timestampMs":90},{"kind":"failure","timestampMs":97},{"kind":"probe","timestampMs":147},{"kind":"success","timestampMs":150},{"kind":"success","timestampMs":160},{"kind":"success","timestampMs":170}]}',
    '{"config":{"failureThreshold":0,"openTimeoutMs":25,"halfOpenSuccesses":0},"events":[{"kind":"failure","timestampMs":100},{"kind":"probe","timestampMs":60},{"kind":"success","timestampMs":125}]}',
    '{"config":{"failureThreshold":3,"openTimeoutMs":100,"halfOpenSuccesses":2},"events":[{"kind":"failure","timestampMs":9007199254740990},{"kind":"failure","timestampMs":9007199254740990},{"kind":"success","timestampMs":9007199254740990},{"kind":"failure","timestampMs":9007199254740991},{"kind":"failure","timestampMs":9007199254740991},{"kind":"failure","timestampMs":9007199254740991},{"kind":"probe","timestampMs":9007199254740991}]}',
    '{"config":{"failureThreshold":3,"openTimeoutMs":40,"halfOpenSuccesses":2},"events":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3,"extra":1},"events":[]}',
    '{"config":{"failureThreshold":9007199254740992,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[]}',
    '{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[{"kind":"probe","timestampMs":-1}]}',
    '{"config":{"failureThreshold":2,"openTimeoutMs":1.5,"halfOpenSuccesses":3},"events":[]}',
    '{"config":{"failureThreshold":2,"openTimeoutMs":1e1,"halfOpenSuccesses":3},"events":[]}',
    '{"config":{"failureThreshold":2,"openTimeoutMs":-0,"halfOpenSuccesses":3},"events":[]}',
]


@st.composite
def _circuit_breaker_json(draw: st.DrawFn) -> str:
    threshold_strat = st.one_of(
        st.sampled_from((0, 1, MAX_SAFE_INT)),
        st.integers(min_value=1, max_value=6),
    )
    timeout_strat = st.one_of(
        st.sampled_from((0, 1, MAX_SAFE_INT)),
        st.integers(min_value=0, max_value=200),
        st.integers(min_value=0, max_value=MAX_SAFE_INT),
    )
    cfg = {
        "failureThreshold": draw(threshold_strat),
        "openTimeoutMs": draw(timeout_strat),
        "halfOpenSuccesses": draw(threshold_strat),
    }

    n_events = draw(st.integers(min_value=0, max_value=24))
    events: list[dict[str, object]] = []
    high_ts = 0
    for _ in range(n_events):
        kind = draw(st.sampled_from(("probe", "success", "failure")))
        mode = draw(st.sampled_from(("same", "forward", "skew", "exact")))
        if mode == "same":
            ts = high_ts
        elif mode == "forward":
            high_ts = min(MAX_SAFE_INT, high_ts + draw(st.integers(min_value=1, max_value=150)))
            ts = high_ts
        elif mode == "skew":
            ts = max(0, high_ts - draw(st.integers(min_value=1, max_value=60)))
        else:
            ts = draw(
                st.one_of(
                    st.sampled_from((0, MAX_SAFE_INT)),
                    st.integers(min_value=0, max_value=MAX_SAFE_INT),
                )
            )
            if ts > high_ts:
                high_ts = ts
        events.append({"kind": kind, "timestampMs": ts})

    return json.dumps({"config": cfg, "events": events}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _circuit_breaker_json()
