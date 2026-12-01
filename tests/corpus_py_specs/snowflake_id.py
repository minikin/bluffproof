from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.snowflake_id import (SPEC_SLUG, evaluate_wire, MAX_REL_TS, MAX_WORKER_ID, MAX_SEQ_CAP)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"config":{"epochMs":1000,"workerId":5,"initialTimeMs":1010,"maxSeq":2},"requests":[{"requestId":1,"timestampMs":1010},{"requestId":2,"timestampMs":1010},{"requestId":3,"timestampMs":1010},{"requestId":4,"timestampMs":1005},{"requestId":5,"timestampMs":1015}]}',
    '{"config":{"epochMs":500,"workerId":300,"initialTimeMs":400,"maxSeq":0},"requests":[{"requestId":10,"timestampMs":450},{"requestId":11,"timestampMs":450}]}',
    '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":34359738367,"maxSeq":1},"requests":[{"requestId":1,"timestampMs":34359738367},{"requestId":2,"timestampMs":34359738367},{"requestId":3,"timestampMs":34359738367}]}',
    '{"config":{"epochMs":9007199254740991,"workerId":9007199254740991,"initialTimeMs":0,"maxSeq":9007199254740991},"requests":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":0,"maxSeq":1,"extra":1},"requests":[]}',
    '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":9007199254740992,"maxSeq":1},"requests":[]}',
    '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":0,"maxSeq":1},"requests":[{"requestId":1,"timestampMs":-1}]}',
    '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":1.5,"maxSeq":1},"requests":[]}',
    '{"config":{"epochMs":1e1,"workerId":-0,"initialTimeMs":0,"maxSeq":1},"requests":[]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_REL_TS, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=5_000),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    epoch_ms = draw(st.one_of(st.integers(min_value=0, max_value=5_000), _SAFE_UINTS))
    worker_id = draw(
        st.one_of(
            st.integers(min_value=0, max_value=300),
            st.sampled_from((0, MAX_WORKER_ID, MAX_SAFE_INT)),
        )
    )
    initial_time_ms = draw(_SAFE_UINTS)
    max_seq = draw(
        st.one_of(
            st.integers(min_value=0, max_value=5),
            st.sampled_from((0, 1, MAX_SEQ_CAP, MAX_SAFE_INT)),
        )
    )
    n_reqs = draw(st.integers(min_value=0, max_value=24))
    clock = max(initial_time_ms, epoch_ms)
    requests: list[dict[str, int]] = []
    for idx in range(n_reqs):
        mode = draw(st.sampled_from(("same", "fwd", "skew", "exact")))
        if mode == "same":
            ts = clock
        elif mode == "fwd":
            clock = min(MAX_SAFE_INT, clock + draw(st.integers(min_value=1, max_value=20)))
            ts = clock
        elif mode == "skew":
            ts = max(0, clock - draw(st.integers(min_value=1, max_value=20)))
        else:
            ts = draw(_SAFE_UINTS)
            clock = max(clock, ts)
        requests.append({"requestId": idx + 1, "timestampMs": ts})
    return json.dumps(
        {
            "config": {
                "epochMs": epoch_ms,
                "workerId": worker_id,
                "initialTimeMs": initial_time_ms,
                "maxSeq": max_seq,
            },
            "requests": requests,
        },
        separators=(",", ":"),
    )


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
