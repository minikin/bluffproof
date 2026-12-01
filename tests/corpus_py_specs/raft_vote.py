from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.raft_vote import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initialState":{"currentTerm":2,"votedFor":null,"lastLogTerm":2,"lastLogIndex":5},"requests":[{"term":1,"candidateId":10,"lastLogTerm":3,"lastLogIndex":1},{"term":2,"candidateId":11,"lastLogTerm":2,"lastLogIndex":5},{"term":2,"candidateId":12,"lastLogTerm":3,"lastLogIndex":9},{"term":2,"candidateId":11,"lastLogTerm":2,"lastLogIndex":5},{"term":3,"candidateId":12,"lastLogTerm":2,"lastLogIndex":4},{"term":3,"candidateId":13,"lastLogTerm":3,"lastLogIndex":1},{"term":3,"candidateId":11,"lastLogTerm":3,"lastLogIndex":2}]}',
    '{"initialState":{"currentTerm":4,"votedFor":9,"lastLogTerm":3,"lastLogIndex":100},"requests":[{"term":5,"candidateId":1,"lastLogTerm":4,"lastLogIndex":0}]}',
    '{"initialState":{"currentTerm":9007199254740991,"votedFor":7,"lastLogTerm":10,"lastLogIndex":50},"requests":[{"term":9007199254740991,"candidateId":8,"lastLogTerm":99,"lastLogIndex":99},{"term":9007199254740991,"candidateId":7,"lastLogTerm":10,"lastLogIndex":49}]}',
    '{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[],"extra":1}',
    '{"initialState":{"currentTerm":9007199254740992,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
    '{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[{"term":-1,"candidateId":1,"lastLogTerm":0,"lastLogIndex":0}]}',
    '{"initialState":{"currentTerm":1.5,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
    '{"initialState":{"currentTerm":1e1,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
    '{"initialState":{"currentTerm":-0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
    '{"initialState":{"currentTerm":0,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
]

_SAFE_UINT = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=20),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)

_CANDIDATE_ID = st.one_of(
    st.integers(min_value=0, max_value=4),
    _SAFE_UINT,
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    current_term = draw(_SAFE_UINT)
    voted_for = draw(st.none() | _CANDIDATE_ID)
    last_log_term = draw(_SAFE_UINT)
    last_log_index = draw(_SAFE_UINT)

    req_count = draw(st.integers(min_value=0, max_value=16))
    requests: list[dict[str, int]] = []
    cursor = current_term

    for _ in range(req_count):
        term_mode = draw(st.integers(min_value=0, max_value=4))
        if term_mode == 0:
            term = max(0, cursor - 1)
        elif term_mode in (1, 2):
            term = cursor
        elif term_mode == 3:
            cursor = min(MAX_SAFE_INT, cursor + 1)
            term = cursor
        else:
            term = draw(_SAFE_UINT)

        candidate_id = draw(_CANDIDATE_ID)

        lt_mode = draw(st.integers(min_value=0, max_value=3))
        if lt_mode == 0:
            req_lt = max(0, last_log_term - 1)
        elif lt_mode == 1:
            req_lt = last_log_term
        elif lt_mode == 2:
            req_lt = min(MAX_SAFE_INT, last_log_term + 1)
        else:
            req_lt = draw(_SAFE_UINT)

        li_mode = draw(st.integers(min_value=0, max_value=3))
        if li_mode == 0:
            req_li = max(0, last_log_index - 1)
        elif li_mode == 1:
            req_li = last_log_index
        elif li_mode == 2:
            req_li = min(MAX_SAFE_INT, last_log_index + 1)
        else:
            req_li = draw(_SAFE_UINT)

        requests.append(
            {
                "term": term,
                "candidateId": candidate_id,
                "lastLogTerm": req_lt,
                "lastLogIndex": req_li,
            }
        )

    payload = {
        "initialState": {
            "currentTerm": current_term,
            "votedFor": voted_for,
            "lastLogTerm": last_log_term,
            "lastLogIndex": last_log_index,
        },
        "requests": requests,
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
