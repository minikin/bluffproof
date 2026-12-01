from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.two_phase_commit import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"participantCount":2,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteYes","participantId":1},{"kind":"timeout","participantId":0}]}',
    '{"participantCount":3,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteNo","participantId":2},{"kind":"voteYes","participantId":1}]}',
    '{"participantCount":0,"events":[{"kind":"voteYes","participantId":0},{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"timeout","participantId":0},{"kind":"voteNo","participantId":0}]}',
    '{"participantCount":9007199254740991,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":9007199254740990},{"kind":"voteYes","participantId":9007199254740991}]}',
]

INVALID_INPUTS: list[str] = [
    '{"participantCount":2,"events":[],"extra":1}',
    '{"participantCount":9007199254740992,"events":[]}',
    '{"participantCount":2,"events":[{"kind":"voteYes","participantId":-1}]}',
    '{"participantCount":1.5,"events":[]}',
    '{"participantCount":1e1,"events":[]}',
    '{"participantCount":-0,"events":[]}',
    '{"participantCount":2,"events":[{"kind":"startPrepare","participantId":0,"extra":1}]}',
]

_PARTICIPANT_COUNT = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT)),
    st.integers(min_value=1, max_value=6),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    participant_count = draw(_PARTICIPANT_COUNT)
    start_first = draw(st.booleans())
    rest_count = draw(st.integers(min_value=0, max_value=16))
    events: list[dict[str, object]] = []
    if start_first:
        events.append({"kind": "startPrepare", "participantId": 0})
    for _ in range(rest_count):
        kind = draw(
            st.sampled_from(
                ("startPrepare", "voteYes", "voteYes", "voteYes", "voteNo", "timeout")
            )
        )
        if participant_count == 0:
            pid = draw(st.integers(min_value=0, max_value=2))
        else:
            pid = draw(
                st.one_of(
                    st.integers(min_value=0, max_value=participant_count - 1),
                    st.integers(
                        min_value=participant_count,
                        max_value=min(MAX_SAFE_INT, participant_count + 2),
                    ),
                )
            )
        events.append({"kind": kind, "participantId": pid})
    return json.dumps(
        {"participantCount": participant_count, "events": events}, separators=(",", ":")
    )


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
