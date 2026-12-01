from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.totp_window import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":99},"attempts":[{"nowSec":3005,"candidateStep":100},{"nowSec":3015,"candidateStep":100},{"nowSec":3030,"candidateStep":101},{"nowSec":3030,"candidateStep":100},{"nowSec":3030,"candidateStep":103}]}',
    '{"config":{"stepSec":30,"windowSteps":2,"lastAcceptedStep":0},"attempts":[{"nowSec":29,"candidateStep":0},{"nowSec":29,"candidateStep":2},{"nowSec":120,"candidateStep":3}]}',
    '{"config":{"stepSec":0,"windowSteps":1,"lastAcceptedStep":50},"attempts":[{"nowSec":3000,"candidateStep":100}]}',
    '{"config":{"stepSec":1,"windowSteps":5,"lastAcceptedStep":9007199254740989},"attempts":[{"nowSec":9007199254740990,"candidateStep":9007199254740991}]}',
    '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":42},"attempts":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":0},"attempts":[],"extra":1}',
    '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":9007199254740992},"attempts":[]}',
    '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":0},"attempts":[{"nowSec":-1,"candidateStep":0}]}',
    '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":1.5},"attempts":[]}',
    '{"config":{"stepSec":1e1,"windowSteps":1,"lastAcceptedStep":0},"attempts":[]}',
    '{"config":{"stepSec":30,"windowSteps":-0,"lastAcceptedStep":0},"attempts":[]}',
    '{"config":{"stepSec":30,"windowSteps":1},"attempts":[]}',
]

_SAFE_UINT = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=200),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)

_STEP_SEC = st.one_of(
    st.sampled_from((0, 1, 30)),
    _SAFE_UINT,
)

_WINDOW_STEPS = st.one_of(
    st.integers(min_value=0, max_value=4),
    _SAFE_UINT,
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    step_sec = draw(_STEP_SEC)
    window_steps = draw(_WINDOW_STEPS)
    last_accepted_step = draw(_SAFE_UINT)

    attempt_count = draw(st.integers(min_value=0, max_value=12))
    attempts: list[dict[str, int]] = []
    cursor = 0 if step_sec == 0 else min(MAX_SAFE_INT, min(last_accepted_step, 1_000_000) * step_sec)

    for _ in range(attempt_count):
        now_mode = draw(st.integers(min_value=0, max_value=3))
        if now_mode == 0:
            now_sec = cursor
        elif now_mode == 1:
            cursor = min(MAX_SAFE_INT, cursor + min(step_sec, 120))
            now_sec = cursor
        elif now_mode == 2:
            now_sec = max(0, cursor - min(step_sec, 60))
        else:
            now_sec = draw(_SAFE_UINT)

        cur_step = 0 if step_sec == 0 else now_sec // step_sec
        bounded_win = min(window_steps, 10)
        cand_mode = draw(st.integers(min_value=0, max_value=5))
        if cand_mode == 0:
            candidate_step = max(0, cur_step - bounded_win)
        elif cand_mode == 1:
            candidate_step = cur_step
        elif cand_mode == 2:
            candidate_step = min(MAX_SAFE_INT, cur_step + 1)
        elif cand_mode == 3:
            candidate_step = min(MAX_SAFE_INT, cur_step + bounded_win)
        elif cand_mode == 4:
            candidate_step = min(MAX_SAFE_INT, cur_step + bounded_win + 1)
        else:
            candidate_step = draw(_SAFE_UINT)

        attempts.append({"nowSec": now_sec, "candidateStep": candidate_step})

    payload = {
        "config": {
            "stepSec": step_sec,
            "windowSteps": window_steps,
            "lastAcceptedStep": last_accepted_step,
        },
        "attempts": attempts,
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
