from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.luhn_checksum import (SPEC_SLUG, evaluate_wire, _all_digits, compute_check_digit)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"payload":[7,9,9,2,7,3,9,8,7,1],"candidate":[7,9,9,2,7,3,9,8,7,1,3]}',
    '{"payload":[],"candidate":[]}',
    '{"payload":[4,9,9,2,7,3,9,8,7,1],"candidate":[4,9,9,2,7,3,9,8,7,1,7]}',
    '{"payload":[1,10,3],"candidate":[9007199254740991]}',
]

INVALID_INPUTS: list[str] = [
    '{"payload":[1],"candidate":[1],"extra":1}',
    '{"payload":[9007199254740992],"candidate":[]}',
    '{"payload":[1],"candidate":[-1]}',
    '{"payload":[1.5],"candidate":[]}',
    '{"payload":[1e1],"candidate":[-0]}',
]

_DIGITS_OR_OOB = st.one_of(
    st.integers(min_value=0, max_value=9),
    st.integers(min_value=0, max_value=9),
    st.integers(min_value=0, max_value=9),
    st.sampled_from((10, 99, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
)
_DIGIT_LISTS = st.lists(_DIGITS_OR_OOB, min_size=0, max_size=18)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    payload = draw(_DIGIT_LISTS)
    mode = draw(st.integers(min_value=0, max_value=4))
    if mode == 0:
        candidate: list[int] = []
    elif mode <= 2 and _all_digits(payload):
        candidate = [*payload, compute_check_digit(payload)]
        if mode == 2 and candidate:
            idx = draw(st.integers(min_value=0, max_value=len(candidate) - 1))
            delta = draw(st.integers(min_value=1, max_value=9))
            candidate[idx] = (candidate[idx] + delta) % 10
    else:
        candidate = draw(_DIGIT_LISTS)
    return json.dumps({"payload": payload, "candidate": candidate}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
