from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.http_byte_range import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"entityLen":1000,"kind":"bounds","start":500,"end":1500}',
    '{"entityLen":1000,"kind":"suffix","start":77,"end":250}',
    '{"entityLen":50,"kind":"suffix","start":0,"end":9007199254740991}',
    '{"entityLen":9007199254740991,"kind":"open","start":9007199254740990,"end":123}',
    '{"entityLen":10,"kind":"bounds","start":8,"end":3}',
    '{"entityLen":0,"kind":"open","start":0,"end":0}',
]

INVALID_INPUTS: list[str] = [
    '{"entityLen":100,"kind":"bounds","start":0,"end":10,"extra":1}',
    '{"entityLen":9007199254740992,"kind":"bounds","start":0,"end":10}',
    '{"entityLen":100,"kind":"bounds","start":-1,"end":10}',
    '{"entityLen":100,"kind":"bounds","start":1.5,"end":10}',
    '{"entityLen":100,"kind":"bounds","start":0,"end":1e1}',
    '{"entityLen":-0,"kind":"open","start":0,"end":0}',
    '{"entityLen":100,"kind":"unknown","start":0,"end":10}',
]

_SAFE_UINT = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=1024),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    entity_len = draw(_SAFE_UINT)
    kind = draw(st.sampled_from(("bounds", "suffix", "open")))

    start_mode = draw(st.integers(min_value=0, max_value=4))
    if start_mode == 0:
        start = 0
    elif start_mode == 1:
        start = max(0, entity_len - 1)
    elif start_mode == 2:
        start = entity_len
    elif start_mode == 3:
        start = min(MAX_SAFE_INT, entity_len + 1)
    else:
        start = draw(_SAFE_UINT)

    end_mode = draw(st.integers(min_value=0, max_value=4))
    if end_mode == 0:
        end = 0
    elif end_mode == 1:
        end = start
    elif end_mode == 2:
        end = max(0, entity_len - 1)
    elif end_mode == 3:
        end = min(MAX_SAFE_INT, start + draw(st.integers(min_value=0, max_value=64)))
    else:
        end = draw(_SAFE_UINT)

    payload = {
        "entityLen": entity_len,
        "kind": kind,
        "start": start,
        "end": end,
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
