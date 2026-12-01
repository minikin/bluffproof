from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.leb128 import (SPEC_SLUG, evaluate_wire, encode_u64)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"value":624485,"bytes":[128,0]}',
    '{"value":9007199254740991,"bytes":[255,255,255,255,255,255,255,15]}',
    '{"value":0,"bytes":[128,128,128,128,128,128,128,16]}',
    '{"value":128,"bytes":[129,255]}',
    '{"value":127,"bytes":[]}',
    '{"value":1,"bytes":[0,0]}',
    '{"value":42,"bytes":[256]}',
]

INVALID_INPUTS: list[str] = [
    '{"value":0,"bytes":[],"extra":1}',
    '{"value":9007199254740992,"bytes":[]}',
    '{"value":0,"bytes":[-1]}',
    '{"value":1.5,"bytes":[0]}',
    '{"value":1e1,"bytes":[0]}',
    '{"value":-0,"bytes":[0]}',
]


def input_json_strategy() -> st.SearchStrategy[str]:
    value_st = st.one_of(
        st.sampled_from((0, 1, 127, 128, 16_384, 624_485, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
        st.integers(min_value=0, max_value=MAX_SAFE_INT),
    )
    bytes_st = st.one_of(
        value_st.map(encode_u64),
        st.sampled_from(
            (
                [],
                [128, 0],
                [128, 128, 0],
                [128],
                [0, 0],
                [256],
                [255, 255, 255, 255, 255, 255, 255, 16],
            )
        ),
        st.lists(st.integers(min_value=0, max_value=255), min_size=0, max_size=10),
    )
    payload_st = st.fixed_dictionaries({"value": value_st, "bytes": bytes_st})
    return payload_st.map(lambda p: json.dumps(p, separators=(",", ":")))
