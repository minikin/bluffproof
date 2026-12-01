from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.utf8_validator import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"bytes":[65,195,169,226,130,172,240,159,152,128]}',
    '{"bytes":[65,192,175]}',
    '{"bytes":[237,160,128]}',
    '{"bytes":[244,144,128,128]}',
    '{"bytes":[195,169,226,130]}',
    '{"bytes":[65,128]}',
    '{"bytes":[]}',
    '{"bytes":[65,256]}',
]

INVALID_INPUTS: list[str] = [
    '{"bytes":[],"extra":1}',
    '{"bytes":[9007199254740992]}',
    '{"bytes":[-1]}',
    '{"bytes":[1.5]}',
    '{"bytes":[1e1]}',
    '{"bytes":[-0]}',
]


def _encode_scalar(cp: int) -> list[int]:
    if cp <= 0x7F:
        return [cp]
    if cp <= 0x7FF:
        return [0xC0 + cp // 64, 0x80 + (cp % 64)]
    if cp <= 0xFFFF:
        return [0xE0 + cp // 4096, 0x80 + ((cp // 64) % 64), 0x80 + (cp % 64)]
    return [
        0xF0 + cp // 262144,
        0x80 + ((cp // 4096) % 64),
        0x80 + ((cp // 64) % 64),
        0x80 + (cp % 64),
    ]


def input_json_strategy() -> st.SearchStrategy[str]:
    scalar_st = st.one_of(
        st.integers(min_value=0, max_value=0x7F),
        st.integers(min_value=0x80, max_value=0x7FF),
        st.integers(min_value=0x800, max_value=0xD7FF),
        st.integers(min_value=0xE000, max_value=0xFFFF),
        st.integers(min_value=0x10000, max_value=0x10FFFF),
    )
    valid_seq_st = st.lists(scalar_st, min_size=0, max_size=6).map(
        lambda cps: [b for cp in cps for b in _encode_scalar(cp)]
    )
    edge_seq_st = st.sampled_from(
        (
            [],
            [0x80],
            [0xC0, 0xAF],
            [0xE0, 0x80, 0xAF],
            [0xF0, 0x80, 0x80, 0xAF],
            [0xED, 0xA0, 0x80],
            [0xED, 0xBF, 0xBF],
            [0xF4, 0x90, 0x80, 0x80],
            [0xF8, 0x88, 0x80, 0x80],
            [0x41, 0xE2, 0x82],
            [0x41, 0x100],
            [MAX_SAFE_INT],
        )
    )
    bytes_st = st.one_of(
        valid_seq_st,
        edge_seq_st,
        st.lists(st.integers(min_value=0, max_value=255), min_size=0, max_size=10),
    )
    return bytes_st.map(lambda b: json.dumps({"bytes": b}, separators=(",", ":")))
