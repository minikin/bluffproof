from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.specs.ipv4_cidr import (SPEC_SLUG, evaluate_wire, _is_valid_addr, _to_u32, _from_u32, _block_size)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":42}}',
    '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":20,"c":30,"d":40},"prefix":32},"probeIp":{"a":255,"b":255,"c":255,"d":255}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":5},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":33},"probeIp":{"a":192,"b":168,"c":1,"d":5}}',
    '{"primary":{"addr":{"a":172,"b":16,"c":0,"d":0},"prefix":16},"other":{"addr":{"a":172,"b":17,"c":0,"d":0},"prefix":16},"probeIp":{"a":172,"b":16,"c":255,"d":255}}',
]

INVALID_INPUTS: list[str] = [
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24,"extra":1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":9007199254740992},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":-1,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24.5},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":1e1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":-0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
]

_OCTET_STRAT = st.one_of(
    st.integers(min_value=0, max_value=255),
    st.integers(min_value=0, max_value=255),
    st.integers(min_value=256, max_value=300),
)


@st.composite
def _cidr_block(draw: st.DrawFn) -> dict[str, object]:
    addr = (
        draw(_OCTET_STRAT),
        draw(_OCTET_STRAT),
        draw(_OCTET_STRAT),
        draw(_OCTET_STRAT),
    )
    prefix = draw(
        st.one_of(
            st.sampled_from((0, 8, 16, 24, 31, 32)),
            st.integers(min_value=0, max_value=32),
            st.integers(min_value=33, max_value=40),
        )
    )
    align = draw(st.booleans())
    if align and prefix <= 32 and _is_valid_addr(addr):
        sz = _block_size(prefix)
        masked = (_to_u32(addr) // sz) * sz
        addr_dict = _from_u32(masked)
    else:
        addr_dict = {"a": addr[0], "b": addr[1], "c": addr[2], "d": addr[3]}
    return {"addr": addr_dict, "prefix": prefix}


@st.composite
def _ipv4_cidr_json(draw: st.DrawFn) -> str:
    payload = {
        "primary": draw(_cidr_block()),
        "other": draw(_cidr_block()),
        "probeIp": {
            "a": draw(_OCTET_STRAT),
            "b": draw(_OCTET_STRAT),
            "c": draw(_OCTET_STRAT),
            "d": draw(_OCTET_STRAT),
        },
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _ipv4_cidr_json()
