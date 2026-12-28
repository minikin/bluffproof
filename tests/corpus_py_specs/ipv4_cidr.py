from __future__ import annotations

import json

from bluffproof_specs.specs.ipv4_cidr import (
    SPEC_SLUG,
    _block_size,
    _from_u32,
    _is_valid_addr,
    _to_u32,
    evaluate_wire,
)
from hypothesis import strategies as st

__all__ = [
    "BOUNDARY_INPUTS",
    "INVALID_INPUTS",
    "SPEC_SLUG",
    "evaluate_wire",
    "input_json_strategy",
]

BOUNDARY_INPUTS: list[str] = [
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":42}}',
    '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":20,"c":30,"d":40},"prefix":32},"probeIp":{"a":255,"b":255,"c":255,"d":255}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":5},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":33},"probeIp":{"a":192,"b":168,"c":1,"d":5}}',
    '{"primary":{"addr":{"a":172,"b":16,"c":0,"d":0},"prefix":16},"other":{"addr":{"a":172,"b":17,"c":0,"d":0},"prefix":16},"probeIp":{"a":172,"b":16,"c":255,"d":255}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":1,"d":0}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":1,"d":255}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":2,"d":0}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":0,"d":255}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":127},"prefix":32},"other":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":127}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":127},"prefix":32},"probeIp":{"a":192,"b":168,"c":1,"d":128}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":127}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":128}}',
    '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":256,"b":0,"c":0,"d":0}}',
    '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":256,"c":0,"d":0}}',
    '{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":256,"d":0}}',
    '{"primary":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":256}}',
    '{"primary":{"addr":{"a":257,"b":0,"c":0,"d":0},"prefix":8},"other":{"addr":{"a":10,"b":257,"c":0,"d":0},"prefix":16},"probeIp":{"a":10,"b":0,"c":257,"d":0}}',
    '{"primary":{"addr":{"a":10,"b":256,"c":0,"d":0},"prefix":16},"other":{"addr":{"a":10,"b":0,"c":256,"d":0},"prefix":24},"probeIp":{"a":10,"b":0,"c":0,"d":260}}',
    '{"primary":{"addr":{"a":10,"b":0,"c":0,"d":257},"prefix":24},"other":{"addr":{"a":256,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
]

INVALID_INPUTS: list[str] = [
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24,"extra":1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":9007199254740992},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":-1,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24.5},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":1e1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
    '{"primary":{"addr":{"a":192,"b":168,"c":1,"d":-0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}',
]


@st.composite
def _octet_strat(draw: st.DrawFn) -> int:
    bucket = draw(st.integers(min_value=0, max_value=19))
    if bucket == 18:
        return 256
    if bucket == 19:
        return draw(st.integers(min_value=257, max_value=300))
    return draw(st.integers(min_value=0, max_value=255))


@st.composite
def _cidr_block(draw: st.DrawFn) -> dict[str, object]:
    addr = (
        draw(_octet_strat()),
        draw(_octet_strat()),
        draw(_octet_strat()),
        draw(_octet_strat()),
    )
    prefix_bucket = draw(st.integers(min_value=0, max_value=9))
    if prefix_bucket < 2:
        prefix = draw(st.sampled_from((0, 8, 16, 24, 31, 32)))
    elif prefix_bucket < 9:
        prefix = draw(st.integers(min_value=0, max_value=32))
    else:
        prefix = draw(st.integers(min_value=33, max_value=40))
    align = draw(st.integers(min_value=0, max_value=5)) != 0
    if align and prefix <= 32 and _is_valid_addr(addr):
        sz = _block_size(prefix)
        masked = (_to_u32(addr) // sz) * sz
        addr_dict = _from_u32(masked)
    else:
        addr_dict = {"a": addr[0], "b": addr[1], "c": addr[2], "d": addr[3]}
    return {"addr": addr_dict, "prefix": prefix}


@st.composite
def _ipv4_cidr_json(draw: st.DrawFn) -> str:
    primary = draw(_cidr_block())
    other = draw(_cidr_block())
    probe: dict[str, int] = {
        "a": draw(_octet_strat()),
        "b": draw(_octet_strat()),
        "c": draw(_octet_strat()),
        "d": draw(_octet_strat()),
    }

    prim_addr_dict = primary["addr"]
    assert isinstance(prim_addr_dict, dict)
    prim_addr = (
        int(prim_addr_dict["a"]),
        int(prim_addr_dict["b"]),
        int(prim_addr_dict["c"]),
        int(prim_addr_dict["d"]),
    )
    prim_prefix = int(primary["prefix"])  # type: ignore[arg-type]

    if (
        _is_valid_addr(prim_addr)
        and prim_prefix <= 32
        and _to_u32(prim_addr) % _block_size(prim_prefix) == 0
    ):
        net = _to_u32(prim_addr)
        sz = _block_size(prim_prefix)
        bcast = net + sz - 1

        other_mode = draw(st.integers(min_value=0, max_value=9))
        if other_mode == 0:
            other = {"addr": _from_u32(net), "prefix": 32}
        elif other_mode == 1:
            other = {"addr": _from_u32(bcast), "prefix": 32}
        elif other_mode == 2 and bcast < 4_294_967_295:
            other = {"addr": _from_u32(bcast + 1), "prefix": 32}
        elif other_mode == 3 and net > 0:
            other = {"addr": _from_u32(net - 1), "prefix": 32}

        probe_mode = draw(st.integers(min_value=0, max_value=7))
        if probe_mode == 0:
            probe = dict(prim_addr_dict)
        elif probe_mode == 1:
            probe = _from_u32(bcast)
        elif probe_mode == 2 and bcast < 4_294_967_295:
            probe = _from_u32(bcast + 1)
        elif probe_mode == 3 and net > 0:
            probe = _from_u32(net - 1)
        elif probe_mode == 4 and sz >= 257:
            probe = {
                "a": prim_addr[0],
                "b": prim_addr[1],
                "c": prim_addr[2],
                "d": 256,
            }

    payload = {
        "primary": primary,
        "other": other,
        "probeIp": probe,
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _ipv4_cidr_json()
