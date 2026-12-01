from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.json_pointer import (SPEC_SLUG, evaluate_wire, _format_pointer)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    json.dumps(
        {
            "nodes": [
                {
                    "kind": "obj",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "",
                    "arrElems": [],
                    "objEntries": [
                        {"key": "a/b", "nodeIdx": 1},
                        {"key": "m~n", "nodeIdx": 2},
                    ],
                },
                {
                    "kind": "arr",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "",
                    "arrElems": [3],
                    "objEntries": [],
                },
                {
                    "kind": "str",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "tilde",
                    "arrElems": [],
                    "objEntries": [],
                },
                {
                    "kind": "uint",
                    "boolVal": False,
                    "uintVal": 42,
                    "strVal": "",
                    "arrElems": [],
                    "objEntries": [],
                },
            ],
            "rootIdx": 0,
            "pointer": "/a~1b/0",
            "rawTokens": ["a/b", "m~n", "~1"],
        },
        separators=(",", ":"),
    ),
    json.dumps(
        {
            "nodes": [
                {
                    "kind": "obj",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "",
                    "arrElems": [],
                    "objEntries": [
                        {"key": "~1", "nodeIdx": 1},
                        {"key": "", "nodeIdx": 2},
                    ],
                },
                {
                    "kind": "bool",
                    "boolVal": True,
                    "uintVal": 0,
                    "strVal": "",
                    "arrElems": [],
                    "objEntries": [],
                },
                {
                    "kind": "str",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "empty",
                    "arrElems": [],
                    "objEntries": [],
                },
            ],
            "rootIdx": 0,
            "pointer": "/~01",
            "rawTokens": [""],
        },
        separators=(",", ":"),
    ),
    json.dumps(
        {
            "nodes": [
                {
                    "kind": "arr",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "",
                    "arrElems": [1],
                    "objEntries": [],
                },
                {
                    "kind": "str",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "item",
                    "arrElems": [],
                    "objEntries": [],
                },
            ],
            "rootIdx": 0,
            "pointer": "/01",
            "rawTokens": [],
        },
        separators=(",", ":"),
    ),
    json.dumps(
        {
            "nodes": [
                {
                    "kind": "arr",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "",
                    "arrElems": [1],
                    "objEntries": [],
                },
                {
                    "kind": "str",
                    "boolVal": False,
                    "uintVal": 0,
                    "strVal": "item",
                    "arrElems": [],
                    "objEntries": [],
                },
            ],
            "rootIdx": 0,
            "pointer": "/bad~2",
            "rawTokens": ["x"],
        },
        separators=(",", ":"),
    ),
    json.dumps(
        {
            "nodes": [
                {
                    "kind": "uint",
                    "boolVal": False,
                    "uintVal": MAX_SAFE_INT,
                    "strVal": "",
                    "arrElems": [],
                    "objEntries": [],
                }
            ],
            "rootIdx": 0,
            "pointer": "",
            "rawTokens": ["/", "~", "~01"],
        },
        separators=(",", ":"),
    ),
]

INVALID_INPUTS: list[str] = [
    '{"nodes":[],"rootIdx":0,"pointer":"","rawTokens":[],"extra":1}',
    '{"nodes":[],"rootIdx":9007199254740992,"pointer":"","rawTokens":[]}',
    '{"nodes":[],"rootIdx":-1,"pointer":"","rawTokens":[]}',
    '{"nodes":[],"rootIdx":1.5,"pointer":"","rawTokens":[]}',
    '{"nodes":[],"rootIdx":1e1,"pointer":"","rawTokens":[]}',
    '{"nodes":[],"rootIdx":-0,"pointer":"","rawTokens":[]}',
]

_TOKEN_STRAT = st.one_of(
    st.sampled_from(["", "0", "1", "01", "-", "a/b", "m~n", "~1", "~01", "99999999999999999999"]),
    st.text(alphabet=st.characters(min_codepoint=32, max_codepoint=126), min_size=0, max_size=8),
)

_SAFE_UINT_STRAT = st.one_of(
    st.sampled_from([0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT]),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_payload_strategy(draw: st.DrawFn) -> str:
    node_count = draw(st.integers(min_value=1, max_value=6))
    idx_strat = st.integers(min_value=0, max_value=node_count)
    nodes = draw(
        st.lists(
            st.fixed_dictionaries(
                {
                    "kind": st.sampled_from(["null", "bool", "uint", "str", "arr", "obj"]),
                    "boolVal": st.booleans(),
                    "uintVal": _SAFE_UINT_STRAT,
                    "strVal": _TOKEN_STRAT,
                    "arrElems": st.lists(idx_strat, min_size=0, max_size=4),
                    "objEntries": st.lists(
                        st.fixed_dictionaries({"key": _TOKEN_STRAT, "nodeIdx": idx_strat}),
                        min_size=0,
                        max_size=4,
                    ),
                }
            ),
            min_size=node_count,
            max_size=node_count,
        )
    )
    pointer = draw(
        st.one_of(
            st.sampled_from(["", "invalid", "/bad~2", "/bad~"]),
            st.lists(_TOKEN_STRAT, min_size=0, max_size=4).map(_format_pointer),
        )
    )
    raw_tokens = draw(st.lists(_TOKEN_STRAT, min_size=0, max_size=4))
    root_idx = draw(idx_strat)
    return json.dumps(
        {
            "nodes": nodes,
            "rootIdx": root_idx,
            "pointer": pointer,
            "rawTokens": raw_tokens,
        },
        separators=(",", ":"),
    )


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_payload_strategy()
