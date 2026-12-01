from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.json_merge_patch import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    json.dumps(
        {
            "target": [
                {"key": "b", "kind": "str", "uintVal": 0, "strVal": "old", "boolVal": False},
                {"key": "a", "kind": "uint", "uintVal": 1, "strVal": "", "boolVal": False},
            ],
            "patch": [
                {"key": "b", "op": "setStr", "uintVal": 0, "strVal": "new", "boolVal": False},
                {"key": "a", "op": "deleteNull", "uintVal": 0, "strVal": "", "boolVal": False},
                {"key": "c", "op": "setBool", "uintVal": 0, "strVal": "", "boolVal": True},
            ],
        },
        separators=(",", ":"),
    ),
    json.dumps(
        {
            "target": [
                {"key": "z", "kind": "uint", "uintVal": 7, "strVal": "noise", "boolVal": True},
                {"key": "z", "kind": "uint", "uintVal": 9, "strVal": "", "boolVal": False},
            ],
            "patch": [
                {"key": "missing", "op": "deleteNull", "uintVal": 0, "strVal": "", "boolVal": False},
                {
                    "key": "a",
                    "op": "setUint",
                    "uintVal": MAX_SAFE_INT,
                    "strVal": "",
                    "boolVal": False,
                },
                {"key": "a", "op": "deleteNull", "uintVal": 0, "strVal": "", "boolVal": False},
            ],
        },
        separators=(",", ":"),
    ),
    '{"target":[],"patch":[]}',
    json.dumps(
        {
            "target": [{"key": "k", "kind": "bool", "uintVal": 0, "strVal": "", "boolVal": False}],
            "patch": [
                {"key": "k", "op": "setBool", "uintVal": 0, "strVal": "", "boolVal": True},
                {"key": "k", "op": "setUint", "uintVal": 42, "strVal": "", "boolVal": False},
                {"key": "k", "op": "deleteNull", "uintVal": 0, "strVal": "", "boolVal": False},
            ],
        },
        separators=(",", ":"),
    ),
]

INVALID_INPUTS: list[str] = [
    '{"target":[],"patch":[],"extra":1}',
    '{"target":[{"key":"k","kind":"uint","uintVal":9007199254740992,"strVal":"","boolVal":false}],"patch":[]}',
    '{"target":[{"key":"k","kind":"uint","uintVal":-1,"strVal":"","boolVal":false}],"patch":[]}',
    '{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":1.5,"strVal":"","boolVal":false}]}',
    '{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":1e1,"strVal":"","boolVal":false}]}',
    '{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":-0,"strVal":"","boolVal":false}]}',
]

_KEY_STRAT = st.one_of(
    st.sampled_from(["", "a", "b", "c", "k", "m", "x", "z", "alpha", "zeta"]),
    st.text(alphabet=st.characters(min_codepoint=32, max_codepoint=126), min_size=0, max_size=6),
)

_SAFE_UINT_STRAT = st.one_of(
    st.sampled_from([0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT]),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


def input_json_strategy() -> st.SearchStrategy[str]:
    target_entry = st.fixed_dictionaries(
        {
            "key": _KEY_STRAT,
            "kind": st.sampled_from(["uint", "str", "bool"]),
            "uintVal": _SAFE_UINT_STRAT,
            "strVal": _KEY_STRAT,
            "boolVal": st.booleans(),
        }
    )
    patch_entry = st.fixed_dictionaries(
        {
            "key": _KEY_STRAT,
            "op": st.sampled_from(["setUint", "setStr", "setBool", "deleteNull"]),
            "uintVal": _SAFE_UINT_STRAT,
            "strVal": _KEY_STRAT,
            "boolVal": st.booleans(),
        }
    )
    return st.fixed_dictionaries(
        {
            "target": st.lists(target_entry, min_size=0, max_size=6),
            "patch": st.lists(patch_entry, min_size=0, max_size=8),
        }
    ).map(lambda payload: json.dumps(payload, separators=(",", ":")))
