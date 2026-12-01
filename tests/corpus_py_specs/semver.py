from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.semver import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"left":{"major":1,"minor":2,"patch":3},"right":{"major":1,"minor":5,"patch":0},"caretBase":{"major":1,"minor":2,"patch":0},"bumpKind":"major"}',
    '{"left":{"major":0,"minor":2,"patch":5},"right":{"major":0,"minor":2,"patch":3},"caretBase":{"major":0,"minor":2,"patch":0},"bumpKind":"minor"}',
    '{"left":{"major":0,"minor":0,"patch":3},"right":{"major":0,"minor":0,"patch":3},"caretBase":{"major":0,"minor":0,"patch":3},"bumpKind":"patch"}',
    '{"left":{"major":9007199254740991,"minor":4,"patch":7},"right":{"major":9007199254740991,"minor":4,"patch":8},"caretBase":{"major":9007199254740991,"minor":0,"patch":0},"bumpKind":"major"}',
    '{"left":{"major":0,"minor":0,"patch":0},"right":{"major":0,"minor":1,"patch":0},"caretBase":{"major":0,"minor":0,"patch":0},"bumpKind":"patch"}',
]

INVALID_INPUTS: list[str] = [
    '{"left":{"major":1,"minor":2,"patch":3,"extra":1},"right":{"major":1,"minor":5,"patch":0},"caretBase":{"major":1,"minor":2,"patch":0},"bumpKind":"major"}',
    '{"left":{"major":9007199254740992,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"minor"}',
    '{"left":{"major":-1,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"patch"}',
    '{"left":{"major":1.5,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}',
    '{"left":{"major":1e1,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}',
    '{"left":{"major":-0,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}',
]


def input_json_strategy() -> st.SearchStrategy[str]:
    component_st = st.one_of(
        st.sampled_from((0, 1, 2, 10, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
        st.integers(min_value=0, max_value=1_000),
        st.integers(min_value=0, max_value=MAX_SAFE_INT),
    )
    version_st = st.fixed_dictionaries(
        {"major": component_st, "minor": component_st, "patch": component_st}
    )
    payload_st = st.fixed_dictionaries(
        {
            "left": version_st,
            "right": version_st,
            "caretBase": version_st,
            "bumpKind": st.sampled_from(("major", "minor", "patch")),
        }
    )
    return payload_st.map(lambda p: json.dumps(p, separators=(",", ":")))
