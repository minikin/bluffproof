from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.or_set import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initial":{"live":[],"tombstones":[]},"operations":[]}',
    '{"initial":{"live":[{"elem":10,"tag":1}],"tombstones":[]},"operations":[{"kind":"add","elem":20,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":10,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":99,"peerLive":[],"peerTombstones":[]},{"kind":"merge","elem":0,"peerLive":[{"elem":10,"tag":3},{"elem":30,"tag":4}],"peerTombstones":[{"elem":20,"tag":2}]}]}',
    '{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"add","elem":5,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":5,"peerLive":[],"peerTombstones":[]},{"kind":"add","elem":5,"peerLive":[],"peerTombstones":[]}]}',
    '{"initial":{"live":[{"elem":7,"tag":9007199254740991},{"elem":7,"tag":9007199254740991}],"tombstones":[{"elem":8,"tag":4}]},"operations":[{"kind":"add","elem":9,"peerLive":[],"peerTombstones":[]},{"kind":"merge","elem":0,"peerLive":[{"elem":8,"tag":4}],"peerTombstones":[]}]}',
]

INVALID_INPUTS: list[str] = [
    '{"initial":{"live":[],"tombstones":[]},"operations":[],"extra":1}',
    '{"initial":{"live":[{"elem":1,"tag":9007199254740992}],"tombstones":[]},"operations":[]}',
    '{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"add","elem":-1,"peerLive":[],"peerTombstones":[]}]}',
    '{"initial":{"live":[{"elem":1.5,"tag":0}],"tombstones":[]},"operations":[]}',
    '{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"remove","elem":1e1,"peerLive":[],"peerTombstones":[]}]}',
]

_ELEMS = st.one_of(
    st.sampled_from((0, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=7),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_TAGS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=1, max_value=30),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)
_PAIRS = st.fixed_dictionaries({"elem": _ELEMS, "tag": _TAGS})


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    initial = {
        "live": draw(st.lists(_PAIRS, min_size=0, max_size=5)),
        "tombstones": draw(st.lists(_PAIRS, min_size=0, max_size=4)),
    }
    n_ops = draw(st.integers(min_value=0, max_value=14))
    operations: list[dict[str, object]] = []
    for _ in range(n_ops):
        operations.append(
            {
                "kind": draw(st.sampled_from(("add", "remove", "merge"))),
                "elem": draw(_ELEMS),
                "peerLive": draw(st.lists(_PAIRS, min_size=0, max_size=4)),
                "peerTombstones": draw(st.lists(_PAIRS, min_size=0, max_size=4)),
            }
        )
    return json.dumps({"initial": initial, "operations": operations}, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
