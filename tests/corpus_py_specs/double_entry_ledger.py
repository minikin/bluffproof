from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.wire import MAX_SAFE_INT
from bluffproof_specs.specs.double_entry_ledger import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"initialBalances":[100,40,10],"transfers":[{"fromIdx":0,"toIdx":1,"amount":35},{"fromIdx":1,"toIdx":1,"amount":5},{"fromIdx":2,"toIdx":0,"amount":11},{"fromIdx":0,"toIdx":3,"amount":5},{"fromIdx":1,"toIdx":2,"amount":25}]}',
    '{"initialBalances":[20,9007199254740985],"transfers":[{"fromIdx":0,"toIdx":1,"amount":0},{"fromIdx":0,"toIdx":1,"amount":10},{"fromIdx":0,"toIdx":1,"amount":6}]}',
    '{"initialBalances":[],"transfers":[{"fromIdx":0,"toIdx":1,"amount":5}]}',
    '{"initialBalances":[0,50,9007199254740991],"transfers":[]}',
]

INVALID_INPUTS: list[str] = [
    '{"initialBalances":[10],"transfers":[],"extra":1}',
    '{"initialBalances":[9007199254740992],"transfers":[]}',
    '{"initialBalances":[10,20],"transfers":[{"fromIdx":0,"toIdx":1,"amount":-1}]}',
    '{"initialBalances":[1.5],"transfers":[]}',
    '{"initialBalances":[10,20],"transfers":[{"fromIdx":1e1,"toIdx":1,"amount":5}]}',
    '{"initialBalances":[10,20],"transfers":[{"fromIdx":-0,"toIdx":1,"amount":5}]}',
]

_SAFE_UINTS = st.one_of(
    st.sampled_from((0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT)),
    st.integers(min_value=0, max_value=200),
    st.integers(min_value=0, max_value=MAX_SAFE_INT),
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    initial_balances = draw(st.lists(_SAFE_UINTS, min_size=0, max_size=6))
    n = len(initial_balances)
    idx_strat = (
        st.one_of(st.integers(min_value=0, max_value=n - 1), st.integers(min_value=n, max_value=n + 2))
        if n > 0
        else st.integers(min_value=0, max_value=2)
    )
    tx_count = draw(st.integers(min_value=0, max_value=16))
    transfers = [
        {
            "fromIdx": draw(idx_strat),
            "toIdx": draw(idx_strat),
            "amount": draw(_SAFE_UINTS),
        }
        for _ in range(tx_count)
    ]
    return json.dumps(
        {"initialBalances": initial_balances, "transfers": transfers},
        separators=(",", ":"),
    )


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
