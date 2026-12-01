from __future__ import annotations

import json

from hypothesis import strategies as st

from bluffproof_specs.specs.rbac_policy import (SPEC_SLUG, evaluate_wire)

__all__ = ["SPEC_SLUG", "evaluate_wire", "BOUNDARY_INPUTS", "INVALID_INPUTS", "input_json_strategy"]

BOUNDARY_INPUTS: list[str] = [
    '{"rules":[{"effect":"allow","action":"s3:*","resource":"arn:aws:s3:::bucket/*"},{"effect":"deny","action":"s3:DeleteObject","resource":"arn:aws:s3:::bucket/*"},{"effect":"allow","action":"*","resource":"*"}],"query":{"action":"s3:DeleteObject","resource":"arn:aws:s3:::bucket/secret.txt"}}',
    '{"rules":[{"effect":"deny","action":"s3:Put*","resource":"arn:aws:s3:::bucket/*"},{"effect":"allow","action":"s3:Get*","resource":"arn:aws:s3:::bucket/logs/*.json"}],"query":{"action":"s3:GetObject","resource":"arn:aws:s3:::bucket/logs/app.json"}}',
    '{"rules":[{"effect":"allow","action":"ec2:*","resource":"prod/*"},{"effect":"allow","action":"s3:GetObject","resource":"dev/*"}],"query":{"action":"ec2:StartInstances","resource":"staging/vm-1"}}',
    '{"rules":[],"query":{"action":"iam:ListUsers","resource":"*"}}',
]

INVALID_INPUTS: list[str] = [
    '{"rules":[],"query":{"action":"read","resource":"doc"},"extra":1}',
    '{"rules":[],"query":{"action":"read","resource":"doc"},"extra":9007199254740992}',
    '{"rules":[],"query":{"action":-1,"resource":"doc"}}',
    '{"rules":[],"query":{"action":1.5,"resource":"doc"}}',
    '{"rules":[],"query":{"action":1e1,"resource":"doc"}}',
    '{"rules":[],"query":{"action":-0,"resource":"doc"}}',
    '{"rules":[{"effect":"permit","action":"*","resource":"*"}],"query":{"action":"read","resource":"doc"}}',
]

_SMALL_STR = st.text(alphabet="ab*:/", min_size=0, max_size=8)

_ACTION = st.one_of(
    st.sampled_from(
        (
            "",
            "*",
            "s3:*",
            "s3:Get*",
            "s3:GetObject",
            "s3:PutObject",
            "s3:DeleteObject",
            "ec2:RunInstances",
            "iam:*",
        )
    ),
    _SMALL_STR,
)

_RESOURCE = st.one_of(
    st.sampled_from(
        (
            "",
            "*",
            "bucket/*",
            "bucket/logs/*",
            "bucket/logs/app.json",
            "bucket/secret.txt",
            "prod/*",
            "prod/db",
            "*.json",
        )
    ),
    _SMALL_STR,
)


@st.composite
def _input_json_composite(draw: st.DrawFn) -> str:
    rule_count = draw(st.integers(min_value=0, max_value=12))
    rules: list[dict[str, str]] = []
    for _ in range(rule_count):
        rules.append(
            {
                "effect": draw(st.sampled_from(("allow", "deny"))),
                "action": draw(_ACTION),
                "resource": draw(_RESOURCE),
            }
        )
    payload = {
        "rules": rules,
        "query": {
            "action": draw(_ACTION),
            "resource": draw(_RESOURCE),
        },
    }
    return json.dumps(payload, separators=(",", ":"))


def input_json_strategy() -> st.SearchStrategy[str]:
    return _input_json_composite()
