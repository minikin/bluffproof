from __future__ import annotations

import os
from pathlib import Path
from typing import Any


def resolve_oracle_bin() -> Path:
    """Resolve the compiled Lean oracle binary, preferring Bluffproof names with legacy fallbacks."""
    env_bin = (
        os.environ.get("BLUFFPROOF_ORACLE_BIN", "").strip()
        or os.environ.get("LEAN_ORACLE_BIN", "").strip()
    )
    if env_bin:
        return Path(env_bin)

    bin_dir = Path(__file__).resolve().parent.parent / "formal/.lake/build/bin"
    primary = bin_dir / "bluffproof-oracle"
    if primary.is_file():
        return primary

    legacy = bin_dir / "spec-oracle"
    if legacy.is_file():
        return legacy

    return primary


def assert_strict_json_equal(actual: Any, expected: Any, path: str = "$") -> None:
    """Assert structural JSON equality without Python bool/int conflation."""
    assert type(actual) is type(expected), (
        f"type mismatch at {path}: got {type(actual).__name__} ({actual!r}), "
        f"expected {type(expected).__name__} ({expected!r})"
    )
    if isinstance(actual, dict):
        actual_keys = set(actual.keys())
        expected_keys = set(expected.keys())
        assert actual_keys == expected_keys, (
            f"key mismatch at {path}: got {sorted(actual_keys)}, expected {sorted(expected_keys)}"
        )
        for key in expected_keys:
            assert_strict_json_equal(actual[key], expected[key], f"{path}.{key}")
    elif isinstance(actual, list):
        assert len(actual) == len(expected), (
            f"length mismatch at {path}: got {len(actual)}, expected {len(expected)}"
        )
        for idx, (a_item, e_item) in enumerate(zip(actual, expected)):
            assert_strict_json_equal(a_item, e_item, f"{path}[{idx}]")
    else:
        assert actual == expected, f"value mismatch at {path}: got {actual!r}, expected {expected!r}"
