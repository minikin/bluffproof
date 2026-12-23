# Python: network access rules

This example decides whether a list of allow and deny rules for IPv4 networks lets an address through. It checks the Python code in `src/cidr_acl/__init__.py`, which uses the `netaddr` package, against a hand-written spec and its model in `formal/Specs/CidrAcl.lean`.

## Layout

| Path | Purpose |
|---|---|
| `specs/01-cidr-acl.md` | Specification of wire format, subnet arithmetic, precedence, and acceptance cases. |
| `formal/Specs/CidrAcl.lean` | Lean 4 model, `evalWireJson` validator, 3 `example` proofs, and 4 proved theorems. |
| `formal/Specs/CidrAclCheck.lean` | Axiom audit running `#print axioms` on all four theorems. |
| `formal/Specs/OracleWire.lean` | Shared JSON token and object-key validators. |
| `formal/Main.lean` | The oracle: reads JSON lines and routes `"cidr-acl"` to `Specs.CidrAcl.evalWireJson`. |
| `src/cidr_acl/__init__.py` | Python `evaluate` and `normalize_rule` implementation backed by `netaddr`. |
| `tests/test_cidr_acl_oracle.py` | Hypothesis tests that compare the code with one running oracle process. |
| `pyproject.toml` | Package metadata, `netaddr` runtime dependency, and `pytest` plus `hypothesis` dev dependencies. |

## Setup and verification

Create `.venv`, install the package and test dependencies, then verify, from this directory:

```bash
uv venv .venv
uv pip install --python .venv/bin/python -e ".[dev]"
bluffproof verify --require-suites
```

To run only the differential Python tests against the built oracle binary directly:

```bash
.venv/bin/pytest -v
```

## Coverage

- `formal/Specs/CidrAcl.lean` proves `empty_acl_denies`, `network_le_broadcast`, `prefix32_exact_match`, and `prefix0_matches_all` with zero `sorry` placeholders and compiles 3 `by decide` `example` checks covering first-match precedence, default deny on an empty list, and normalization of non-zero host bits.
- `tests/test_cidr_acl_oracle.py` runs `test_differential_acl_parity` for 1,000 Hypothesis examples (`max_examples=1000`), `test_boundary_cases`, and `test_wire_and_validation_rejections` (including `prefixLen` 33, out-of-range IPv4 integers, booleans, and invalid object shapes) over `stdin` and `stdout` against a single session-scoped `bluffproof-oracle` process.
