# A lock that expires, in Python

A [feature](specs/01-lease.feature) with `@stateful`: each scenario is a sequence of commands. One client acquires the lock, others wait until it is released or its time is over. The [Lean model](formal/Specs/Lease.lean) proves both rules for every state that commands can lead to, and [test_01_lease_oracle.py](tests/test_01_lease_oracle.py) connects [lease.py](src/lease.py).

From this directory, with Python 3.9 or later, Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```

To see it catch a mistake, delete `and not expired` in `lease.py` and run `verify` again. The report shows two commands: one client gets the lock, and another one does not get it after the time is over.

[Test a sequence of commands](../../docs/guides/stateful.md) explains each step.
