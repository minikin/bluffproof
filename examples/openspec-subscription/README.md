# Subscription life cycle, in Python

The [OpenSpec capability](openspec/specs/billing/subscription/spec.md) `billing/subscription` decides on which days a customer can use a paid subscription. The answer depends on what happened before, so the spec has the line `` `@stateful` `` in its Purpose, and each scenario is a sequence of commands. If your project already uses OpenSpec, you keep the spec where it is and list the capability in [`.bluffproof.toml`](.bluffproof.toml).

## The rules

1. A trial gives access for its number of days. *Trial of 14 days: access on day 13, none on day 14. The first day is day 0.*
2. A successful payment activates the subscription, unless it is cancelled. An active subscription gives access on every day.
3. A failed payment starts the grace period of an active subscription. *Grace period of 7 days, failure on day 40: access on day 47, none on day 48.*
4. Only an active subscription can start a grace period. A failed retry does not make it longer, and a failed first payment does not make the trial longer.
5. Cancellation is final. No later payment gives access again.
6. An access check changes nothing.

The commands are `paymentSucceeded`, `paymentFailed`, `cancel` and `checkAccess`. The caller passes the day in, so the code does not read a clock.

| File | What it holds |
|---|---|
| [spec.md](openspec/specs/billing/subscription/spec.md) | The requirements and their scenarios |
| [subscription.py](src/subscription.py) | The production code |
| [BillingSubscription.lean](formal/Specs/BillingSubscription.lean) | The Lean model, with one theorem for each requirement |
| [test_billing_subscription_oracle.py](tests/test_billing_subscription_oracle.py) | The adapter that calls the production code, and the generated test |

Lean proves each rule for the model, in every state that commands can lead to. Rule 5, for example, covers any sequence of commands after the cancellation. The test then runs the same sequences on the Python class and on the model, and compares every step. This finds differences. It does not prove the Python code correct.

## Run it

From this directory, with Python 3.9 or later, Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```

`npx @fission-ai/openspec@2.4.2 validate --all --strict` checks the spec's format.

## Break it

Payment providers try a failed payment again after some days. An easy mistake is to start the grace period again at each failed retry, so that a customer who never pays keeps access. In `payment_failed` in `src/subscription.py`, change

```python
        if self.status != "active":
```

to

```python
        if self.status not in ("active", "pastDue"):
```

and run `bluffproof verify --require-suites` again. It fails, and the report has the shortest sequence that it found:

```text
Counterexample (Python suite), 4 commands
  Setup: {"graceDays":0,"trialDays":0}
  1. paymentSucceeded          state status: "active"
  2. paymentFailed {"day":0}   state status: "pastDue"
  3. paymentFailed {"day":1}   state status: "pastDue"
  4. checkAccess {"day":1}     expected {"allowed":false}   actual {"allowed":true}
```

With no grace days and a failure on day 0, access must stop on day 1. The retry on day 1 moved the end of the grace period, so the code still gives access. `expected` is the model, `actual` is the code.

Undo the change afterwards. `verify` also saved the sequence in `specs/corpus/`, to try it first in every later run. In your own project, commit that file. Here, you can delete it.

[Test a sequence of commands](../../docs/guides/stateful.md) and [OpenSpec projects](../../docs/guides/openspec.md) explain each step.
