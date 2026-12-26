# Order refunds: check a change before it is archived

An online shop keeps its refund policy in [OpenSpec](https://github.com/Fission-AI/OpenSpec). This example verifies the policy together with a proposed change to it, while the change is still open.

## The policy

The [main spec](openspec/specs/orders/refunds/spec.md) says how much of the price a customer gets back for one item. Amounts are whole cents, and the day of delivery is day 0.

| Returned | Refund |
| --- | --- |
| Up to and including day 30 | The full amount |
| Day 31 to day 60 | 50 percent, rounded down to a whole cent |
| Day 61 or later | Nothing |
| Final sale, on any day | Nothing |

A refund is never above the amount paid.

The open change [`refund-damaged-items`](openspec/changes/refund-damaged-items/proposal.md) adds the return reason `damaged`. A damaged item is refunded in full up to and including day 60, also when it was final sale. Its [delta spec](openspec/changes/refund-damaged-items/specs/orders/refunds/spec.md) adds one requirement and modifies two: the final-sale rule and the half refund now make an exception for damage.

## Run it

You need Bluffproof, the pinned Lean toolchain and Node.js 22.18 or later. There are no npm packages to install. From this directory, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```

`npx @fission-ai/openspec@2.4.2 validate --all --strict` checks the format of the spec and the change.

## How the change is checked

[`.bluffproof.toml`](.bluffproof.toml) lists the capability and the change:

```toml
[openspec]
capabilities = ["orders/refunds"]
changes = ["refund-damaged-items"]
```

Bluffproof applies the delta to the main spec in memory. So everything below follows the policy as it will be after the change:

- The [Lean model](formal/Specs/OrdersRefunds.lean) is a small second implementation of the policy. Each of the six requirements has a theorem, which Lean proves for every input. Each scenario is a checked example.
- The [production function](src/refund.ts) is what the shop would run.
- The [parity test](tests/orders_refunds.oracle.test.ts) compares the two on thousands of inputs, with the days around each limit among them. This is strong evidence, not a proof that the TypeScript code is correct.

The proofs also show when a new rule contradicts an old one. Suppose the change had added the rule for damaged items and left the final-sale rule as "whatever the reason for the return". Take the assumption `undamaged` out of the theorem for rule 1, put `sorry` in place of its proof, and run `bluffproof prove --spec OrdersRefunds`:

```text
  FALSE      rule_1_final_sale_items_are_not_refunded (line 91)
    Input:  {"daysSinceDelivery":0,"finalSale":true,"paidCents":1,"reason":"damaged"}
    Model:  {"refundCents":1}
    Rule:   (evaluate input).refundCents = 0
            left side: 1, right side: 0
```

A damaged final-sale item cannot get a full refund and nothing at the same time. That is why the delta modifies the final-sale rule too.

## After approval

1. Run `openspec archive refund-damaged-items`. It writes the delta into the main spec and moves the change to `openspec/changes/archive/`.
2. Remove the `changes` line from `.bluffproof.toml`. Until you do, `compile` prints a reminder.
3. Run the two Bluffproof commands again.

The model, the proofs, the test and the code stay as they are, because they already follow the new policy.

## Break it

In `src/refund.ts`, change `reason === 'damaged'` to `reason === 'damaged' && finalSale`. The full refund for damage now covers final-sale items only. All eight scenarios still pass, because the one that refunds a damaged item is about a final-sale item. `bluffproof verify --require-suites` exits with 13 and prints this, shortened:

```text
bluffproof verify FAILED: 1/1 specs, 6 theorems, 8 examples (leanprover/lean4:v4.36.0)
Failed stage: Oracle Parity
  Proofs: passed | Corpus: passed | Parity: failed
  OpenSpec: 1 of 1 capabilities in this run; changes applied: refund-damaged-items
  [FAIL] TypeScript (249ms): node --test tests/orders_refunds.oracle.test.ts

Counterexample (TypeScript suite)
  Input: {"daysSinceDelivery":31,"finalSale":false,"paidCents":1,"reason":"damaged"}
  Expected: {"refundCents":1}
  Actual: {"refundCents":0}
```

`Expected` is the answer of the model, and `Actual` is the answer of the code: a damaged item on day 31 gets half of 1 cent, rounded down. Undo the change, and the command passes again.

The failed run also saves the input to `specs/corpus/orders-refunds.jsonl`. In your own project, commit that file, because every later run compares it first. Here, delete it.
