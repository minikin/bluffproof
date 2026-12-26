# Refund damaged items in full

## Why

A customer whose item arrives damaged gets nothing back if it was final sale, and only half after day 30. The damage is not the customer's fault, and support staff now correct these cases by hand.

## What Changes

- Add the return reason `damaged`.
- Refund a damaged item in full up to and including day 60, also when it was final sale.
- Keep the final-sale rule and the half refund for every other reason.
- Keep day 60 as the last day for any refund, damaged items included.

## Impact

- Affected specs: `orders/refunds`
- Affected code: `src/refund.ts`
