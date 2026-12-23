`@slug(01-order)` `@enum(tier: basic, silver, gold)` `@enum(outcome: accepted, refused, review)` `@int(delta)` `@optional(coupon)`
# Feature: Order

## Rule: An order within the limit is accepted

### Scenario: Within the limit

- Given an order
  ```json
  {"amount": 10, "limit": 100, "tier": "basic", "vip": false, "coupon": null, "delta": -1, "items": [{"price": 5, "quantity": 2}]}
  ```
- When the order is checked
- Then outcome is accepted and total is 10 and flagged is false

## Rule: A larger order is not accepted

### Scenario: Above the limit

- Given an order
  ```json
  {"amount": 101, "limit": 100, "tier": "gold", "vip": false, "coupon": 3, "delta": 2, "items": []}
  ```
- When the order is checked
- Then outcome is refused and total is 0 and flagged is true
