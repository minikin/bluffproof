# Order refunds

## Purpose

Decide how much of the price a customer gets back for one returned item, so that support staff and the online shop give the same answer. Amounts are whole cents. Days are whole days since delivery, and the day of delivery is day 0.

## Requirements

### Requirement: Final-sale items are not refunded

The system SHALL refund 0 cents for a final-sale item, whatever the reason for the return.

`@enum(reason: changedMind, wrongSize)`

#### Scenario: Final-sale item returned the next day

- **GIVEN** paidCents is 4999, daysSinceDelivery is 1, finalSale is true and reason is wrongSize
- **WHEN** a refund is requested
- **THEN** refundCents is 0

### Requirement: Full refund up to day 30

The system SHALL refund the full amount paid for an item that is not final sale and is returned on day 30 or earlier.

#### Scenario: Last day of the full refund

- **GIVEN** paidCents is 4999, daysSinceDelivery is 30, finalSale is false and reason is changedMind
- **WHEN** a refund is requested
- **THEN** refundCents is 4999

### Requirement: Half refund from day 31 to day 60

The system SHALL refund 50 percent of the amount paid, rounded down to a whole cent, for an item that is not final sale and is returned from day 31 up to and including day 60.

#### Scenario: First day of the half refund

- **GIVEN** paidCents is 4999, daysSinceDelivery is 31, finalSale is false and reason is changedMind
- **WHEN** a refund is requested
- **THEN** refundCents is 2499

#### Scenario: Last day of the half refund

- **GIVEN** paidCents is 5000, daysSinceDelivery is 60, finalSale is false and reason is wrongSize
- **WHEN** a refund is requested
- **THEN** refundCents is 2500

### Requirement: No refund after day 60

The system SHALL refund 0 cents for any item returned on day 61 or later.

#### Scenario: One day too late

- **GIVEN** paidCents is 4999, daysSinceDelivery is 61, finalSale is false and reason is wrongSize
- **WHEN** a refund is requested
- **THEN** refundCents is 0

### Requirement: A refund is never above the amount paid

The system SHALL NOT refund more than the amount paid for the item.

#### Scenario: Free gift

- **GIVEN** paidCents is 0, daysSinceDelivery is 0, finalSale is false and reason is changedMind
- **WHEN** a refund is requested
- **THEN** refundCents is 0
