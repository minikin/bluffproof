# Order refunds

## MODIFIED Requirements

### Requirement: Final-sale items are not refunded

The system SHALL refund 0 cents for a final-sale item, unless the reason for the return is that it arrived damaged.

`@enum(reason: changedMind, wrongSize, damaged)`

#### Scenario: Final-sale item returned the next day

- **GIVEN** paidCents is 4999, daysSinceDelivery is 1, finalSale is true and reason is wrongSize
- **WHEN** a refund is requested
- **THEN** refundCents is 0

### Requirement: Half refund from day 31 to day 60

The system SHALL refund 50 percent of the amount paid, rounded down to a whole cent, for an item that is not final sale, did not arrive damaged, and is returned from day 31 up to and including day 60.

#### Scenario: First day of the half refund

- **GIVEN** paidCents is 4999, daysSinceDelivery is 31, finalSale is false and reason is changedMind
- **WHEN** a refund is requested
- **THEN** refundCents is 2499

#### Scenario: Last day of the half refund

- **GIVEN** paidCents is 5000, daysSinceDelivery is 60, finalSale is false and reason is wrongSize
- **WHEN** a refund is requested
- **THEN** refundCents is 2500

## ADDED Requirements

### Requirement: Damaged items are refunded in full up to day 60

The system SHALL refund the full amount paid for an item that arrived damaged and is returned on day 60 or earlier, also when it is final sale.

#### Scenario: Damaged final-sale item on the last day

- **GIVEN** paidCents is 4999, daysSinceDelivery is 60, finalSale is true and reason is damaged
- **WHEN** a refund is requested
- **THEN** refundCents is 4999

#### Scenario: Damaged item returned too late

- **GIVEN** paidCents is 4999, daysSinceDelivery is 61, finalSale is false and reason is damaged
- **WHEN** a refund is requested
- **THEN** refundCents is 0
