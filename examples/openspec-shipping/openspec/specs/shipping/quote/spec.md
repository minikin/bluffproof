# Shipping quote

## Purpose

Quote one shipping price for a parcel from its weight and destination, so that a customer sees the full price before they pay.

`@enum(zone: domestic, international)`

## Requirements

### Requirement: Parcels over 30 kg are refused

The system SHALL refuse a parcel that weighs more than 30000 grams, and SHALL quote 0 cents for it.

#### Scenario: Heaviest accepted parcel

- **GIVEN** weightGrams is 30000 and zone is domestic
- **WHEN** a quote is requested
- **THEN** accepted is true
- **AND** cents is 3400

#### Scenario: One gram too heavy

- **GIVEN** weightGrams is 30001 and zone is domestic
- **WHEN** a quote is requested
- **THEN** accepted is false
- **AND** cents is 0

### Requirement: Each started kilogram costs the zone rate

The system SHALL charge an accepted parcel a base price of 400 cents plus a rate for each started kilogram: 100 cents for a domestic parcel and 250 cents for an international one.

#### Scenario: Domestic parcel of one gram over a kilogram

- **WHEN** a quote is requested for this parcel

  | field       | value    |
  | ----------- | -------- |
  | weightGrams | 1001     |
  | zone        | domestic |

- **THEN** accepted is true
- **AND** cents is 600

#### Scenario: International parcel of exactly one kilogram

- **GIVEN** weightGrams is 1000 and zone is international
- **WHEN** a quote is requested
- **THEN** the quote is returned

  ```json
  { "accepted": true, "cents": 650 }
  ```

### Requirement: A heavier parcel never costs less

The system SHALL NOT quote a lower price for the heavier of two accepted parcels in the same zone.

#### Scenario: Same price within a kilogram

- **GIVEN** weightGrams is 1 and zone is domestic
- **WHEN** a quote is requested
- **THEN** accepted is true
- **AND** cents is 500
