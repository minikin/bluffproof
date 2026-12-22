# shipping Specification

## Purpose

Price orders by weight, `free` or not, so that customers see one total up front.

`@enum(zone: domestic, international)`

## Requirements

### Requirement: Zones

The system SHALL price orders.

#### Scenario: Home

- **GIVEN** zone is domestic
- **WHEN** a quote is requested
- **THEN** cents is 900

#### Scenario: Abroad

- **GIVEN** zone is international
- **WHEN** a quote is requested
- **THEN** cents is 2400
