## ADDED Requirements

### Requirement: Free orders

The system SHALL price orders.

#### Scenario: Empty

- **GIVEN** weightGrams is 0
- **WHEN** a quote is requested
- **THEN** cents is 0

