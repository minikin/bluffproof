## MODIFIED Requirements

### Requirement: Heavy orders cost more

The system SHALL price orders.

#### Scenario: Heavy

- **GIVEN** weightGrams is 5000
- **WHEN** a quote is requested
- **THEN** cents is 2600

