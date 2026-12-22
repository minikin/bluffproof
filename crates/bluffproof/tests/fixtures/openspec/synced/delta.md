## ADDED Requirements

### Requirement: Light orders cost less

The system SHALL price orders.

#### Scenario: Light

- **GIVEN** weightGrams is 500
- **WHEN** a quote is requested
- **THEN** cents is 900

## MODIFIED Requirements

### Requirement: Heavy orders cost more

The system SHALL price orders.

#### Scenario: Heavy

- **GIVEN** weightGrams is 5000
- **WHEN** a quote is requested
- **THEN** cents is 2600

#### Scenario: Heaviest

- **GIVEN** weightGrams is 30000
- **WHEN** a quote is requested
- **THEN** cents is 2600

#### Scenario: Just heavy

- **GIVEN** weightGrams is 1001
- **WHEN** a quote is requested
- **THEN** cents is 2600

