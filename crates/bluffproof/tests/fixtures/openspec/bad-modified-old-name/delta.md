## RENAMED Requirements

- FROM: `### Requirement: Heavy orders cost more`
- TO: `### Requirement: Big orders cost more`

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

