## ADDED Requirements

### Requirement: Free orders

The system SHALL price orders.

#### Scenario: Empty

- **GIVEN** weightGrams is 0
- **WHEN** a quote is requested
- **THEN** cents is 0

## MODIFIED Requirements

### Requirement: Big orders cost more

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

## REMOVED Requirements

### Requirement: Light orders cost less

## RENAMED Requirements

- FROM: `### Requirement: Heavy orders cost more`
- TO: `### Requirement: Big orders cost more`

