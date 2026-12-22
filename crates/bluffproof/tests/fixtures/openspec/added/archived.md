# shipping Specification

## Purpose

Price orders by weight so that customers see one total before they pay for them.

## Requirements

### Requirement: Light orders cost less

The system SHALL price orders.

#### Scenario: Light

- **GIVEN** weightGrams is 500
- **WHEN** a quote is requested
- **THEN** cents is 900

### Requirement: Heavy orders cost more

The system SHALL price orders.

#### Scenario: Heavy

- **GIVEN** weightGrams is 5000
- **WHEN** a quote is requested
- **THEN** cents is 2500

#### Scenario: Heaviest

- **GIVEN** weightGrams is 30000
- **WHEN** a quote is requested
- **THEN** cents is 2500

### Requirement: Overweight orders are refused

The system SHALL price orders.

#### Scenario: Too heavy

- **GIVEN** weightGrams is 30001
- **WHEN** a quote is requested
- **THEN** cents is 0

### Requirement: Free orders

The system SHALL price orders.

#### Scenario: Empty

- **GIVEN** weightGrams is 0
- **WHEN** a quote is requested
- **THEN** cents is 0
