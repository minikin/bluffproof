`@slug(01-access)` `@enum(mode: off, read, write)`
# Feature: Access

Read is allowed. Off is refused. Write is allowed only when the caller confirmed it.
The input is one of three modes and a boolean, so there are six possible requests.

## Rule: Read is allowed and off is refused

### Scenario: Read without confirmation

- Given mode is read and confirmed is false
- When the request is decided
- Then allowed is true

### Scenario: Off even when confirmed

- Given mode is off and confirmed is true
- When the request is decided
- Then allowed is false

## Rule: Write requires confirmation

### Scenario: Confirmed write

- Given mode is write and confirmed is true
- When the request is decided
- Then allowed is true

### Scenario: Unconfirmed write

- Given mode is write and confirmed is false
- When the request is decided
- Then allowed is false
