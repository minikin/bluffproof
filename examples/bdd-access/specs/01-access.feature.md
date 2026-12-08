`@slug(01-access)` `@enum(scope: read, write, admin)`
# Feature: API token

A signed-in user can create a token for themselves.
A read token is issued with no extra step.
A write token is issued only after they confirm the dialog.
The page never issues an admin token, even when they confirm.

## Rule: A read token is issued and an admin token is refused

### Scenario: Read token without confirmation

- Given scope is read and confirmed is false
- When the token is requested
- Then issued is true

### Scenario: Admin token even when confirmed

- Given scope is admin and confirmed is true
- When the token is requested
- Then issued is false

## Rule: A write token requires confirmation

### Scenario: Confirmed write token

- Given scope is write and confirmed is true
- When the token is requested
- Then issued is true

### Scenario: Unconfirmed write token

- Given scope is write and confirmed is false
- When the token is requested
- Then issued is false
