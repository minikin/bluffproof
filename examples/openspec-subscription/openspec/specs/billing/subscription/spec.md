# Subscription life cycle

## Purpose

Decide on which days a customer can use a paid subscription, from its trial to its cancellation. The payment provider reports each payment that succeeds or fails, and the application asks for access with the current day. Days are whole numbers, counted from the start of the subscription, which is day 0.

`@stateful`

`@enum(status: trial, active, pastDue, cancelled)`

## Requirements

### Requirement: A trial gives access for its number of days

A new subscription SHALL be in trial. While it is in trial, the system SHALL give access on every day before day `trialDays`, and SHALL refuse access from day `trialDays` on.

#### Scenario: Last day of the trial

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** checkAccess: day is 13
- **THEN** allowed is true
- **AND** state: status is trial
- **WHEN** checkAccess: day is 14
- **THEN** allowed is false
- **AND** state: status is trial

### Requirement: A successful payment activates the subscription

A successful payment SHALL make every subscription active that is not cancelled. An active subscription SHALL give access on every day.

#### Scenario: Payment after the trial ended

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** checkAccess: day is 20
- **THEN** allowed is false
- **AND** state: status is trial
- **WHEN** paymentSucceeded
- **THEN** state: status is active
- **WHEN** checkAccess: day is 20
- **THEN** allowed is true
- **AND** state: status is active

#### Scenario: Payment during the grace period

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** paymentSucceeded
- **THEN** state: status is active
- **WHEN** paymentFailed: day is 40
- **THEN** state: status is pastDue
- **WHEN** paymentSucceeded
- **THEN** state: status is active
- **WHEN** checkAccess: day is 48
- **THEN** allowed is true
- **AND** state: status is active

### Requirement: A failed payment starts the grace period

A failed payment SHALL make an active subscription past due. A past due subscription SHALL give access up to and including the day that is `graceDays` days after the failed payment, and SHALL refuse access on every later day.

#### Scenario: Last day of the grace period

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** paymentSucceeded
- **THEN** state: status is active
- **WHEN** paymentFailed: day is 40
- **THEN** state: status is pastDue
- **WHEN** checkAccess: day is 47
- **THEN** allowed is true
- **AND** state: status is pastDue
- **WHEN** checkAccess: day is 48
- **THEN** allowed is false
- **AND** state: status is pastDue

### Requirement: Only an active subscription can start a grace period

A failed payment SHALL change nothing while the subscription is past due or in trial. A failed retry therefore does not extend the grace period, and a failed first payment does not extend the trial.

#### Scenario: A retry fails during the grace period

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** paymentSucceeded
- **THEN** state: status is active
- **WHEN** paymentFailed: day is 40
- **THEN** state: status is pastDue
- **WHEN** paymentFailed: day is 45
- **THEN** state: status is pastDue
- **WHEN** checkAccess: day is 48
- **THEN** allowed is false
- **AND** state: status is pastDue

#### Scenario: The first payment fails during the trial

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** paymentFailed: day is 10
- **THEN** state: status is trial
- **WHEN** checkAccess: day is 14
- **THEN** allowed is false
- **AND** state: status is trial

### Requirement: Cancellation is final

After a cancellation the system SHALL refuse access on every day, and the subscription SHALL stay cancelled, whatever is reported later.

#### Scenario: A payment arrives after the cancellation

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** paymentSucceeded
- **THEN** state: status is active
- **WHEN** cancel
- **THEN** state: status is cancelled
- **WHEN** paymentSucceeded
- **THEN** state: status is cancelled
- **WHEN** checkAccess: day is 5
- **THEN** allowed is false
- **AND** state: status is cancelled

### Requirement: An access check changes nothing

An access check SHALL NOT change the subscription or the answer to any later check.

#### Scenario: Support asks about an earlier day

- **GIVEN** trialDays is 14 and graceDays is 7
- **WHEN** paymentSucceeded
- **THEN** state: status is active
- **WHEN** paymentFailed: day is 40
- **THEN** state: status is pastDue
- **WHEN** checkAccess: day is 48
- **THEN** allowed is false
- **AND** state: status is pastDue
- **WHEN** checkAccess: day is 47
- **THEN** allowed is true
- **AND** state: status is pastDue
