@slug(01-rate-limit)
Feature: Fixed-window rate limit
  Charge each accepted request against the current window.
  The caller supplies the limit, previous usage, and request cost.

  Rule: Allow requests within the limit

    Scenario: A request consumes the final token
      Given limit is 10 and used is 8 and cost is 2
      When the request is charged
      Then allowed is true and rejected is false and remaining is 0

    Scenario Outline: Decide requests at the capacity boundary
      Given limit is <limit>, used is <used>, cost is <cost>
      When the request is charged
      Then allowed is <allowed>, rejected is <rejected>, remaining is <remaining>

      Examples:
        | limit            | used             | cost | allowed | rejected | remaining |
        | 0                | 0                | 0    | true    | false    | 0         |
        | 0                | 0                | 1    | false   | true     | 0         |
        | 9007199254740991 | 9007199254740990 | 1    | true    | false    | 0         |
        | 9007199254740991 | 9007199254740990 | 2    | false   | true     | 1         |

  Rule: Charge the cost of accepted requests

    Scenario: An accepted request leaves unused tokens
      Given limit is 10 and used is 3 and cost is 2
      When the request is charged
      Then allowed is true and rejected is false and remaining is 5

  Rule: Preserve available capacity when a request is rejected

    Scenario: A rejected request leaves the previous capacity intact
      Given limit is 10 and used is 8 and cost is 3
      When the request is charged
      Then allowed is false and rejected is true and remaining is 2

    Scenario: Usage above the limit has no available capacity
      Given limit is 1 and used is 2 and cost is 0
      When the request is charged
      Then allowed is false and rejected is true and remaining is 0
