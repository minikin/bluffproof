@slug(every-type) @enum(speed: standard, express)
Feature: Every wire type
  Background:
    Given note is "a \"quoted\" note, and more"

  Rule: Large orders ship free
    Scenario: Large order
      Given total is 2500 and speed is express
      And gift is true
      Then fee is 0
      And label is free

    Scenario Outline: Fee for <total>
      Given total is <total>, speed is <speed>
      And gift is <gift>
      Then fee is <fee> and label is paid

      Examples:
        | total | speed    | gift  | fee |
        | 40    | standard | false | 7   |
        | 99    | express  | true  | 12  |

  Rule: Notes never change the fee
    Scenario: Table input
      Given these values:
        | field | value    |
        | total | 9007199254740991 |
        | speed | standard |
        | gift  | false    |
      Then fee is 0 and label is free
