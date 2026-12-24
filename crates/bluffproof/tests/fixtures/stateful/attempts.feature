@slug(05-attempts) @stateful
Feature: Login attempts

  Rule: The account locks when the limit is reached

    Scenario: Two wrong passwords
      Given limit is 2
      When login: user is "a" and correct is false
      Then allowed is false
      When login: user is "a" and correct is false
      Then allowed is false
      When login: user is "a" and correct is true
      Then allowed is false
      When unlock: user is "a"
      When login: user is "a" and correct is true
      Then allowed is true
