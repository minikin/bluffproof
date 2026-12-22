@slug(finite) @enum(role: admin, guest)
Feature: A finite domain
  Rule: Only an active admin may write
    Scenario: Active admin
      Given role is admin and active is true
      Then allowed is true
    Scenario: Guest
      Given role is guest and active is true
      Then allowed is false
