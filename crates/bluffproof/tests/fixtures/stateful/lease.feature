@slug(02-lease)
@stateful
Feature: Lease lock
  Rule: A held lease blocks other clients

    Scenario: A second client waits, then gets the lease
      Given ttl is 30
      When acquire: client is "a" and now is 0
      Then granted is true
      And state: held is true
      When acquire: client is "b" and now is 29
      Then granted is false
      And state: held is true
      When release: client is "a"
      Then released is true
      And state: held is false

  Rule: Only the holder releases the lease

    Scenario: A stranger releases nothing
      Given ttl is 30
      When acquire: client is "a" and now is 5
      Then granted is true
      And state: held is true
      When release: client is "b"
      Then released is false
      And state: held is true
