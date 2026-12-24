@slug(01-cart) @stateful @enum(kind: full, partial) @int(balance) @optional(note)
Feature: Cart
  Rule: A refund lowers the balance by its amount
    Scenario: Mixed
      When add:
        """json
        {"items": [{"sku": "a", "count": 2}], "note": null}
        """
      Then balance is 2
      When refund: amount is 5 and kind is full
      Then balance is -3
      And note is "low"
      When clear
      When add:
        """json
        {"items": [], "note": "x"}
        """
      Then balance is 0
      When refund: amount is 0 and kind is partial
      Then balance is 0
      And note is null
