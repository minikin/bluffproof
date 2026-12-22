`@slug(nested)`
`@enum(roles: admin, read-only)` `@enum(kind: a, b)`

# Feature: Nested values

## Rule: Items are counted

### Scenario: Two items

- Given this order:

```json
{
  "items": [{"sku": "a", "count": 2, "tags": ["x", "y"], "kind": "a"}, {"sku": "b", "count": 0, "tags": [], "kind": "b"}],
  "owner": {"name": "Ada", "active": true, "roles": ["admin"]},
  "grid": [[1, 2], []]
}
```

- When it is counted
- Then result is

```json
{"total": 2, "lines": [{"sku": "a", "ok": true}], "roles": ["read-only"]}
```

### Scenario: No items

- Given this order:

```json
{"items": [], "owner": {"name": "", "active": false, "roles": []}, "grid": []}
```

- Then result is

```json
{"total": 0, "lines": [], "roles": []}
```
