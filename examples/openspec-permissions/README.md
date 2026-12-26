# Document permissions

The [OpenSpec capability](openspec/specs/identity/permissions/spec.md) `identity/permissions` decides who may read, edit, delete or share a document in a team workspace. The production code is in Go: [permissions.go](permissions/permissions.go).

## The policy

An account has a role: viewer, editor or admin. It may also own the document. This is what each one may do:

| Action | Who has permission      | Locked document | Archived document |
| ------ | ----------------------- | --------------- | ----------------- |
| read   | everyone                | allowed         | allowed           |
| edit   | editor, admin or owner  | denied          | denied            |
| delete | admin or owner          | denied          | allowed           |
| share  | admin or owner          | allowed         | denied            |

A suspended account is always denied, even when it is an admin or owns the document.

Every answer has a reason. When several rules deny a request, the first of these gives the reason:

1. The account is suspended: `accountSuspended`.
2. The account has no permission: `notPermitted`.
3. The document is in the wrong state: `documentLocked` or `documentArchived`.

So an account without permission does not learn that a document is locked or archived.

## What is checked

- Each of the six requirements has its own theorem in the [Lean model](formal/Specs/IdentityPermissions.lean). The first one says that the model denies a suspended account for every role, action and document, not only for the two scenarios in the spec.
- The [Go parity test](tests/identity_permissions_oracle/adapter_test.go) calls the production function. There are only 144 possible requests, so `verify` compares the Go code with the model on all of them, and then on the 11 scenarios again.

The spec does not say how to find out who owns a document or who is suspended. The caller passes these in, and nothing here checks that they are right.

## Run it

From this directory, with Go 1.21 or later, Bluffproof and the pinned Lean toolchain installed, run:

```sh
bluffproof compile --check
bluffproof verify --require-suites
```

`npx @fission-ai/openspec@2.4.2 validate --all --strict` checks the spec's format.

## Break it

Suppose someone adds a shortcut for owners at the top of `Decide` in `permissions.go`:

```go
if r.Owner && r.State == Open {
	return Decision{Allowed: true, Reason: Granted}
}
```

It looks harmless, because owners may do everything with their own open documents. But it now runs before the check for suspended accounts. `bluffproof verify --require-suites` exits with code 13 and shows a request that gets the wrong answer:

```text
Counterexample (Go suite)
  Input: {"action":"read","documentState":"open","isOwner":true,"isSuspended":true,"role":"viewer"}
  Expected: {"allowed":false,"reason":"accountSuspended"}
  Actual: {"allowed":true,"reason":"granted"}
```

A suspended account can still open its own documents. Remove the shortcut, and `verify` passes again.
