# Test Go code

This guide checks a Go function against a [feature](writing-a-spec.md). You need Go 1.21 or later and
[Bluffproof](../install.md). The generated test uses only Go's standard library.

## Start

In an empty directory, or in the directory that holds your `go.mod`:

```bash
bluffproof init 01-shipping --bdd --lang go
bluffproof toolchain --local
```

Add `.elan/` and `formal/.lake/` to `.gitignore`. `init` creates a `go.mod` when there is none.

| Path | Holds |
|---|---|
| `specs/01-shipping.feature.md` | The rules and their scenarios |
| `formal/Specs/Shipping.lean` | The Lean model and the proofs |
| `tests/01_shipping_oracle/adapter_test.go` | `evaluate`, which calls your code. Yours to edit. |
| `tests/01_shipping_oracle/bluffproof_test.go` | The types and the test. Generated, so do not edit it. |

Write the rules, the model and the proofs as [Write a spec](writing-a-spec.md) shows. Run
`bluffproof compile` after each change of the feature.

## Connect your code

`bluffproof_test.go` declares the types `Input` and `Output` from the fields of the feature. Import
your package in `adapter_test.go` and call it:

```go
package oracle

import "example.com/shop/shipping"

func evaluate(input Input) Output {
	return Output{Fee: shipping.Fee(input.Total)}
}
```

Convert the values, call, convert back, and nothing more. Until you replace `notConnected`, `verify`
stops and names the file to change.

| Type in the feature | Go |
|---|---|
| `Nat` | `uint64` |
| `Int`, with `@int` | `int64` |
| A number with [`@range`](../reference/gherkin.md#number-ranges) | The same `uint64` or `int64`. `verify` sends only numbers of the range, so a conversion such as `uint32(input.Minutes)` is safe when the range fits. |
| `Bool`, `String` | `bool`, `string` |
| `@enum(tier: basic, gold)` | `type InputTier string`, with the constants `InputTierBasic` and `InputTierGold` |
| `@optional(note)` | `*string`, where `nil` is `null` |
| Array | A slice. A `nil` slice counts as an empty list. |
| Object | A struct, such as `InputLinesItem` for one item of `lines` |

Go cannot import a `main` package, so put the function into another one. It must be exported. A
package below `internal/` works.

## Run

```bash
bluffproof verify --require-suites
```

`verify` runs `go test -count=1 ./tests/...` in the project root. It sends the test its inputs over
a [socket](../reference/adapter-protocol.md) and compares the outputs with the model. The Go build
cache works as usual, so only changed packages are compiled again. A plain `go test ./...` skips the
parity test.

A mistake looks like this:

```text
Counterexample (Go suite)
  Input: {"total":100}
  Expected: {"fee":0}
  Actual: {"fee":7}
```

A panic counts as a wrong answer and shows the message and the line in your code. The same holds for
`runtime.Goexit`, for `os.Exit` and for a call that takes longer than 30 seconds.

A panic in a goroutine that your code started ends the whole test, maybe some cases later. The report
then names the case that was running and says that an earlier one can be the cause.

## What Go does differently

- **Overflow.** `uint64` and `int64` wrap around without an error, while numbers in Lean have no
  limit. `used+cost > limit` is wrong for large numbers. `cost > limit-used`, after a check that
  `used <= limit`, is right.
- **Subtraction.** `3 - 5` is `0` for `Nat` in Lean. For `uint64` it is 18446744073709551614.
- **Division.** Go rounds towards zero, like `Int.tdiv`. Division by zero panics, and gives `0` in Lean.
- **Text.** `len(s)` counts bytes. `utf8.RuneCountInString(s)` counts what Lean's `String.length` does.

[Gherkin](../reference/gherkin.md) compares the arithmetic of the languages.

## Other layouts

When the tests need build tags or other flags, name the command in `.bluffproof.toml`:

```toml
[suites.go]
command = ["go", "test", "-count=1", "-tags", "parity", "./tests/..."]
```

Keep `-count=1`. Without it, Go can repeat the result of an earlier run and start no test.

When your `go.mod` is in a subdirectory such as `svc/`, the tests are outside its module. Give them a
module of their own, `tests/go.mod`, that points to yours:

```text
module example.com/parity

go 1.21

require example.com/shop v0.0.0

replace example.com/shop => ../svc
```

Then start the tests from there in `.bluffproof.toml`. Create or update them with
`bluffproof compile --lang go`.

```toml
[suites.go]
command = ["go", "test", "-count=1", "./..."]
cwd = "tests"
```

A suite in a container cannot reach the socket. Run `verify` inside the container instead.

[examples/go-rate-limit](../../examples/go-rate-limit) is a finished project.
