# Adapter protocol

An **adapter** is a small test in any language that lets `bluffproof verify` call your code. It
connects to `verify`, receives inputs and returns what your code computes for them. `verify`
chooses the inputs, knows the model's answers, compares, and finds the simplest input that fails.
The adapter does none of that, so it stays short.

`bluffproof compile` generates the adapter for [Go](../guides/go.md). This page is all you need to
write one for another language. It works for [Gherkin features](gherkin.md) and OpenSpec
capabilities, not for hand-written specs.

## A whole session

`->` is a line from the adapter, `<-` a line from `verify`:

```text
-> {"type":"hello","protocols":[1],"token":"3f9c...","adapter":"go","spec":"01-shipping","schema":"sha256:5a0c..."}
<- {"type":"welcome","protocol":1}
<- {"type":"case","id":4417925380312,"input":{"total":250}}
-> {"type":"result","id":4417925380312,"output":{"fee":0}}
<- {"type":"case","id":982211064471,"input":{"total":100}}
-> {"type":"panic","id":982211064471,"message":"division by zero at shipping.go:14"}
<- {"type":"done","passed":false,"message":"the implementation and the model differ. ..."}
```

## Connect

`verify` sets `BLUFFPROOF_ADAPTER_SOCKET` for every suite it runs. It holds the path of a Unix
stream socket. Without the variable, `verify` is not running: skip the test.

- Use one connection for each spec. Several specs can connect at the same time, also from several
  processes.
- Connect once per spec and suite. A second connection for the same spec fails the suite.
- Each message is one JSON object on one line, in UTF-8, and ends with `\n`. A line has at most
  8 MiB.
- Ignore fields that you do not know. Treat an unknown `type` as an error.
- A key must not appear twice in an object.

`verify` also sets `BLUFFPROOF_ADAPTER_TOKEN` to a text that is new for each suite and run. The first
message repeats it, so a program that an earlier suite left behind cannot answer by accident. Pass
both variables on when a test runner cleans the environment of its tests. A server that runs all the
time does not know the token. A suite in a container cannot reach the socket.

## Messages from the adapter

### hello

The first message. Send it within 30 seconds of connecting.

| Field | Value |
|---|---|
| `type` | `"hello"` |
| `protocols` | The versions the adapter speaks: `[1]` |
| `token` | The value of `BLUFFPROOF_ADAPTER_TOKEN`, unchanged |
| `adapter` | The language, for reports: 1 to 32 lowercase letters, digits or hyphens |
| `spec` | The full slug of the feature, such as `01-shipping` |
| `schema` | A hash of the slug and of the input and output fields with their types |

You do not compute `schema`. Send any text the first time. `verify` refuses the adapter and prints
the hash to send. Copy it into the adapter. When the fields of the feature change, the hash does too,
and `verify` tells you to look at the adapter again.

### result

What your code returned for one case. Send exactly one `result` or `panic` for each `case`.

| Field | Value |
|---|---|
| `type` | `"result"` |
| `id` | The `id` of the case, unchanged. It is a whole number below 2^53. |
| `output` | A JSON object with every output field |

Write each value like this:

| Type in the feature | JSON |
|---|---|
| `Nat`, `Int` | A whole number without a fraction or an exponent: `5`, not `5.0`. Every digit counts, so do not pass it through a 64-bit float. |
| A number with `@range` | The same. Every input is inside the range, and both ends are always among them. An output outside it cannot agree with the model. |
| `Bool` | `true` or `false` |
| `String` | A string. Every character counts, also invisible ones. |
| Enum | A string: the variant as the feature writes it |
| Optional | The value, or `null`. Do not leave the field out. |
| Array | An array, `[]` when it is empty |
| Object | An object with every field |

The order of the fields in an object does not matter. A missing or an additional field is a
difference.

### panic

Your code threw, panicked or ended the thread for this case. That counts as a wrong answer, so
`verify` shows the input and looks for a simpler one.

| Field | Value |
|---|---|
| `type` | `"panic"` |
| `id` | The `id` of the case |
| `message` | What went wrong, and in which file and line. Reports show the start of it. |

Send it as well when the output cannot be written as JSON. Do not turn an exception into a `result`.

## Messages from verify

| `type` | Fields | What to do |
|---|---|---|
| `welcome` | `protocol`: the version to use | Wait for the next message |
| `case` | `id`, and `input`: a JSON object with every input field | Call your code and answer within 30 seconds |
| `done` | `passed`, `message` | Close the connection. Pass the test if `passed` is true, or else fail it with `message`. |
| `skip` | `message` | This run does not compare the spec, for example because of `--spec`. Close the connection and skip the test. |
| `refuse` | `message` | `verify` cannot use this adapter. Close the connection and fail the test with `message`. |

`verify` sends the next `case` after it has read the answer to the last one. The same input can come
more than once. That is how it finds code that keeps state between calls, and how it repeats a
failure.

Numbers in an input go up to 9007199254740991, and signed ones down to its negative. Read them into
a type that holds all of them.

## Rules for the adapter

1. Return only what your code computes. An adapter never needs the oracle. When a suite asks the
   oracle about a spec that an adapter answers for, `verify` fails.
2. Answer every case. When the process ends, hangs or closes the connection instead, the suite
   fails and the report names the input that came last. If the process ended, an earlier case can be
   the cause. `verify` stops a suite that does not answer in time.
3. End everything that you started. A process that still holds the connection a second after the
   suite has ended fails the suite.
4. Exit with status 0 only when the test passed. `verify` decides by itself, but it also fails a
   suite that exits with another status.

## A complete adapter

This Python program answers for the feature with the slug `01-shipping`. Replace `evaluate`, the
slug and the hash.

```python
import json
import os
import socket
import sys


def evaluate(value):
    return {"fee": 0 if value["total"] >= 100 else 7}


def answer(case):
    try:
        return {"type": "result", "id": case["id"], "output": evaluate(case["input"])}
    except Exception as error:
        return {"type": "panic", "id": case["id"], "message": repr(error)}


def main():
    path = os.environ.get("BLUFFPROOF_ADAPTER_SOCKET")
    if not path:
        print("skipped: run bluffproof verify --require-suites")
        return
    connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    connection.connect(path)
    with connection, connection.makefile("rw", encoding="utf-8", newline="\n") as stream:

        def send(message):
            stream.write(json.dumps(message) + "\n")
            stream.flush()

        send({"type": "hello", "protocols": [1], "adapter": "python-socket",
              "token": os.environ["BLUFFPROOF_ADAPTER_TOKEN"],
              "spec": "01-shipping", "schema": "copy the hash that verify prints"})
        for line in stream:
            message = json.loads(line)
            kind = message["type"]
            if kind == "case":
                send(answer(message))
            elif kind == "skip" or (kind == "done" and message["passed"]):
                return
            elif kind != "welcome":
                sys.exit(message.get("message", "unknown message " + kind))
        sys.exit("verify closed the connection")


main()
```

[Set up a project](#set-up-a-project) shows how to run it.

## Set up a project

These steps start a project in a language that `compile` does not know. They use the program above.
Do not start with `init --bdd`, because it creates a Rust project when it finds no manifest.

1. Write the feature `specs/01-shipping.feature.md`:

   ```markdown
   `@slug(01-shipping)`
   # Feature: Shipping

   ## Rule: Orders from 100 ship free

   ### Scenario: Large order

   - Given total is 250
   - Then fee is 0

   ### Scenario: Small order

   - Given total is 99
   - Then fee is 7
   ```

2. Name the command that runs the adapter in `.bluffproof.toml`. Without a [suite](config.md),
   `verify --require-suites` stops with `BP304`.

   ```toml
   [suites.shipping]
   command = ["python3", "tests/shipping_adapter.py"]
   ```

3. Create the Lean files, and delete the Rust test that `compile` adds when it knows no language of
   the project. `verify` fails while a generated test is there that no suite runs, so delete it after
   each `compile`.

   ```bash
   bluffproof compile
   rm tests/01_shipping_oracle.rs
   bluffproof toolchain --local
   ```

4. Write the model and the proof in `formal/Specs/Shipping.lean`. Replace `evaluate` with:

   ```lean
   def evaluate (input : SpecInput) : SpecOutput :=
     { fee := if input.total ≥ 100 then 0 else 7 }
   ```

   Replace the theorem at the end with:

   ```lean
   theorem rule_1_orders_from_100_ship_free (input : SpecInput) (h : input.total ≥ 100) :
       (evaluate input).fee = 0 := by
     simp [evaluate, h]
   ```

5. Save the program as `tests/shipping_adapter.py`.
6. Run `bluffproof verify --require-suites`. It refuses the adapter and prints the schema. Copy that
   into the adapter, and run the command again. It passes.

## Sequences of commands

For a [`@stateful` feature](../guides/stateful.md), one case is a whole sequence. Start with a new
object for each case, run the commands in order, and answer with one step for each:

```text
<- {"type":"case","id":71,"input":{"setup":{"ttl":30},"commands":[{"name":"acquire","args":{"client":"a","now":0}},{"name":"reset","args":{}}]}}
-> {"type":"result","id":71,"output":{"steps":[{"result":{"granted":true},"state":{"held":true}},{"result":{},"state":{"held":false}}]}}
```

- `setup` and `args` are objects, `{}` when the feature gives them no values. So is `result`.
- `state` holds what the `state:` steps name. Leave the field out when the feature has none.
- Start the message of a `panic` with `command 2 (reset): ` when the second command failed, so that the
  report shows it at that step.

## What verify sends

First every scenario, then every input saved in `specs/corpus/`, then the
[guided inputs](evidence.md#which-inputs-are-compared), then 1,000 generated ones, half of them new in
each run. A feature that has at most 1,000 possible inputs of booleans and enums gets every one of
them instead of the generated ones. At the end, up to 50 of the inputs come again in reverse order.

`verify` asks the oracle for all answers at once before it sends the first case. After the first wrong
answer it sends simpler inputs, for at most 20 seconds, and reports the simplest one that fails.
`BLUFFPROOF_PARITY_SEED` repeats a run with the seed that a failure printed.

After a failure `verify` saves the reported input to `specs/corpus/`. When the code keeps state or its
process ended, it also reports and saves the input before it. The next run on the same computer
sends the same inputs again, until the feature passes, and names their seed in a warning. The seed is
in `formal/.lake/bluffproof/failed-seeds.json`. Runs with `--fresh` or with `CI` set ignore it.

## Versions

This page describes version 1. A later version gets a new number, and `verify` picks one from
`protocols`. When there is none that it speaks, it refuses the adapter and says so. New optional fields
can appear in version 1.
