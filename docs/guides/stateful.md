# Test a sequence of commands

Some rules are about what happened before: a lock that somebody else holds, a retry limit, a cart
that is already paid. A `@stateful` feature describes such code as a setup and a sequence of
**commands**. Lean proves each rule for every state that commands can lead to, and `verify` runs
1,000 or more sequences on your code and on the model.

You need the setup of [Write a spec](writing-a-spec.md). The
[complete example](../../examples/python-lease) is a lock that expires.

## 1. Write the feature

`specs/01-lease.feature`:

```gherkin
@slug(01-lease)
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
```

- `Given` holds the setup, which all commands of a scenario share.
- `When <command>: <values>` runs one command. A command without values is only its name, as in
  `When reset`.
- `Then` holds what that command returns.
- `And state: <values>` holds what anybody can see of the state after the command. Leave it out of
  every step, or write it after every command.

Pass the time, random numbers and other outside facts in as values, like `now` above. The
[reference](../reference/gherkin.md#sequences-of-commands) has the full syntax.

## 2. Write the model

`bluffproof compile` writes the types and a gap for each function in `formal/Specs/Lease.lean`. You
write these:

| In Lean | What it is |
|---|---|
| `State` | What the model remembers from one command to the next |
| `init` | The state before the first command |
| `onAcquire`, `onRelease` | One function for each command. It returns the next state and the result. |
| `observe` | What the `state:` steps show of a state |

```lean
/-- What the model remembers from one command to the next. -/
structure State where
  holder : Option (String × Nat)
  deriving Repr, DecidableEq

def init (_setup : Setup) : State := { holder := none }

/-- Whether somebody else holds the lease at `now`. -/
def blocked (setup : Setup) (state : State) (client : String) (now : Nat) : Bool :=
  match state.holder with
  | some (holder, since) => holder != client && now < since + setup.ttl
  | none => false

def onAcquire (setup : Setup) (state : State) (args : AcquireArgs) : State × AcquireResult :=
  if blocked setup state args.client args.now then (state, { granted := false })
  else ({ holder := some (args.client, args.now) }, { granted := true })

def onRelease (_setup : Setup) (state : State) (args : ReleaseArgs) : State × ReleaseResult :=
  match state.holder with
  | some (holder, _) =>
    if holder = args.client then ({ holder := none }, { released := true })
    else (state, { released := false })
  | none => (state, { released := false })

def observe (_setup : Setup) (state : State) : Observed := { held := state.holder.isSome }
```

The model can use any time that fits in a `Nat`, but `verify` sends and compares only numbers up to
9007199254740991 (2^53 - 1), the largest that JSON holds safely. When a sum can pass that, give it a
limit in the model and in your code. If no caller can pass such numbers, a
[`@range`](../reference/gherkin.md#number-ranges) for the setup or an argument leaves them out.

`compile` generates the rest: `evaluate` runs a whole sequence, and `Reachable setup state` says that
some sequence of commands leads to `state`.

## 3. Prove the rules

Leave a proof as `sorry` and run [`bluffproof prove`](../reference/cli.md#prove) first. It writes the
simple proofs that it finds, or shows commands that break the rule. It tries at most a few thousand
sequences, most of them short, so finding none is no evidence that the rule holds.

State a rule for every reachable state, so that it holds after any sequence:

```lean
theorem rule_1_a_held_lease_blocks_other_clients (setup : Setup) (state : State)
    (_h : Reachable setup state) (first second : AcquireArgs)
    (granted : (onAcquire setup state first).2.granted = true)
    (other : first.client ≠ second.client) (early : second.now < first.now + setup.ttl) :
    (onAcquire setup (onAcquire setup state first).1 second).2.granted = false := by
  unfold onAcquire at granted ⊢
  split at granted <;> simp_all [blocked]
```

When the proof needs a fact about the state, such as "the count never passes the limit", prove it
first by induction on `Reachable`: once for `start` and once for `next`. Write that helper as a
`private theorem`. `verify` takes every other theorem for a rule, and a fact about the state alone is
none.

`verify` refuses the usual theorems that say nothing about what a command does:

- one that is only about the fields of `State`, because no implementation shows them. Say what a
  command returns, or what `observe` shows.
- one that is only about a few states or a few short sequences. A rule has one of two forms. It is
  about a variable `state`, which it can assume to be `Reachable`. Or it uses `evaluate` with
  commands that can go on: `.acquire args :: rest` for a rule about the first command, or
  `List.replicate n (.acquire args)` for one about many attempts.

A rule may assume things about `rest` and `n`, but nothing that limits how long the sequence can get.
`∀ command ∈ rest, command ≠ .reset` and `n ≤ setup.limit` are fine. `rest = []`, `rest.length < 5`
and a condition of a form that `verify` does not know are refused, and so is every use of `Reachable`
other than to assume it. A theorem such as `steps.length ≠ 1 ∨ ...`, which holds for any longer run
whatever the commands do, is refused too.

This finds the usual mistakes, not all of them. A rule that passes can still say little, for example
when an `∨` or an `if` in it holds for most sequences. The
[strength score](../reference/evidence.md#strength-score) does not show that either: it measures the
compared sequences, not the rules. So read what each rule promises, and when.

`verify` does not notice a rule whose condition no reachable state meets. For example, a rule that
assumes `state.count > setup.limit` says nothing when the count never passes the limit. `prove` says
so when none of the states that it tried meets the condition. To check a rule yourself, add a scenario that meets its condition: if you cannot write one, the rule is probably empty.

## 4. Connect your code

The generated test holds an adapter with one method for each command. In Python:

```python
class Adapter:
    def __init__(self, setup):
        self.lease = Lease(setup["ttl"])

    def acquire(self, args):
        return {"granted": self.lease.acquire(args["client"], args["now"])}

    def release(self, args):
        return {"released": self.lease.release(args["client"])}

    def observe(self):
        return {"held": self.lease.held}
```

| Language | Start of a sequence | A command | The state |
|---|---|---|---|
| Rust | `fn start(setup: &Json) -> Self` | `fn acquire(&mut self, args: &Json) -> Json` | `fn observe(&self) -> Json` |
| TypeScript | `constructor(setup: Setup)` | `acquire(args: AcquireArgs)`, which can be `async` | `observe()` |
| Python | `__init__(self, setup)` | `acquire(self, args)` | `observe(self)` |
| Go | `func start(setup Setup) *adapter` | `func (a *adapter) Acquire(args AcquireArgs) AcquireResult` | `func (a *adapter) observe() Observed` |

Each sequence gets a new adapter. Create everything there that the commands change. When code keeps
its state in a global variable or a database, clear it at the start. `verify` runs some sequences
twice, and fails when an earlier one left something behind, or when the clock or a random number
changes an answer. A sequence that fails only by chance does not go into `specs/corpus/`.

Return plain values: numbers, text, lists and objects. JSON cannot hold `NaN` or an infinite number,
and the tests in Python, TypeScript and Go refuse them. In Rust, `serde_json` turns them into `null`
before the test sees them, so check an `f64` yourself before you build the answer.

## 5. Verify

`bluffproof verify --require-suites` compares every step of every sequence. A failure shows the
shortest sequence it found, step by step:

```text
Counterexample (Python suite), 2 commands
  Setup: {"ttl":0}
  1. acquire {"client":"","now":0}    granted: true; state held: true
  2. acquire {"client":"a","now":0}   expected {"granted":true}   actual {"granted":false}
```

This lock never expires. No scenario of the feature shows that, and no single command does.

`verify` runs the scenarios, the sequences in `specs/corpus/`, and sequences that it builds:

- every command, and every pair of commands one after the other, for up to 16 commands
- each command repeated as often as a number in the rules or the model says, and once more and once
  less, for numbers up to 256
- both ends of each `@range`, in the setup and in every command that has the field
- the numbers and short strings of your code, each in one field, and as a number of repeats too. This
  is for Rust, TypeScript, JavaScript and Python
  ([Constants from the code](../reference/evidence.md#constants-from-the-code))
- 1,000 random sequences of up to 50 commands, in which values come back or move by one

After a pass, the [strength score](../reference/evidence.md#strength-score) says how many small faults
in `init`, `observe` and the functions of the commands these sequences would notice. The check for
[answers that the rules leave open](../reference/evidence.md#answers-that-the-rules-leave-open) does not
look at stateful features, so read what each rule promises.

A mistake that needs a longer sequence, or values that none of these reach, can pass. The proof
covers what the rules say, and only for the model.

## Limits

- Commands run one after the other. Races between threads are not tested.
- One object lives at a time. Two that exist together and share something by mistake are not tested.
- Only the generated test, or an adapter for the
  [adapter protocol](../reference/adapter-protocol.md), can compare a stateful feature. Lines that a
  suite writes to `BLUFFPROOF_PARITY_REPORT` do not count for it.
- The tests connect over a Unix socket, so they run on Linux and macOS.
