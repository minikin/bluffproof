import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Lease

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
structure Setup where
  ttl : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure AcquireArgs where
  client : String
  now : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure AcquireResult where
  granted : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure ReleaseArgs where
  client : String
  deriving Repr, DecidableEq, FromJson, ToJson

structure ReleaseResult where
  released : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure Observed where
  held : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Command where
  | acquire (args : AcquireArgs)
  | release (args : ReleaseArgs)
  deriving Repr, DecidableEq

inductive Result where
  | acquire (result : AcquireResult)
  | release (result : ReleaseResult)
  deriving Repr, DecidableEq

instance : FromJson Command where
  fromJson? json := do
    match ← json.getObjValAs? String "name" with
    | "acquire" => return .acquire (← json.getObjValAs? AcquireArgs "args")
    | "release" => return .release (← json.getObjValAs? ReleaseArgs "args")
    | name => throw s!"unknown command '{name}'"

instance : ToJson Result where
  toJson
    | .acquire result => Lean.toJson result
    | .release result => Lean.toJson result

/-- What one command returned, and the state after it. -/
structure Step where
  result : Result
  state : Observed
  deriving Repr, DecidableEq, ToJson

structure SpecInput where
  setup : Setup
  commands : List Command
  deriving Repr, DecidableEq, FromJson

structure SpecOutput where
  steps : List Step
  deriving Repr, DecidableEq, ToJson

-- END GENERATED TYPES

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


-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

/-- Runs one command: the next state and what the command returned. -/
def step (setup : Setup) (state : State) : Command → State × Result
  | .acquire args =>
    let next := onAcquire setup state args
    (next.1, .acquire next.2)
  | .release args =>
    let next := onRelease setup state args
    (next.1, .release next.2)

/-- Runs `commands` one after the other from `state`. -/
def runFrom (setup : Setup) (state : State) : List Command → List Step
  | [] => []
  | command :: rest =>
    let next := step setup state command
    { result := next.2, state := observe setup next.1 } :: runFrom setup next.1 rest

def evaluate (input : SpecInput) : SpecOutput :=
  { steps := runFrom input.setup (init input.setup) input.commands }

/-- The states that some sequence of commands leads to. -/
inductive Reachable (setup : Setup) : State → Prop where
  | start : Reachable setup (init setup)
  | next {state : State} (command : Command) (before : Reachable setup state) :
      Reachable setup (step setup state command).1

def evalWireJson (j : Json) : Except String Json := do
    OracleWire.checkExactKeys "payload" ["commands", "setup"] j
    let setup ← OracleWire.getObjField "payload" "setup" j
    OracleWire.checkExactKeys "payload.setup" ["ttl"] setup
    let payload_setup_ttl ← OracleWire.getObjField "payload.setup" "ttl" setup
    OracleWire.checkSafeNat "payload.setup.ttl" (← Lean.fromJson? (α := Nat) payload_setup_ttl)
    for command in (← OracleWire.getArrElems "payload.commands" (← OracleWire.getObjField "payload" "commands" j)) do
      OracleWire.checkExactKeys "payload.commands[]" ["args", "name"] command
      let args ← OracleWire.getObjField "payload.commands[]" "args" command
      match ← command.getObjValAs? String "name" with
      | "acquire" =>
        OracleWire.checkExactKeys "acquire.args" ["client", "now"] args
        OracleWire.requireStrField "acquire.args" "client" args
        let acquire_args_now ← OracleWire.getObjField "acquire.args" "now" args
        OracleWire.checkSafeNat "acquire.args.now" (← Lean.fromJson? (α := Nat) acquire_args_now)
      | "release" =>
        OracleWire.checkExactKeys "release.args" ["client"] args
        OracleWire.requireStrField "release.args" "client" args
      | name => throw s!"payload.commands[].name: unknown command '{name}'"
    let input ← Lean.fromJson? (α := SpecInput) j
    let output := _root_.Specs.Lease.evaluate input
    let encoded := Lean.toJson output
    for (done, step) in output.steps.zip (← OracleWire.getArrElems "result.steps" (← OracleWire.getObjField "result" "steps" encoded)) do
      OracleWire.checkExactKeys "result.steps[]" ["result", "state"] step
      let state ← OracleWire.getObjField "result.steps[]" "state" step
      OracleWire.checkExactKeys "state" ["held"] state
      let result ← OracleWire.getObjField "result.steps[]" "result" step
      match done.result with
      | .acquire _ =>
        OracleWire.checkExactKeys "acquire.result" ["granted"] result
      | .release _ =>
        OracleWire.checkExactKeys "release.result" ["released"] result
    pure encoded

-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: A second client waits, then gets the lease
example : evaluate ({ setup := { ttl := 30 : Setup }, commands := [.acquire { client := "a", now := 0 : AcquireArgs }, .acquire { client := "b", now := 29 : AcquireArgs }, .release { client := "a" : ReleaseArgs }] }) = { steps := [{ result := .acquire { granted := true : AcquireResult }, state := { held := true : Observed } }, { result := .acquire { granted := false : AcquireResult }, state := { held := true : Observed } }, { result := .release { released := true : ReleaseResult }, state := { held := false : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onAcquire, onRelease, observe]; done)

-- Scenario: A stranger releases nothing
example : evaluate ({ setup := { ttl := 30 : Setup }, commands := [.acquire { client := "a", now := 5 : AcquireArgs }, .release { client := "b" : ReleaseArgs }] }) = { steps := [{ result := .acquire { granted := true : AcquireResult }, state := { held := true : Observed } }, { result := .release { released := false : ReleaseResult }, state := { held := true : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onAcquire, onRelease, observe]; done)

-- END GENERATED EXAMPLES

-- Rule 1: A held lease blocks other clients
theorem rule_1_a_held_lease_blocks_other_clients (setup : Setup) (state : State)
    (_h : Reachable setup state) (first second : AcquireArgs)
    (granted : (onAcquire setup state first).2.granted = true)
    (other : first.client ≠ second.client) (early : second.now < first.now + setup.ttl) :
    (onAcquire setup (onAcquire setup state first).1 second).2.granted = false := by
  unfold onAcquire at granted ⊢
  split at granted <;> simp_all [blocked]

-- Rule 2: Only the holder releases the lease
theorem rule_2_only_the_holder_releases_the_lease (setup : Setup) (state : State)
    (_h : Reachable setup state) (acquired : AcquireArgs) (args : ReleaseArgs)
    (granted : (onAcquire setup state acquired).2.granted = true) :
    (onRelease setup (onAcquire setup state acquired).1 args).2.released =
      decide (acquired.client = args.client) := by
  unfold onAcquire at granted ⊢
  split at granted <;> simp_all [onRelease]
  split <;> simp_all

end Specs.Lease
