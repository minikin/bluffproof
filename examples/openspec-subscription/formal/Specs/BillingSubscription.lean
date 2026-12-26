import Lean.Data.Json
import Specs.OracleWire

namespace Specs.BillingSubscription

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
structure Setup where
  graceDays : Nat
  trialDays : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CheckAccessArgs where
  day : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CheckAccessResult where
  allowed : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure PaymentFailedArgs where
  day : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Status_Enum where
  | «trial»
  | «active»
  | «pastDue»
  | «cancelled»
  deriving Repr, DecidableEq, FromJson, ToJson

structure Observed where
  status : Status_Enum
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Command where
  | cancel
  | checkAccess (args : CheckAccessArgs)
  | paymentFailed (args : PaymentFailedArgs)
  | paymentSucceeded
  deriving Repr, DecidableEq

inductive Result where
  | cancel
  | checkAccess (result : CheckAccessResult)
  | paymentFailed
  | paymentSucceeded
  deriving Repr, DecidableEq

instance : FromJson Command where
  fromJson? json := do
    match ← json.getObjValAs? String "name" with
    | "cancel" => return .cancel
    | "checkAccess" => return .checkAccess (← json.getObjValAs? CheckAccessArgs "args")
    | "paymentFailed" => return .paymentFailed (← json.getObjValAs? PaymentFailedArgs "args")
    | "paymentSucceeded" => return .paymentSucceeded
    | name => throw s!"unknown command '{name}'"

instance : ToJson Result where
  toJson
    | .cancel => Json.mkObj []
    | .checkAccess result => Lean.toJson result
    | .paymentFailed => Json.mkObj []
    | .paymentSucceeded => Json.mkObj []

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
inductive State where
  | trial
  | active
  | pastDue (failedOn : Nat)
  | cancelled
  deriving Repr, DecidableEq

def init (_setup : Setup) : State := .trial

def onCancel (_setup : Setup) (_state : State) : State := .cancelled

/-- Whether the customer can use the subscription on `day`. -/
def hasAccess (setup : Setup) (state : State) (day : Nat) : Bool :=
  match state with
  | .trial => day < setup.trialDays
  | .active => true
  | .pastDue failedOn => day ≤ failedOn + setup.graceDays
  | .cancelled => false

def onCheckAccess (setup : Setup) (state : State) (args : CheckAccessArgs) :
    State × CheckAccessResult :=
  (state, { allowed := hasAccess setup state args.day })

def onPaymentFailed (_setup : Setup) (state : State) (args : PaymentFailedArgs) : State :=
  match state with
  | .active => .pastDue args.day
  | _ => state

def onPaymentSucceeded (_setup : Setup) (state : State) : State :=
  match state with
  | .cancelled => .cancelled
  | _ => .active

def observe (_setup : Setup) (state : State) : Observed :=
  match state with
  | .trial => { status := .trial }
  | .active => { status := .active }
  | .pastDue _ => { status := .pastDue }
  | .cancelled => { status := .cancelled }

-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

/-- Runs one command: the next state and what the command returned. -/
def step (setup : Setup) (state : State) : Command → State × Result
  | .cancel => (onCancel setup state, .cancel)
  | .checkAccess args =>
    let next := onCheckAccess setup state args
    (next.1, .checkAccess next.2)
  | .paymentFailed args => (onPaymentFailed setup state args, .paymentFailed)
  | .paymentSucceeded => (onPaymentSucceeded setup state, .paymentSucceeded)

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
    OracleWire.checkExactKeys "payload.setup" ["graceDays", "trialDays"] setup
    let payload_setup_graceDays ← OracleWire.getObjField "payload.setup" "graceDays" setup
    OracleWire.checkSafeNat "payload.setup.graceDays" (← Lean.fromJson? (α := Nat) payload_setup_graceDays)
    let payload_setup_trialDays ← OracleWire.getObjField "payload.setup" "trialDays" setup
    OracleWire.checkSafeNat "payload.setup.trialDays" (← Lean.fromJson? (α := Nat) payload_setup_trialDays)
    for command in (← OracleWire.getArrElems "payload.commands" (← OracleWire.getObjField "payload" "commands" j)) do
      OracleWire.checkExactKeys "payload.commands[]" ["args", "name"] command
      let args ← OracleWire.getObjField "payload.commands[]" "args" command
      match ← command.getObjValAs? String "name" with
      | "cancel" =>
        OracleWire.checkExactKeys "cancel.args" [] args
      | "checkAccess" =>
        OracleWire.checkExactKeys "checkAccess.args" ["day"] args
        let checkAccess_args_day ← OracleWire.getObjField "checkAccess.args" "day" args
        OracleWire.checkSafeNat "checkAccess.args.day" (← Lean.fromJson? (α := Nat) checkAccess_args_day)
      | "paymentFailed" =>
        OracleWire.checkExactKeys "paymentFailed.args" ["day"] args
        let paymentFailed_args_day ← OracleWire.getObjField "paymentFailed.args" "day" args
        OracleWire.checkSafeNat "paymentFailed.args.day" (← Lean.fromJson? (α := Nat) paymentFailed_args_day)
      | "paymentSucceeded" =>
        OracleWire.checkExactKeys "paymentSucceeded.args" [] args
      | name => throw s!"payload.commands[].name: unknown command '{name}'"
    let input ← Lean.fromJson? (α := SpecInput) j
    let output := _root_.Specs.BillingSubscription.evaluate input
    let encoded := Lean.toJson output
    for (done, step) in output.steps.zip (← OracleWire.getArrElems "result.steps" (← OracleWire.getObjField "result" "steps" encoded)) do
      OracleWire.checkExactKeys "result.steps[]" ["result", "state"] step
      let state ← OracleWire.getObjField "result.steps[]" "state" step
      OracleWire.checkExactKeys "state" ["status"] state
      OracleWire.requireStrField "state" "status" state
      let result ← OracleWire.getObjField "result.steps[]" "result" step
      match done.result with
      | .cancel =>
        OracleWire.checkExactKeys "cancel.result" [] result
      | .checkAccess _ =>
        OracleWire.checkExactKeys "checkAccess.result" ["allowed"] result
      | .paymentFailed =>
        OracleWire.checkExactKeys "paymentFailed.result" [] result
      | .paymentSucceeded =>
        OracleWire.checkExactKeys "paymentSucceeded.result" [] result
    pure encoded

-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: Last day of the trial
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.checkAccess { day := 13 : CheckAccessArgs }, .checkAccess { day := 14 : CheckAccessArgs }] }) = { steps := [{ result := .checkAccess { allowed := true : CheckAccessResult }, state := { status := Status_Enum.«trial» : Observed } }, { result := .checkAccess { allowed := false : CheckAccessResult }, state := { status := Status_Enum.«trial» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- Scenario: Payment after the trial ended
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.checkAccess { day := 20 : CheckAccessArgs }, .paymentSucceeded, .checkAccess { day := 20 : CheckAccessArgs }] }) = { steps := [{ result := .checkAccess { allowed := false : CheckAccessResult }, state := { status := Status_Enum.«trial» : Observed } }, { result := .paymentSucceeded, state := { status := Status_Enum.«active» : Observed } }, { result := .checkAccess { allowed := true : CheckAccessResult }, state := { status := Status_Enum.«active» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- Scenario: Payment during the grace period
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.paymentSucceeded, .paymentFailed { day := 40 : PaymentFailedArgs }, .paymentSucceeded, .checkAccess { day := 48 : CheckAccessArgs }] }) = { steps := [{ result := .paymentSucceeded, state := { status := Status_Enum.«active» : Observed } }, { result := .paymentFailed, state := { status := Status_Enum.«pastDue» : Observed } }, { result := .paymentSucceeded, state := { status := Status_Enum.«active» : Observed } }, { result := .checkAccess { allowed := true : CheckAccessResult }, state := { status := Status_Enum.«active» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- Scenario: Last day of the grace period
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.paymentSucceeded, .paymentFailed { day := 40 : PaymentFailedArgs }, .checkAccess { day := 47 : CheckAccessArgs }, .checkAccess { day := 48 : CheckAccessArgs }] }) = { steps := [{ result := .paymentSucceeded, state := { status := Status_Enum.«active» : Observed } }, { result := .paymentFailed, state := { status := Status_Enum.«pastDue» : Observed } }, { result := .checkAccess { allowed := true : CheckAccessResult }, state := { status := Status_Enum.«pastDue» : Observed } }, { result := .checkAccess { allowed := false : CheckAccessResult }, state := { status := Status_Enum.«pastDue» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- Scenario: A retry fails during the grace period
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.paymentSucceeded, .paymentFailed { day := 40 : PaymentFailedArgs }, .paymentFailed { day := 45 : PaymentFailedArgs }, .checkAccess { day := 48 : CheckAccessArgs }] }) = { steps := [{ result := .paymentSucceeded, state := { status := Status_Enum.«active» : Observed } }, { result := .paymentFailed, state := { status := Status_Enum.«pastDue» : Observed } }, { result := .paymentFailed, state := { status := Status_Enum.«pastDue» : Observed } }, { result := .checkAccess { allowed := false : CheckAccessResult }, state := { status := Status_Enum.«pastDue» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- Scenario: The first payment fails during the trial
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.paymentFailed { day := 10 : PaymentFailedArgs }, .checkAccess { day := 14 : CheckAccessArgs }] }) = { steps := [{ result := .paymentFailed, state := { status := Status_Enum.«trial» : Observed } }, { result := .checkAccess { allowed := false : CheckAccessResult }, state := { status := Status_Enum.«trial» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- Scenario: A payment arrives after the cancellation
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.paymentSucceeded, .cancel, .paymentSucceeded, .checkAccess { day := 5 : CheckAccessArgs }] }) = { steps := [{ result := .paymentSucceeded, state := { status := Status_Enum.«active» : Observed } }, { result := .cancel, state := { status := Status_Enum.«cancelled» : Observed } }, { result := .paymentSucceeded, state := { status := Status_Enum.«cancelled» : Observed } }, { result := .checkAccess { allowed := false : CheckAccessResult }, state := { status := Status_Enum.«cancelled» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- Scenario: Support asks about an earlier day
example : evaluate ({ setup := { graceDays := 7, trialDays := 14 : Setup }, commands := [.paymentSucceeded, .paymentFailed { day := 40 : PaymentFailedArgs }, .checkAccess { day := 48 : CheckAccessArgs }, .checkAccess { day := 47 : CheckAccessArgs }] }) = { steps := [{ result := .paymentSucceeded, state := { status := Status_Enum.«active» : Observed } }, { result := .paymentFailed, state := { status := Status_Enum.«pastDue» : Observed } }, { result := .checkAccess { allowed := false : CheckAccessResult }, state := { status := Status_Enum.«pastDue» : Observed } }, { result := .checkAccess { allowed := true : CheckAccessResult }, state := { status := Status_Enum.«pastDue» : Observed } }] } := by
  first | decide | rfl | decide +kernel | (simp [evaluate, runFrom, step, init, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded, observe]; done)

-- END GENERATED EXAMPLES

-- Rule 1: A trial gives access for its number of days
theorem rule_1_a_trial_gives_access_for_its_number_of_days (setup : Setup) (state : State)
    (_h : Reachable setup state) (args : CheckAccessArgs) (rest : List Command) :
    (evaluate { setup, commands := .checkAccess args :: rest }).steps.head? =
        some { result := .checkAccess { allowed := decide (args.day < setup.trialDays) },
               state := { status := .trial } } ∧
      ((observe setup state).status = .trial →
        (onCheckAccess setup state args).2.allowed = decide (args.day < setup.trialDays)) := by
  constructor
  · simp [evaluate, runFrom, step, init, onCheckAccess, hasAccess, observe]
  · cases state <;> simp [observe, onCheckAccess, hasAccess]

-- Rule 2: A successful payment activates the subscription
theorem rule_2_a_successful_payment_activates_the_subscription (setup : Setup) (state : State)
    (_h : Reachable setup state) (args : CheckAccessArgs) :
    ((observe setup state).status ≠ .cancelled →
        (observe setup (onPaymentSucceeded setup state)).status = .active) ∧
      ((observe setup state).status = .active →
        (onCheckAccess setup state args).2.allowed = true) := by
  cases state <;> simp [observe, onPaymentSucceeded, onCheckAccess, hasAccess]

-- Rule 3: A failed payment starts the grace period
theorem rule_3_a_failed_payment_starts_the_grace_period (setup : Setup) (state : State)
    (_h : Reachable setup state) (failure : PaymentFailedArgs) (args : CheckAccessArgs)
    (active : (observe setup state).status = .active) :
    (observe setup (onPaymentFailed setup state failure)).status = .pastDue ∧
      (onCheckAccess setup (onPaymentFailed setup state failure) args).2.allowed =
        decide (args.day ≤ failure.day + setup.graceDays) := by
  cases state <;> simp_all [observe, onPaymentFailed, onCheckAccess, hasAccess]

-- Rule 4: Only an active subscription can start a grace period
theorem rule_4_only_an_active_subscription_can_start_a_grace_period (setup : Setup)
    (state : State) (_h : Reachable setup state) (failure : PaymentFailedArgs)
    (rest : List Command)
    (waiting : (observe setup state).status = .pastDue ∨ (observe setup state).status = .trial) :
    observe setup (onPaymentFailed setup state failure) = observe setup state ∧
      runFrom setup (onPaymentFailed setup state failure) rest = runFrom setup state rest := by
  cases state <;> simp_all [observe, onPaymentFailed]

/-- Every command leaves a cancelled subscription as it is, and none gives access. -/
private theorem cancelled_stays_cancelled (setup : Setup) (commands : List Command) :
    ∀ done ∈ runFrom setup .cancelled commands,
      done.state.status = .cancelled ∧ done.result ≠ .checkAccess { allowed := true } := by
  induction commands with
  | nil => simp [runFrom]
  | cons command rest ih =>
    cases command <;>
      simp_all [runFrom, step, onCancel, onCheckAccess, onPaymentFailed, onPaymentSucceeded,
        hasAccess, observe]

-- Rule 5: Cancellation is final
theorem rule_5_cancellation_is_final (setup : Setup) (state : State)
    (_h : Reachable setup state) (rest : List Command) :
    (observe setup (onCancel setup state)).status = .cancelled ∧
      ∀ done ∈ runFrom setup (onCancel setup state) rest,
        done.state.status = .cancelled ∧ done.result ≠ .checkAccess { allowed := true } :=
  ⟨rfl, cancelled_stays_cancelled setup rest⟩

-- Rule 6: An access check changes nothing
theorem rule_6_an_access_check_changes_nothing (setup : Setup) (state : State)
    (_h : Reachable setup state) (args : CheckAccessArgs) (rest : List Command) :
    observe setup (onCheckAccess setup state args).1 = observe setup state ∧
      runFrom setup (onCheckAccess setup state args).1 rest = runFrom setup state rest := by
  simp [onCheckAccess]

end Specs.BillingSubscription
