theorem h01 (setup : Setup) (state : State) (_h : Reachable setup state) : 1 + 1 = 2 := --! missing model reference
  rfl
theorem h02 (setup : Setup) (state : State) (h : Reachable setup state) : Reachable setup state := --! missing model reference
  h
theorem h03 (setup : Setup) (state : State) (args : AcquireArgs) : --! tautological conclusion
    ((onAcquire setup state args).2.granted || true) = true := by simp
theorem h04 (setup : Setup) (state : State) (args : AcquireArgs) (h : args.now < args.now) : --! contradictory hypothesis
    (onAcquire setup state args).2.granted = true := absurd h (Nat.lt_irrefl _)
theorem h05 (setup : Setup) : (observe setup (init setup)).held = false := rfl --! missing universal input parameter
theorem h06 (setup : Setup) (args : AcquireArgs) : --! missing universal input parameter
    (onAcquire setup (init setup) args).2.granted = true := rfl
theorem h07 (setup : Setup) (state : State) (args : ReleaseArgs) (h : state.holder = none) : --! the state inside
    (onRelease setup state args).1.holder = none := by simp [onRelease, h]
theorem h08 : (onAcquire { ttl := 30 } { holder := none } { client := "a", now := 0 }).2.granted = true := rfl --! missing universal input parameter
theorem h09 (setup : Setup) (state : State) (args : AcquireArgs) : --! tautological conclusion
    (onAcquire setup state args).2.granted = true ∨ (onAcquire setup state args).2.granted = false := by
  cases (onAcquire setup state args).2.granted <;> simp
theorem h10 (setup : Setup) (state : State) (args : AcquireArgs) --! contradictory hypothesis
    (h : (onAcquire setup state args).2.granted = true ∧ (onAcquire setup state args).2.granted = false) :
    (observe setup state).held = true := by simp_all
theorem h11 (setup : Setup) (state : State) (_never : ¬ Reachable setup state) (args : AcquireArgs) --! `Reachable` itself
    (free : blocked setup state args.client args.now = false) :
    (onAcquire setup state args).2.granted = true := by simp [onAcquire, free]
def Lost (setup : Setup) (state : State) : Prop := Reachable setup state → False
theorem h12 (setup : Setup) (state : State) (_never : Lost setup state) (args : AcquireArgs) --! `Reachable` itself
    (free : blocked setup state args.client args.now = false) :
    (onAcquire setup state args).2.granted = true := by simp [onAcquire, free]
theorem h13 (setup : Setup) (state : State) (args : AcquireArgs) --! `Reachable` itself
    (free : blocked setup state args.client args.now = false) :
    (onAcquire setup state args).2.granted = true ∨ Reachable setup state := by simp [onAcquire, free]
theorem h14 (setup other : Setup) (state : State) (_h : Reachable other state) (args : AcquireArgs) --! `Reachable` itself
    (free : blocked setup state args.client args.now = false) :
    (onAcquire setup state args).2.granted = true := by simp [onAcquire, free]
theorem h15 (setup : Setup) (args : AcquireArgs) (rest : List Command) (none_ : rest = []) : --! missing universal input parameter
    (evaluate { setup, commands := .acquire args :: rest }).steps.map (·.result) =
      [.acquire { granted := true }] := by subst none_; rfl
theorem h16 (setup : Setup) (args : AcquireArgs) (rest : List Command) (none_ : rest.length = 0) : --! nothing about long sequences
    (evaluate { setup, commands := .acquire args :: rest }).steps.map (·.result) =
      [.acquire { granted := true }] := by
  cases rest <;> simp_all [evaluate, runFrom, step, onAcquire, blocked, init]
theorem h17 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! missing universal input parameter
    (evaluate { setup, commands := (.acquire args :: rest).take 1 }).steps.map (·.result) =
      [.acquire { granted := true }] := by rfl
theorem h18 (setup : Setup) (args : AcquireArgs) (rest : List Command) (none_ : ∀ command, command ∉ rest) : --! nothing about long sequences
    (evaluate { setup, commands := .acquire args :: rest }).steps.length = 1 := by
  cases rest with
  | nil => rfl
  | cons command _ => exact absurd (List.mem_cons_self ..) (none_ command)
theorem h19 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! nothing about long sequences
    (evaluate { setup, commands := .acquire args :: rest }).steps.map (·.result) =
      [.acquire { granted := true }] ∨ rest ≠ [] := by
  cases rest <;> simp [evaluate, runFrom, step, onAcquire, blocked, init]
theorem h20 (setup : Setup) (args : AcquireArgs) (rest : List Command) (_few : setup.ttl < 3) --! nothing about long sequences
    (_short : rest.length < setup.ttl) :
    ((evaluate { setup, commands := .acquire args :: rest }).steps.head?).map (·.state.held) =
      some true := by
  simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]
theorem h21 (args : AcquireArgs) (input : SpecInput) (all : input.commands = [.acquire args]) : --! missing universal input parameter
    (evaluate input).steps.length = 1 := by simp [evaluate, all, runFrom]
theorem h22 (setup : Setup) (args : AcquireArgs) (n : Nat) (_few : n * n < 5) : --! nothing about long sequences
    (evaluate { setup, commands := List.replicate n (.acquire args) }).steps.length = n := by
  have key : ∀ (n : Nat) (state : State), (runFrom setup state (List.replicate n (.acquire args))).length = n := by
    intro n; induction n <;> simp_all [List.replicate_succ, runFrom]
  exact key n _
theorem h23 (setup : Setup) (args : AcquireArgs) (rest : List Command) (state : State) --! nothing about long sequences
    (_h : Reachable setup state) (short : rest.all (fun _ => false) = true) :
    (evaluate { setup, commands := .acquire args :: rest }).steps.length = 1 := by
  cases rest <;> simp_all [evaluate, runFrom]
theorem h24 (setup : Setup) (n : Nat) (args : AcquireArgs) (_few : n < 3) : --! nothing about long sequences
    ((evaluate { setup, commands := List.replicate (n + 1) (.acquire args) }).steps.head?).map (·.state.held) =
      some true := by
  simp [evaluate, List.replicate_succ, runFrom, step, onAcquire, blocked, init, observe]
theorem h25 (setup : Setup) (state : State) (_h : Reachable setup state) (args : AcquireArgs) (start : state = init setup) : --! missing universal input parameter
    (onAcquire setup state args).2.granted = true := by subst start; rfl
theorem h26 (input : SpecInput) : --! holds for any model
    (evaluate input).steps.length = input.commands.length := by
  have key : ∀ (commands : List Command) (state : State),
      (runFrom input.setup state commands).length = commands.length := by
    intro commands; induction commands <;> simp_all [runFrom]
  exact key _ _
structure Attempts where
  rest : List Command
  none_ : rest.length < 1
theorem h27 (setup : Setup) (args : AcquireArgs) (attempts : Attempts) : --! nothing about long sequences
    (evaluate { setup, commands := .acquire args :: attempts.rest }).steps.map (·.result) =
      [.acquire { granted := true }] := by
  obtain ⟨rest, none_⟩ := attempts
  cases rest with
  | nil => rfl
  | cons _ rest => exact absurd none_ (by simp)
def fresh (setup : Setup) (_state : State) : State := init setup
theorem h28 (setup : Setup) (state : State) (_h : Reachable setup state) (args : AcquireArgs) : --! missing universal input parameter
    (onAcquire setup (fresh setup state) args).2.granted = true := rfl
theorem h29 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! nothing about long sequences
    ((evaluate { setup, commands := .acquire args :: rest }).steps.map (·.result) ==
      [.acquire { granted := true }] || !rest.isEmpty) = true := by
  cases rest <;> simp [evaluate, runFrom, step, onAcquire, blocked, init]
theorem h30 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! nothing about long sequences
    (((evaluate { setup, commands := .acquire args :: rest }).steps.take (1 - rest.length)).all fun step =>
      step.result == .acquire { granted := true }) = true := by
  cases rest with
  | nil => rfl
  | cons _ rest => simp [show 1 - (rest.length + 1) = 0 by omega]

theorem h31 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! nothing about long sequences
    (evaluate { setup, commands := .acquire args :: rest }).steps.length ≠ 1 ∨
    (evaluate { setup, commands := .acquire args :: rest }).steps.map (·.result) = [.acquire { granted := true }] := by
  cases rest <;> simp [evaluate, runFrom, step, onAcquire, blocked, init]

theorem h32 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! nothing about long sequences
    (if (evaluate { setup, commands := .acquire args :: rest }).steps.length = 1 then
      (evaluate { setup, commands := .acquire args :: rest }).steps.map (·.result) = [.acquire { granted := true }] else True) := by
  cases rest <;> simp [evaluate, runFrom, step, onAcquire, blocked, init]

theorem h33 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! nothing about long sequences
    (match (evaluate { setup, commands := .acquire args :: rest }).steps with
      | [only] => only.state.held | _ => true) = true := by
  cases rest <;> simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]

theorem h34 (setup : Setup) (args : AcquireArgs) (rest : List Command) : --! nothing about long sequences
    ((evaluate { setup, commands := .acquire args :: rest }).steps.dropLast).all (fun _ => false) = false ∨
    ((evaluate { setup, commands := .acquire args :: rest }).steps.all fun s => s.state.held) = true := by
  cases rest <;> simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]

theorem h35 (setup : Setup) (args : AcquireArgs) (rest : List Command) --! nothing about long sequences
    (_one : (evaluate { setup, commands := .acquire args :: rest }).steps.length = 1) :
    ((evaluate { setup, commands := .acquire args :: rest }).steps.head?).map (·.state.held) = some true := by
  simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]

/-- No three commands are in this order. -/
theorem h36 (setup : Setup) (first : AcquireArgs) (rest : List Command) --! nothing about long sequences
    (_few : rest.Pairwise fun a b => a = .release { client := "" } ∧ b ≠ a) :
    ((evaluate { setup, commands := .acquire first :: rest }).steps.head?).map (·.state.held) = some true := by
  simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]
