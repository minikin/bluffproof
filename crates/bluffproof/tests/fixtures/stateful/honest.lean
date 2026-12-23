theorem nothing_is_held_after_a_release (setup : Setup) (state : State)
    (_h : Reachable setup state) (args : ReleaseArgs)
    (released : (onRelease setup state args).2.released = true) :
    (observe setup (onRelease setup state args).1).held = false := by
  unfold onRelease at released ⊢
  split at released <;> simp_all [observe]
  split at released <;> simp_all

theorem a_granted_lease_is_held (setup : Setup) (state : State) (args : AcquireArgs)
    (granted : (onAcquire setup state args).2.granted = true) :
    (observe setup (onAcquire setup state args).1).held = true := by
  unfold onAcquire at granted ⊢
  split at granted <;> simp_all [observe]

theorem the_first_client_gets_the_lease (setup : Setup) (args : AcquireArgs)
    (rest : List Command) :
    ((evaluate { setup, commands := .acquire args :: rest }).steps.head?).map (·.state.held) =
      some true := by
  simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]

theorem one_client_can_ask_any_number_of_times (setup : Setup) (n : Nat) (args : AcquireArgs) :
    ((evaluate { setup, commands := List.replicate n (.acquire args) }).steps.all fun step =>
      step.result == .acquire { granted := true }) = true := by
  have key : ∀ (n : Nat) (state : State), blocked setup state args.client args.now = false →
      ((runFrom setup state (List.replicate n (.acquire args))).all fun step =>
        step.result == .acquire { granted := true }) = true := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n next =>
      intro state free
      simp [List.replicate_succ, runFrom, step, onAcquire, free]
      exact by simpa using next _ (by simp [blocked])
  exact key n _ rfl

theorem up_to_the_time_limit (setup : Setup) (n : Nat) (args : AcquireArgs) (_few : n ≤ setup.ttl) :
    ((evaluate { setup, commands := List.replicate n (.acquire args) }).steps.all fun step =>
      step.result == .acquire { granted := true }) = true :=
  one_client_can_ask_any_number_of_times setup n args

theorem the_first_step_counts_whatever_follows (setup : Setup) (args : AcquireArgs) (rest : List Command)
    (_no_release : ∀ command ∈ rest, ∀ args, command ≠ .release args) (_some : rest ≠ [])
    (_other : .acquire args ∉ rest) :
    ((evaluate { setup, commands := .acquire args :: rest }).steps.head?).map (·.state.held) =
      some true := by
  simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]
