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
