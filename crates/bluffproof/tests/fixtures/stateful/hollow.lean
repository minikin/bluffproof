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
