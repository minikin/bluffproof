theorem rule_1_the_account_locks_when_the_limit_is_reached (setup : Setup) (state : State)
    (_h : Reachable setup state) (args : LoginArgs) (full : setup.limit ≤ count state args.user) :
    (onLogin setup state args).2.allowed = false := by
  simp [onLogin, full]

private theorem fail_run (setup : Setup) (user : String) : ∀ (n : Nat) (state : State) (rest : List Command), ∃ last : State,
    min setup.limit (count state user + n) ≤ count last user ∧
    runFrom setup state (List.replicate n (.login { user, correct := false }) ++ rest) =
      runFrom setup state (List.replicate n (.login { user, correct := false })) ++ runFrom setup last rest := by
  intro n; induction n with
  | zero => intro s rest; exact ⟨s, by omega, by simp [runFrom]⟩
  | succ n ih =>
    intro s rest
    obtain ⟨l, c, e⟩ := ih (step setup s (.login { user, correct := false })).1 rest
    refine ⟨l, ?_, by simp only [List.replicate_succ, List.cons_append, runFrom, e]⟩
    simp only [step, onLogin] at c
    split at c
    · simp_all; omega
    · simp [setCount, count] at c ⊢; simp [count] at *; omega

theorem the_right_password_does_not_help_after_the_limit (setup : Setup) (user : String) (n : Nat) (_enough : setup.limit ≤ n) :
    ((evaluate { setup, commands := List.replicate n (.login { user, correct := false }) ++ [.login { user, correct := true }] }).steps.getLast?).map (·.result) =
      some (.login { allowed := false }) := by
  obtain ⟨l, c, e⟩ := fail_run setup user n (init setup) [.login { user, correct := true }]
  have full : setup.limit ≤ count l user := by omega
  simp only [evaluate, e]
  simp [runFrom, step, onLogin, full]
