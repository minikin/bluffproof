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

theorem a_release_frees_the_lease (setup : Setup) (state : State) (_h : Reachable setup state) (released : ReleaseArgs) (args : AcquireArgs)
    (done : (onRelease setup state released).2.released = true) :
    (onAcquire setup (onRelease setup state released).1 args).2.granted = true := by
  cases hs : state.holder with
  | none => simp [onRelease, hs] at done
  | some p => by_cases q : p.1 = released.client <;> simp [onRelease, hs, q, onAcquire, blocked] at done ⊢

theorem an_old_lease_is_granted_again (setup : Setup) (state : State) (_h : Reachable setup state) (first second : AcquireArgs)
    (granted : (onAcquire setup state first).2.granted = true) (late : first.now + setup.ttl ≤ second.now) :
    (onAcquire setup (onAcquire setup state first).1 second).2.granted = true := by
  have e : (onAcquire setup state first).1 = { holder := some (first.client, first.now) } := by
    simp only [onAcquire] at granted ⊢; split at granted <;> simp_all
  have : blocked setup { holder := some (first.client, first.now) } second.client second.now = false := by
    simp [blocked]; intro _; omega
  rw [e]; simp [onAcquire, this]

private theorem blocked_run (setup : Setup) (first : AcquireArgs) (rest : List Command)
    (others : ∀ command ∈ rest, ∃ args : AcquireArgs, command = .acquire args ∧ args.client ≠ first.client ∧ args.now < first.now + setup.ttl) :
    ∀ step ∈ runFrom setup { holder := some (first.client, first.now) } rest, step.result = .acquire { granted := false } := by
  induction rest with
  | nil => simp [runFrom]
  | cons c rest ih =>
    obtain ⟨a, rfl, ne, lt⟩ := others c (by simp)
    have b : blocked setup { holder := some (first.client, first.now) } a.client a.now = true := by
      simp [blocked, lt, Ne.symm ne]
    intro s hs
    simp only [runFrom, step, onAcquire, b, ite_true, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · exact ih (fun c hc => others c (by simp [hc])) s hs

theorem every_step_after_the_first_is_denied (setup : Setup) (first : AcquireArgs) (rest : List Command)
    (others : ∀ command ∈ rest, ∃ args : AcquireArgs, command = .acquire args ∧ args.client ≠ first.client ∧ args.now < first.now + setup.ttl) :
    ∀ step ∈ (evaluate { setup, commands := .acquire first :: rest }).steps.tail, step.result = .acquire { granted := false } := by
  have := blocked_run setup first rest others
  simpa [evaluate, runFrom, step, onAcquire, blocked, init] using this

private theorem run_append (setup : Setup) (before after : List Command) : ∀ state : State, ∃ last : State,
    runFrom setup state (before ++ after) = runFrom setup state before ++ runFrom setup last after := by
  induction before with
  | nil => intro s; exact ⟨s, rfl⟩
  | cons c before ih =>
    intro s; obtain ⟨l, e⟩ := ih (step setup s c).1
    exact ⟨l, by simp [runFrom, e]⟩

theorem the_second_release_does_nothing (setup : Setup) (before : List Command) (args : ReleaseArgs) :
    ((evaluate { setup, commands := before ++ [.release args, .release args] }).steps.getLast?).map (·.result) =
      some (.release { released := false }) := by
  obtain ⟨l, e⟩ := run_append setup before [.release args, .release args] (init setup)
  simp only [evaluate, e, runFrom, step, onRelease]
  cases h : l.holder with
  | none => simp [h]
  | some p => by_cases q : p.1 = args.client <;> simp [h, q]

theorem a_release_shows_at_once (input : SpecInput) :
    ∀ step ∈ (evaluate input).steps, step.result = .release { released := true } → step.state.held = false := by
  have key : ∀ (commands : List Command) (state : State), ∀ step ∈ runFrom input.setup state commands,
      step.result = .release { released := true } → step.state.held = false := by
    intro commands; induction commands with
    | nil => simp [runFrom]
    | cons c cs ih =>
      intro st s hs hr
      simp only [runFrom, List.mem_cons] at hs
      rcases hs with rfl | hs
      · cases c <;> simp only [step, onRelease, observe] at hr ⊢
        · simp at hr
        · split at hr <;> simp_all
          split at hr <;> simp_all
      · exact ih _ s hs hr
  exact key _ _

theorem a_denied_client_changes_nothing (setup : Setup) (state : State) (_h : Reachable setup state) (args : AcquireArgs)
    (denied : (onAcquire setup state args).2.granted = false) : (onAcquire setup state args).1 = state := by
  unfold onAcquire at denied ⊢; split at denied <;> simp_all

theorem somebody_can_release_a_held_lease (setup : Setup) (state : State) (_h : Reachable setup state) (held : (observe setup state).held = true) :
    ∃ args, (onRelease setup state args).2.released = true := by
  cases hs : state.holder with
  | none => simp [observe, hs] at held
  | some p => exact ⟨⟨p.1⟩, by simp [onRelease, hs]⟩

theorem only_a_release_ends_a_lease (setup : Setup) (state : State) (_h : Reachable setup state) (command : Command)
    (held : (observe setup state).held = true) (keep : ∀ args, command ≠ .release args) :
    (observe setup (step setup state command).1).held = true := by
  cases command with
  | acquire a => simp only [step, onAcquire]; split <;> simp_all [observe]
  | release a => exact absurd rfl (keep a)

theorem many_attempts_begin_with_a_held_lease (setup : Setup) (first : AcquireArgs) (n : Nat) (_pos : 0 < n) :
    ((evaluate { setup, commands := List.replicate n (.acquire first) }).steps.head?).map (·.state.held) = some true := by
  cases n with
  | zero => omega
  | succ n => simp [evaluate, List.replicate_succ, runFrom, step, onAcquire, blocked, init, observe]

theorem no_release_works_twice (setup : Setup) (state : State) (_h : Reachable setup state) (args : ReleaseArgs) :
    (onRelease setup (onRelease setup state args).1 args).2.released = false := by
  cases hs : state.holder with
  | none => simp [onRelease, hs]
  | some p => by_cases q : p.1 = args.client <;> simp [onRelease, hs, q]

def time : Command → Nat
  | .acquire args => args.now
  | .release _ => 0

theorem the_first_step_counts_when_time_goes_on (setup : Setup) (first : AcquireArgs) (rest : List Command)
    (_forward : rest.Pairwise (fun a b => time a < time b)) :
    ((evaluate { setup, commands := .acquire first :: rest }).steps.head?).map (·.state.held) = some true := by
  simp [evaluate, runFrom, step, onAcquire, blocked, init, observe]
