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
