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

