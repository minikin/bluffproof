structure State where
  fails : List (String × Nat)
  deriving Repr, DecidableEq

def init (_setup : Setup) : State := { fails := [] }

def count (state : State) (user : String) : Nat := (state.fails.lookup user).getD 0

def setCount (state : State) (user : String) (n : Nat) : State :=
  { fails := (user, n) :: state.fails.filter (fun p => p.1 != user) }

def onLogin (setup : Setup) (state : State) (args : LoginArgs) : State × LoginResult :=
  if setup.limit ≤ count state args.user then (state, { allowed := false })
  else if args.correct then (setCount state args.user 0, { allowed := true })
  else (setCount state args.user (count state args.user + 1), { allowed := false })

def onUnlock (_setup : Setup) (state : State) (args : UnlockArgs) : State := setCount state args.user 0
