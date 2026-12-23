/-! Shared by the audit and `prove`. -/

open Lean

/-- Whether a proposition holds by its form alone: `True`, `x = x`, or a conclusion that repeats a
hypothesis. `hyps` are the hypotheses in scope, each with the binder depth it was stated at. -/
partial def isTrivial (type : Expr) (hyps : List (Expr × Nat) := []) (depth := 0) : Bool :=
  let type := type.consumeMData.headBeta
  if hyps.any fun (hyp, at_) => hyp.liftLooseBVars 0 (depth - at_) == type then true else
  match type with
  | .forallE _ domain body _ => isTrivial body ((domain.consumeMData, depth) :: hyps) (depth + 1)
  | .letE _ _ value body _ => isTrivial (body.instantiate1 value) hyps depth
  | .const ``True _ => true
  | _ =>
    let same (lhs rhs : Expr) := lhs.consumeMData == rhs.consumeMData
    match type.getAppFnArgs with
    | (``Eq, #[_, lhs, rhs]) | (``Iff, #[lhs, rhs]) | (``HEq, #[_, lhs, _, rhs])
    | (``LE.le, #[_, _, lhs, rhs]) | (``GE.ge, #[_, _, lhs, rhs]) =>
      same lhs rhs || match lhs.consumeMData.getAppFnArgs, rhs.consumeMData with
        | (``BEq.beq, #[_, _, lhs, rhs]), .const ``Bool.true _ => same lhs rhs
        | _, _ => false
    | (``And, #[lhs, rhs]) => isTrivial lhs hyps depth && isTrivial rhs hyps depth
    | (``Or, #[lhs, rhs]) => isTrivial lhs hyps depth || isTrivial rhs hyps depth
    | (``Not, #[.const ``False _]) => true
    | _ => false
