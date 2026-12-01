import Lean.Data.Json
import Specs.OracleWire

namespace Specs.CidrAcl

open Lean (FromJson Json ToJson)

inductive Action where
  | allow
  | deny
  deriving Repr, DecidableEq, FromJson, ToJson

structure AclRule where
  addr : Nat
  prefixLen : Nat
  action : Action
  deriving Repr, DecidableEq, FromJson, ToJson

structure NormalizedRule where
  network : Nat
  broadcast : Nat
  prefixLen : Nat
  action : Action
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  rules : List AclRule
  packetIp : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  decision : Action
  matchedIndex : Option Nat
  normalized : List NormalizedRule
  deriving Repr, DecidableEq, FromJson, ToJson

def maxIpv4 : Nat := 4294967295

def blockSize (p : Nat) : Nat := 2 ^ (32 - p)

def networkAddr (addr p : Nat) : Nat :=
  addr - addr % blockSize p

def broadcastAddr (addr p : Nat) : Nat :=
  networkAddr addr p + blockSize p - 1

def matchesRule (ip : Nat) (r : AclRule) : Bool :=
  networkAddr r.addr r.prefixLen ≤ ip && ip ≤ broadcastAddr r.addr r.prefixLen

def firstMatch (idx : Nat) (ip : Nat) : List AclRule → Option (Nat × Action)
  | [] => none
  | r :: rest =>
      if matchesRule ip r then
        some (idx, r.action)
      else
        firstMatch (idx + 1) ip rest

def normalizeRule (r : AclRule) : NormalizedRule :=
  { network := networkAddr r.addr r.prefixLen
    broadcast := broadcastAddr r.addr r.prefixLen
    prefixLen := r.prefixLen
    action := r.action }

def evaluate (input : SpecInput) : SpecOutput :=
  let (decision, matchedIndex) :=
    match firstMatch 0 input.packetIp input.rules with
    | some (idx, act) => (act, some idx)
    | none => (Action.deny, none)
  { decision := decision
    matchedIndex := matchedIndex
    normalized := input.rules.map normalizeRule }

private def validateRuleJson (idx : Nat) (ruleJson : Json) : Except String Unit := do
  let ctx := s!"payload.rules[{idx}]"
  OracleWire.checkExactKeys ctx ["addr", "prefixLen", "action"] ruleJson
  OracleWire.requireStrField ctx "action" ruleJson

private def validateRulesJson (idx : Nat) : List Json → Except String Unit
  | [] => pure ()
  | rj :: rest => do
      validateRuleJson idx rj
      validateRulesJson (idx + 1) rest

private def validateRuleBounds (idx : Nat) (r : AclRule) : Except String Unit := do
  let ctx := s!"payload.rules[{idx}]"
  OracleWire.checkSafeNat s!"{ctx}.addr" r.addr
  OracleWire.checkSafeNat s!"{ctx}.prefixLen" r.prefixLen
  if r.addr > maxIpv4 then
    throw s!"{ctx}.addr exceeds maxIpv4 ({maxIpv4})"
  if r.prefixLen > 32 then
    throw s!"{ctx}.prefixLen exceeds 32"

private def validateRulesBounds (idx : Nat) : List AclRule → Except String Unit
  | [] => pure ()
  | r :: rest => do
      validateRuleBounds idx r
      validateRulesBounds (idx + 1) rest

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["rules", "packetIp"] j
  let rulesJson ← OracleWire.getObjField "payload" "rules" j
  let ruleElems ← OracleWire.getArrElems "payload.rules" rulesJson
  validateRulesJson 0 ruleElems
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "payload.packetIp" input.packetIp
  if input.packetIp > maxIpv4 then
    throw s!"payload.packetIp exceeds maxIpv4 ({maxIpv4})"
  validateRulesBounds 0 input.rules
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { rules :=
          [ { addr := 167837696, prefixLen := 16, action := Action.allow }
          , { addr := 167772160, prefixLen := 24, action := Action.deny }
          , { addr := 167772160, prefixLen := 8, action := Action.allow }
          ]
        packetIp := 167772202 } =
      { decision := Action.deny
        matchedIndex := some 1
        normalized :=
          [ { network := 167837696, broadcast := 167903231, prefixLen := 16, action := Action.allow }
          , { network := 167772160, broadcast := 167772415, prefixLen := 24, action := Action.deny }
          , { network := 167772160, broadcast := 184549375, prefixLen := 8, action := Action.allow }
          ] } := by
  decide

example :
    evaluate { rules := [], packetIp := 167772161 } =
      { decision := Action.deny, matchedIndex := none, normalized := [] } := by
  decide

example :
    evaluate
      { rules := [{ addr := 3232235876, prefixLen := 24, action := Action.allow }]
        packetIp := 3232235777 } =
      { decision := Action.allow
        matchedIndex := some 0
        normalized :=
          [{ network := 3232235776, broadcast := 3232236031, prefixLen := 24, action := Action.allow }] } := by
  decide

theorem empty_acl_denies (ip : Nat) :
    evaluate { rules := [], packetIp := ip } =
      { decision := Action.deny, matchedIndex := none, normalized := [] } := by
  rfl

theorem network_le_broadcast (addr p : Nat) :
    networkAddr addr p ≤ broadcastAddr addr p := by
  unfold broadcastAddr blockSize
  have hPos : 1 ≤ 2 ^ (32 - p) := Nat.one_le_pow _ 2 (by decide)
  omega

theorem prefix32_exact_match (ip addr : Nat) (act : Action) :
    matchesRule ip { addr := addr, prefixLen := 32, action := act } = true ↔ ip = addr := by
  unfold matchesRule broadcastAddr networkAddr blockSize
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.sub_zero, Nat.add_sub_cancel]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem prefix0_matches_all (ip addr : Nat) (act : Action)
    (hIp : ip ≤ maxIpv4) (hAddr : addr ≤ maxIpv4) :
    matchesRule ip { addr := addr, prefixLen := 0, action := act } = true := by
  unfold matchesRule broadcastAddr networkAddr blockSize maxIpv4 at *
  have hMod : addr % 2 ^ (32 - 0) = addr := Nat.mod_eq_of_lt (by omega)
  rw [hMod]
  simp only [Nat.sub_self, Nat.sub_zero]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

end Specs.CidrAcl
