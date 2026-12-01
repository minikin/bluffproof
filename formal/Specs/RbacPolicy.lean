import Lean.Data.Json
import Specs.OracleWire

namespace Specs.RbacPolicy

open Lean (FromJson Json ToJson)

inductive Effect where
  | allow
  | deny
  deriving Repr, DecidableEq, FromJson, ToJson

structure PolicyRule where
  effect : Effect
  action : String
  resource : String
  deriving Repr, DecidableEq, FromJson, ToJson

structure AccessQuery where
  action : String
  resource : String
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  rules : List PolicyRule
  query : AccessQuery
  deriving Repr, DecidableEq, FromJson, ToJson

inductive DecisionReason where
  | explicitAllow
  | explicitDeny
  | defaultDeny
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  decision : Effect
  allowed : Bool
  reason : DecisionReason
  matchedAllowCount : Nat
  matchedDenyCount : Nat
  matchedRuleIndices : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def initWildcardDp : List Char → List Bool
  | [] => [true]
  | p :: ps =>
      let tail := initWildcardDp ps
      (p == '*' && tail.headD false) :: tail

def stepWildcardDp (c : Char) : List Char → List Bool → List Bool
  | [], _ => [false]
  | '*' :: ps, prevHead :: prevTail =>
      let tail := stepWildcardDp c ps prevTail
      (tail.headD false || prevHead) :: tail
  | p :: ps, _ :: prevTail =>
      let tail := stepWildcardDp c ps prevTail
      (p == c && prevTail.headD false) :: tail
  | _ :: _, [] => []

def runWildcardDp (pat : List Char) : List Char → List Bool
  | [] => initWildcardDp pat
  | c :: cs => stepWildcardDp c pat (runWildcardDp pat cs)

def matchWildcard (pat text : String) : Bool :=
  (runWildcardDp pat.toList text.toList).headD false

def ruleMatches (q : AccessQuery) (r : PolicyRule) : Bool :=
  matchWildcard r.action q.action && matchWildcard r.resource q.resource

def collectMatchesGo (q : AccessQuery) (idx : Nat) :
    List PolicyRule → Nat × Nat × List Nat
  | [] => (0, 0, [])
  | r :: rs =>
      let (allows, denies, idxs) := collectMatchesGo q (idx + 1) rs
      if ruleMatches q r then
        match r.effect with
        | Effect.allow => (allows + 1, denies, idx :: idxs)
        | Effect.deny => (allows, denies + 1, idx :: idxs)
      else
        (allows, denies, idxs)

def evaluate (input : SpecInput) : SpecOutput :=
  let (allows, denies, idxs) := collectMatchesGo input.query 0 input.rules
  if 0 < denies then
    { decision := Effect.deny
      allowed := false
      reason := DecisionReason.explicitDeny
      matchedAllowCount := allows
      matchedDenyCount := denies
      matchedRuleIndices := idxs }
  else if 0 < allows then
    { decision := Effect.allow
      allowed := true
      reason := DecisionReason.explicitAllow
      matchedAllowCount := allows
      matchedDenyCount := denies
      matchedRuleIndices := idxs }
  else
    { decision := Effect.deny
      allowed := false
      reason := DecisionReason.defaultDeny
      matchedAllowCount := allows
      matchedDenyCount := denies
      matchedRuleIndices := idxs }

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["rules", "query"] j
  let rulesJson ← OracleWire.getObjField "payload" "rules" j
  let ruleElems ← OracleWire.getArrElems "rules" rulesJson
  OracleWire.checkSafeNat "rules.length" ruleElems.length
  for (item, idx) in ruleElems.zipIdx do
    let ctx := s!"rules[{idx}]"
    OracleWire.checkExactKeys ctx ["effect", "action", "resource"] item
    OracleWire.requireStrField ctx "effect" item
    let effJson ← OracleWire.getObjField ctx "effect" item
    let _ ← Lean.fromJson? (α := Effect) effJson
    let _ ← (← OracleWire.getObjField ctx "action" item).getStr?
    let _ ← (← OracleWire.getObjField ctx "resource" item).getStr?
  let queryJson ← OracleWire.getObjField "payload" "query" j
  OracleWire.checkExactKeys "query" ["action", "resource"] queryJson
  let _ ← (← OracleWire.getObjField "query" "action" queryJson).getStr?
  let _ ← (← OracleWire.getObjField "query" "resource" queryJson).getStr?
  let input ← Lean.fromJson? (α := SpecInput) j
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { rules :=
          [ { effect := Effect.allow, action := "s3:*", resource := "arn:aws:s3:::bucket/*" }
          , { effect := Effect.deny, action := "s3:DeleteObject", resource := "arn:aws:s3:::bucket/*" }
          , { effect := Effect.allow, action := "*", resource := "*" } ]
        query := { action := "s3:DeleteObject", resource := "arn:aws:s3:::bucket/secret.txt" } } =
      { decision := Effect.deny
        allowed := false
        reason := DecisionReason.explicitDeny
        matchedAllowCount := 2
        matchedDenyCount := 1
        matchedRuleIndices := [0, 1, 2] } := by
  decide

example :
    evaluate
      { rules :=
          [ { effect := Effect.deny, action := "s3:Put*", resource := "arn:aws:s3:::bucket/*" }
          , { effect := Effect.allow, action := "s3:Get*", resource := "arn:aws:s3:::bucket/logs/*.json" } ]
        query := { action := "s3:GetObject", resource := "arn:aws:s3:::bucket/logs/app.json" } } =
      { decision := Effect.allow
        allowed := true
        reason := DecisionReason.explicitAllow
        matchedAllowCount := 1
        matchedDenyCount := 0
        matchedRuleIndices := [1] } := by
  decide

example :
    evaluate
      { rules :=
          [ { effect := Effect.allow, action := "ec2:*", resource := "prod/*" }
          , { effect := Effect.allow, action := "s3:GetObject", resource := "dev/*" } ]
        query := { action := "ec2:StartInstances", resource := "staging/vm-1" } } =
      { decision := Effect.deny
        allowed := false
        reason := DecisionReason.defaultDeny
        matchedAllowCount := 0
        matchedDenyCount := 0
        matchedRuleIndices := [] } := by
  decide

example :
    evaluate
      { rules := []
        query := { action := "iam:ListUsers", resource := "*" } } =
      { decision := Effect.deny
        allowed := false
        reason := DecisionReason.defaultDeny
        matchedAllowCount := 0
        matchedDenyCount := 0
        matchedRuleIndices := [] } := by
  decide

private theorem runWildcardDp_star (cs : List Char) :
    (runWildcardDp ['*'] cs).headD false = true ∧
      ∃ tail, runWildcardDp ['*'] cs = true :: tail := by
  induction cs with
  | nil =>
      refine ⟨rfl, [true], rfl⟩
  | cons c cs ih =>
      rcases ih with ⟨_, tail, htail⟩
      cases tail with
      | nil =>
          simp only [runWildcardDp, htail, stepWildcardDp]
          refine ⟨rfl, [false], rfl⟩
      | cons t ts =>
          simp only [runWildcardDp, htail, stepWildcardDp]
          refine ⟨rfl, [false], rfl⟩

private theorem collectMatchesGo_denies_pos_iff (q : AccessQuery) (idx : Nat)
    (rules : List PolicyRule) :
    0 < (collectMatchesGo q idx rules).2.1 ↔
      ∃ r ∈ rules, ruleMatches q r = true ∧ r.effect = Effect.deny := by
  induction rules generalizing idx with
  | nil =>
      simp [collectMatchesGo]
  | cons r rs ih =>
      simp only [collectMatchesGo, List.mem_cons]
      by_cases hm : ruleMatches q r = true
      · cases heff : r.effect
        · simp only [hm, ite_true]
          rw [ih (idx + 1)]
          constructor
          · rintro ⟨w, hw, hwm, hwe⟩
            exact ⟨w, Or.inr hw, hwm, hwe⟩
          · rintro ⟨w, rfl | hw, hwm, hwe⟩
            · simp [heff] at hwe
            · exact ⟨w, hw, hwm, hwe⟩
        · simp only [hm, ite_true]
          constructor
          · intro _
            exact ⟨r, Or.inl rfl, hm, heff⟩
          · intro _
            omega
      · have hmf : ruleMatches q r = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ite_false]
        rw [ih (idx + 1)]
        constructor
        · rintro ⟨w, hw, hwm, hwe⟩
          exact ⟨w, Or.inr hw, hwm, hwe⟩
        · rintro ⟨w, rfl | hw, hwm, hwe⟩
          · simp [hmf] at hwm
          · exact ⟨w, hw, hwm, hwe⟩

private theorem collectMatchesGo_allows_pos_iff (q : AccessQuery) (idx : Nat)
    (rules : List PolicyRule) :
    0 < (collectMatchesGo q idx rules).1 ↔
      ∃ r ∈ rules, ruleMatches q r = true ∧ r.effect = Effect.allow := by
  induction rules generalizing idx with
  | nil =>
      simp [collectMatchesGo]
  | cons r rs ih =>
      simp only [collectMatchesGo, List.mem_cons]
      by_cases hm : ruleMatches q r = true
      · cases heff : r.effect
        · simp only [hm, ite_true]
          constructor
          · intro _
            exact ⟨r, Or.inl rfl, hm, heff⟩
          · intro _
            omega
        · simp only [hm, ite_true]
          rw [ih (idx + 1)]
          constructor
          · rintro ⟨w, hw, hwm, hwe⟩
            exact ⟨w, Or.inr hw, hwm, hwe⟩
          · rintro ⟨w, rfl | hw, hwm, hwe⟩
            · simp [heff] at hwe
            · exact ⟨w, hw, hwm, hwe⟩
      · have hmf : ruleMatches q r = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ite_false]
        rw [ih (idx + 1)]
        constructor
        · rintro ⟨w, hw, hwm, hwe⟩
          exact ⟨w, Or.inr hw, hwm, hwe⟩
        · rintro ⟨w, rfl | hw, hwm, hwe⟩
          · simp [hmf] at hwm
          · exact ⟨w, hw, hwm, hwe⟩

private theorem collectMatchesGo_counts (q : AccessQuery) (idx : Nat)
    (rules : List PolicyRule) :
    (collectMatchesGo q idx rules).1 + (collectMatchesGo q idx rules).2.1 =
        (collectMatchesGo q idx rules).2.2.length ∧
      (collectMatchesGo q idx rules).2.2.length ≤ rules.length ∧
      ∀ k ∈ (collectMatchesGo q idx rules).2.2, idx ≤ k ∧ k < idx + rules.length := by
  induction rules generalizing idx with
  | nil =>
      simp [collectMatchesGo]
  | cons r rs ih =>
      have ih' := ih (idx + 1)
      simp only [collectMatchesGo, List.length_cons]
      cases hrec : collectMatchesGo q (idx + 1) rs with
      | mk a rest =>
          cases rest with
          | mk d idxs =>
              simp only [hrec] at ih'
              rcases ih' with ⟨hsum, hlen, hmem⟩
              by_cases hm : ruleMatches q r = true
              · cases heff : r.effect <;> simp only [hm, ite_true, List.length_cons, List.mem_cons]
                · refine ⟨by omega, by omega, ?_⟩
                  rintro k (rfl | hk)
                  · omega
                  · have hk' := hmem k hk; omega
                · refine ⟨by omega, by omega, ?_⟩
                  rintro k (rfl | hk)
                  · omega
                  · have hk' := hmem k hk; omega
              · have hmf : ruleMatches q r = false := Bool.eq_false_iff.mpr hm
                simp only [hmf, Bool.false_eq_true, ite_false]
                refine ⟨hsum, by omega, ?_⟩
                intro k hk
                have hk' := hmem k hk
                omega

theorem matchWildcard_star (s : String) :
    matchWildcard "*" s = true := by
  unfold matchWildcard
  exact (runWildcardDp_star s.toList).1

theorem evaluate_empty_rules (q : AccessQuery) :
    evaluate { rules := [], query := q } =
      { decision := Effect.deny
        allowed := false
        reason := DecisionReason.defaultDeny
        matchedAllowCount := 0
        matchedDenyCount := 0
        matchedRuleIndices := [] } := by
  rfl

theorem evaluate_explicit_deny_overrides (input : SpecInput)
    (hdeny : ∃ r ∈ input.rules, ruleMatches input.query r = true ∧ r.effect = Effect.deny) :
    (evaluate input).decision = Effect.deny ∧
      (evaluate input).allowed = false ∧
      (evaluate input).reason = DecisionReason.explicitDeny ∧
      0 < (evaluate input).matchedDenyCount := by
  have hpos : 0 < (collectMatchesGo input.query 0 input.rules).2.1 :=
    (collectMatchesGo_denies_pos_iff input.query 0 input.rules).mpr hdeny
  simp [evaluate, hpos]

theorem evaluate_allow_when_no_deny (input : SpecInput)
    (hnodeny : ∀ r ∈ input.rules, ruleMatches input.query r = true → r.effect ≠ Effect.deny)
    (hallow : ∃ r ∈ input.rules, ruleMatches input.query r = true ∧ r.effect = Effect.allow) :
    (evaluate input).decision = Effect.allow ∧
      (evaluate input).allowed = true ∧
      (evaluate input).reason = DecisionReason.explicitAllow ∧
      (evaluate input).matchedDenyCount = 0 ∧
      0 < (evaluate input).matchedAllowCount := by
  have hnod : ¬ 0 < (collectMatchesGo input.query 0 input.rules).2.1 := by
    rw [collectMatchesGo_denies_pos_iff]
    rintro ⟨r, hr, hm, he⟩
    exact hnodeny r hr hm he
  have hall : 0 < (collectMatchesGo input.query 0 input.rules).1 :=
    (collectMatchesGo_allows_pos_iff input.query 0 input.rules).mpr hallow
  have hdz : (collectMatchesGo input.query 0 input.rules).2.1 = 0 := by omega
  simp [evaluate, hall, hdz]

theorem evaluate_default_deny_when_no_match (input : SpecInput)
    (hnone : ∀ r ∈ input.rules, ruleMatches input.query r = false) :
    (evaluate input).decision = Effect.deny ∧
      (evaluate input).allowed = false ∧
      (evaluate input).reason = DecisionReason.defaultDeny ∧
      (evaluate input).matchedAllowCount = 0 ∧
      (evaluate input).matchedDenyCount = 0 := by
  have hnod : ¬ 0 < (collectMatchesGo input.query 0 input.rules).2.1 := by
    rw [collectMatchesGo_denies_pos_iff]
    rintro ⟨r, hr, hm, _⟩
    have := hnone r hr
    simp_all
  have hnoa : ¬ 0 < (collectMatchesGo input.query 0 input.rules).1 := by
    rw [collectMatchesGo_allows_pos_iff]
    rintro ⟨r, hr, hm, _⟩
    have := hnone r hr
    simp_all
  have hdz : (collectMatchesGo input.query 0 input.rules).2.1 = 0 := by omega
  have haz : (collectMatchesGo input.query 0 input.rules).1 = 0 := by omega
  simp [evaluate, hdz, haz]

theorem evaluate_decision_iff_allowed (input : SpecInput) :
    ((evaluate input).decision = Effect.allow ↔ (evaluate input).allowed = true) ∧
      ((evaluate input).reason = DecisionReason.explicitAllow ↔ (evaluate input).allowed = true) := by
  unfold evaluate
  by_cases hd : 0 < (collectMatchesGo input.query 0 input.rules).2.1
  · simp [hd]
  · by_cases ha : 0 < (collectMatchesGo input.query 0 input.rules).1
    · simp [hd, ha]
    · simp [hd, ha]

theorem evaluate_counts_and_indices (input : SpecInput) :
    (evaluate input).matchedAllowCount + (evaluate input).matchedDenyCount =
        (evaluate input).matchedRuleIndices.length ∧
      (evaluate input).matchedRuleIndices.length ≤ input.rules.length ∧
      ∀ idx ∈ (evaluate input).matchedRuleIndices, idx < input.rules.length := by
  have hc := collectMatchesGo_counts input.query 0 input.rules
  unfold evaluate
  by_cases hd : 0 < (collectMatchesGo input.query 0 input.rules).2.1
  · simp only [hd, ite_true]
    refine ⟨hc.1, hc.2.1, ?_⟩
    intro k hk
    have := hc.2.2 k hk
    omega
  · by_cases ha : 0 < (collectMatchesGo input.query 0 input.rules).1
    · simp only [hd, ite_false, ha, ite_true]
      refine ⟨hc.1, hc.2.1, ?_⟩
      intro k hk
      have := hc.2.2 k hk
      omega
    · simp only [hd, ite_false, ha]
      refine ⟨hc.1, hc.2.1, ?_⟩
      intro k hk
      have := hc.2.2 k hk
      omega

theorem evaluate_deny_cons (r : PolicyRule) (rs : List PolicyRule) (q : AccessQuery)
    (hm : ruleMatches q r = true) (heff : r.effect = Effect.deny) :
    (evaluate { rules := r :: rs, query := q }).decision = Effect.deny ∧
      (evaluate { rules := r :: rs, query := q }).allowed = false ∧
      (evaluate { rules := r :: rs, query := q }).reason = DecisionReason.explicitDeny := by
  have h := evaluate_explicit_deny_overrides { rules := r :: rs, query := q }
    ⟨r, List.mem_cons_self, hm, heff⟩
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end Specs.RbacPolicy
