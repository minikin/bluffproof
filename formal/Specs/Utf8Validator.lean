import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Utf8Validator

open Lean (FromJson Json ToJson)

inductive ValidationStatus where
  | valid
  | byteOutOfRange
  | unexpectedContinuation
  | invalidLeadByte
  | truncatedSequence
  | nonContinuationByte
  | overlongEncoding
  | surrogateCodepoint
  | codepointOutOfRange
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  bytes : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  valid : Bool
  codepoints : List Nat
  status : ValidationStatus
  consumedBytes : Nat
  errorIndex : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

def isContinuation (b : Nat) : Bool :=
  0x80 ≤ b && b ≤ 0xBF

def findByteOutOfRange (idx : Nat) : List Nat → Option Nat
  | [] => none
  | b :: rest =>
      if b > 255 then some idx
      else findByteOutOfRange (idx + 1) rest

def failAt (status : ValidationStatus) (consumed errIdx : Nat) : SpecOutput :=
  { valid := false
    codepoints := []
    status := status
    consumedBytes := consumed
    errorIndex := errIdx }

def decodeAux (idx : Nat) : List Nat → SpecOutput
  | [] =>
      { valid := true
        codepoints := []
        status := ValidationStatus.valid
        consumedBytes := idx
        errorIndex := 0 }
  | b0 :: rest =>
      if b0 ≤ 0x7F then
        let tail := decodeAux (idx + 1) rest
        if tail.valid then { tail with codepoints := b0 :: tail.codepoints } else tail
      else if b0 ≤ 0xBF then
        failAt ValidationStatus.unexpectedContinuation idx idx
      else if b0 ≤ 0xDF then
        match rest with
        | [] => failAt ValidationStatus.truncatedSequence idx idx
        | b1 :: rest1 =>
            if !isContinuation b1 then
              failAt ValidationStatus.nonContinuationByte idx (idx + 1)
            else
              let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
              if cp < 0x80 then
                failAt ValidationStatus.overlongEncoding idx idx
              else
                let tail := decodeAux (idx + 2) rest1
                if tail.valid then { tail with codepoints := cp :: tail.codepoints } else tail
      else if b0 ≤ 0xEF then
        match rest with
        | [] => failAt ValidationStatus.truncatedSequence idx idx
        | b1 :: rest1 =>
            if !isContinuation b1 then
              failAt ValidationStatus.nonContinuationByte idx (idx + 1)
            else
              match rest1 with
              | [] => failAt ValidationStatus.truncatedSequence idx idx
              | b2 :: rest2 =>
                  if !isContinuation b2 then
                    failAt ValidationStatus.nonContinuationByte idx (idx + 2)
                  else
                    let cp := (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
                    if cp < 0x800 then
                      failAt ValidationStatus.overlongEncoding idx idx
                    else if 0xD800 ≤ cp && cp ≤ 0xDFFF then
                      failAt ValidationStatus.surrogateCodepoint idx idx
                    else
                      let tail := decodeAux (idx + 3) rest2
                      if tail.valid then { tail with codepoints := cp :: tail.codepoints } else tail
      else if b0 ≤ 0xF7 then
        match rest with
        | [] => failAt ValidationStatus.truncatedSequence idx idx
        | b1 :: rest1 =>
            if !isContinuation b1 then
              failAt ValidationStatus.nonContinuationByte idx (idx + 1)
            else
              match rest1 with
              | [] => failAt ValidationStatus.truncatedSequence idx idx
              | b2 :: rest2 =>
                  if !isContinuation b2 then
                    failAt ValidationStatus.nonContinuationByte idx (idx + 2)
                  else
                    match rest2 with
                    | [] => failAt ValidationStatus.truncatedSequence idx idx
                    | b3 :: rest3 =>
                        if !isContinuation b3 then
                          failAt ValidationStatus.nonContinuationByte idx (idx + 3)
                        else
                          let cp :=
                            (b0 - 0xF0) * 262144 +
                              (b1 - 0x80) * 4096 +
                              (b2 - 0x80) * 64 +
                              (b3 - 0x80)
                          if cp < 0x10000 then
                            failAt ValidationStatus.overlongEncoding idx idx
                          else if cp > 0x10FFFF then
                            failAt ValidationStatus.codepointOutOfRange idx idx
                          else
                            let tail := decodeAux (idx + 4) rest3
                            if tail.valid then { tail with codepoints := cp :: tail.codepoints } else tail
      else
        failAt ValidationStatus.invalidLeadByte idx idx

def encodeScalar (cp : Nat) : List Nat :=
  if cp ≤ 0x7F then
    [cp]
  else if cp ≤ 0x7FF then
    [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp ≤ 0xFFFF then
    [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else
    [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]

def evaluate (input : SpecInput) : SpecOutput :=
  match findByteOutOfRange 0 input.bytes with
  | some errIdx => failAt ValidationStatus.byteOutOfRange 0 errIdx
  | none => decodeAux 0 input.bytes

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["bytes"] j
  let bytesJson ← OracleWire.getObjField "payload" "bytes" j
  let _ ← OracleWire.getArrElems "bytes" bytesJson
  let input ← Lean.fromJson? (α := SpecInput) j
  for (b, idx) in input.bytes.zipIdx do
    OracleWire.checkSafeNat s!"bytes[{idx}]" b
  pure (Lean.toJson (evaluate input))

example :
    evaluate { bytes := [65, 195, 169, 226, 130, 172, 240, 159, 152, 128] } =
      { valid := true
        codepoints := [65, 233, 8364, 128512]
        status := ValidationStatus.valid
        consumedBytes := 10
        errorIndex := 0 } := by
  decide

example :
    evaluate { bytes := [65, 192, 175] } =
      { valid := false
        codepoints := []
        status := ValidationStatus.overlongEncoding
        consumedBytes := 1
        errorIndex := 1 } := by
  decide

example :
    evaluate { bytes := [237, 160, 128] } =
      { valid := false
        codepoints := []
        status := ValidationStatus.surrogateCodepoint
        consumedBytes := 0
        errorIndex := 0 } := by
  decide

example :
    evaluate { bytes := [244, 144, 128, 128] } =
      { valid := false
        codepoints := []
        status := ValidationStatus.codepointOutOfRange
        consumedBytes := 0
        errorIndex := 0 } := by
  decide

example :
    evaluate { bytes := [195, 169, 226, 130] } =
      { valid := false
        codepoints := []
        status := ValidationStatus.truncatedSequence
        consumedBytes := 2
        errorIndex := 2 } := by
  decide

example :
    evaluate { bytes := [65, 128] } =
      { valid := false
        codepoints := []
        status := ValidationStatus.unexpectedContinuation
        consumedBytes := 1
        errorIndex := 1 } := by
  decide

private theorem findByteOutOfRange_none (idx : Nat) (bs : List Nat) :
    findByteOutOfRange idx bs = none → ∀ b ∈ bs, b ≤ 255 := by
  induction bs generalizing idx with
  | nil => intro _ b hb; simp at hb
  | cons x xs ih =>
    intro h b hb
    unfold findByteOutOfRange at h
    split at h
    · contradiction
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · omega
      · exact ih (idx + 1) h b hmem

private def DecodeInvariants (idx : Nat) (bs : List Nat) (out : SpecOutput) : Prop :=
  (out.valid = true ↔ out.status = ValidationStatus.valid) ∧
    (out.valid = false → out.codepoints = []) ∧
    (out.valid = true → out.consumedBytes = idx + bs.length ∧ out.errorIndex = 0) ∧
    (∀ cp ∈ out.codepoints, cp ≤ 0x10FFFF ∧ (cp < 0xD800 ∨ 0xDFFF < cp))

private theorem failAt_invariants (idx : Nat) (bs : List Nat)
    (status : ValidationStatus) (consumed errIdx : Nat)
    (hne : status ≠ ValidationStatus.valid) :
    DecodeInvariants idx bs (failAt status consumed errIdx) := by
  simp [DecodeInvariants, failAt, hne]

private theorem cons_invariants (idx : Nat) (bs rest : List Nat) (cp stepLen : Nat)
    (hlen : bs.length = rest.length + stepLen)
    (hcp_max : cp ≤ 0x10FFFF) (hcp_sur : cp < 0xD800 ∨ 0xDFFF < cp)
    (ih : DecodeInvariants (idx + stepLen) rest (decodeAux (idx + stepLen) rest)) :
    DecodeInvariants idx bs
      (let tail := decodeAux (idx + stepLen) rest
      if tail.valid then { tail with codepoints := cp :: tail.codepoints } else tail) := by
  dsimp only
  rcases ih with ⟨hstat, hclear, hcons, hscalar⟩
  by_cases hv : (decodeAux (idx + stepLen) rest).valid = true
  · simp only [hv, ite_true, DecodeInvariants, List.mem_cons]
    refine ⟨by simpa [hv] using hstat, fun h => by contradiction, fun _ => ?_, ?_⟩
    · have ⟨hc, he⟩ := hcons hv
      exact ⟨by omega, he⟩
    · intro x hx
      rcases hx with rfl | hmem
      · exact ⟨hcp_max, hcp_sur⟩
      · exact hscalar x hmem
  · have hfalse : (decodeAux (idx + stepLen) rest).valid = false := Bool.eq_false_iff.mpr hv
    simp only [hfalse, DecodeInvariants]
    exact ⟨hstat, hclear, fun h => by contradiction, hscalar⟩

private theorem decodeAux_invariants_len :
    ∀ (n idx : Nat) (bs : List Nat), bs.length ≤ n → DecodeInvariants idx bs (decodeAux idx bs) := by
  intro n
  induction n with
  | zero =>
    intro idx bs hlen
    cases bs with
    | nil => simp [DecodeInvariants, decodeAux]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro idx bs hlen
    cases bs with
    | nil => simp [DecodeInvariants, decodeAux]
    | cons b0 rest =>
      simp only [List.length_cons] at hlen
      unfold decodeAux
      by_cases h1 : b0 ≤ 0x7F
      · simp only [h1, ite_true]
        exact cons_invariants idx (b0 :: rest) rest b0 1 (by simp)
          (by omega) (Or.inl (by omega)) (ih (idx + 1) rest (by omega))
      · simp only [h1, ite_false]
        by_cases h2 : b0 ≤ 0xBF
        · simp only [h2, ite_true]
          exact failAt_invariants idx (b0 :: rest) ValidationStatus.unexpectedContinuation idx idx
            (by decide)
        · simp only [h2, ite_false]
          by_cases h3 : b0 ≤ 0xDF
          · simp only [h3, ite_true]
            cases rest with
            | nil =>
              exact failAt_invariants idx [b0] ValidationStatus.truncatedSequence idx idx
                (by decide)
            | cons b1 rest1 =>
              dsimp only
              by_cases hc1 : isContinuation b1 = true
              · simp only [hc1, Bool.not_true]
                have hcb1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF := by simp [isContinuation] at hc1; exact hc1
                by_cases hover : (b0 - 0xC0) * 64 + (b1 - 0x80) < 0x80
                · simp only [hover, ite_true]
                  exact failAt_invariants idx (b0 :: b1 :: rest1)
                    ValidationStatus.overlongEncoding idx idx (by decide)
                · simp only [hover, ite_false]
                  exact cons_invariants idx (b0 :: b1 :: rest1) rest1
                    ((b0 - 0xC0) * 64 + (b1 - 0x80)) 2 (by simp)
                    (by omega) (Or.inl (by omega))
                    (ih (idx + 2) rest1 (by simp at hlen; omega))
              · have hcf : isContinuation b1 = false := Bool.eq_false_iff.mpr hc1
                simp only [hcf, Bool.not_false, ite_true]
                exact failAt_invariants idx (b0 :: b1 :: rest1)
                  ValidationStatus.nonContinuationByte idx (idx + 1) (by decide)
          · simp only [h3, ite_false]
            by_cases h4 : b0 ≤ 0xEF
            · simp only [h4, ite_true]
              cases rest with
              | nil =>
                exact failAt_invariants idx [b0] ValidationStatus.truncatedSequence idx idx
                  (by decide)
              | cons b1 rest1 =>
                dsimp only
                by_cases hc1 : isContinuation b1 = true
                · simp only [hc1, Bool.not_true]
                  have hcb1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF := by simp [isContinuation] at hc1; exact hc1
                  cases rest1 with
                  | nil =>
                    exact failAt_invariants idx [b0, b1] ValidationStatus.truncatedSequence idx idx
                      (by decide)
                  | cons b2 rest2 =>
                    dsimp only
                    by_cases hc2 : isContinuation b2 = true
                    · simp only [hc2, Bool.not_true]
                      have hcb2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF := by simp [isContinuation] at hc2; exact hc2
                      by_cases hover : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x800
                      · simp only [hover, ite_true]
                        exact failAt_invariants idx (b0 :: b1 :: b2 :: rest2)
                          ValidationStatus.overlongEncoding idx idx (by decide)
                      · simp only [hover, ite_false]
                        by_cases hsur : 0xD800 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ∧
                            (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xDFFF
                        · simp only [hsur, decide_true]
                          exact failAt_invariants idx (b0 :: b1 :: b2 :: rest2)
                            ValidationStatus.surrogateCodepoint idx idx (by decide)
                        · have hsur_b :
                              (decide (0xD800 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) &&
                                decide ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xDFFF)) = false := by
                            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
                            omega
                          simp only [hsur_b, Bool.false_eq_true, ite_false]
                          exact cons_invariants idx (b0 :: b1 :: b2 :: rest2) rest2
                            ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) 3 (by simp)
                            (by omega) (by omega)
                            (ih (idx + 3) rest2 (by simp at hlen; omega))
                    · have hcf : isContinuation b2 = false := Bool.eq_false_iff.mpr hc2
                      simp only [hcf, Bool.not_false, ite_true]
                      exact failAt_invariants idx (b0 :: b1 :: b2 :: rest2)
                        ValidationStatus.nonContinuationByte idx (idx + 2) (by decide)
                · have hcf : isContinuation b1 = false := Bool.eq_false_iff.mpr hc1
                  simp only [hcf, Bool.not_false, ite_true]
                  exact failAt_invariants idx (b0 :: b1 :: rest1)
                    ValidationStatus.nonContinuationByte idx (idx + 1) (by decide)
            · simp only [h4, ite_false]
              by_cases h5 : b0 ≤ 0xF7
              · simp only [h5, ite_true]
                cases rest with
                | nil =>
                  exact failAt_invariants idx [b0] ValidationStatus.truncatedSequence idx idx
                    (by decide)
                | cons b1 rest1 =>
                  dsimp only
                  by_cases hc1 : isContinuation b1 = true
                  · simp only [hc1, Bool.not_true]
                    have hcb1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF := by simp [isContinuation] at hc1; exact hc1
                    cases rest1 with
                    | nil =>
                      exact failAt_invariants idx [b0, b1] ValidationStatus.truncatedSequence idx idx
                        (by decide)
                    | cons b2 rest2 =>
                      dsimp only
                      by_cases hc2 : isContinuation b2 = true
                      · simp only [hc2, Bool.not_true]
                        have hcb2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF := by simp [isContinuation] at hc2; exact hc2
                        cases rest2 with
                        | nil =>
                          exact failAt_invariants idx [b0, b1, b2] ValidationStatus.truncatedSequence idx idx
                            (by decide)
                        | cons b3 rest3 =>
                          dsimp only
                          by_cases hc3 : isContinuation b3 = true
                          · simp only [hc3, Bool.not_true]
                            have hcb3 : 0x80 ≤ b3 ∧ b3 ≤ 0xBF := by simp [isContinuation] at hc3; exact hc3
                            by_cases hover : (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 +
                                (b2 - 0x80) * 64 + (b3 - 0x80) < 0x10000
                            · simp only [hover, ite_true]
                              exact failAt_invariants idx (b0 :: b1 :: b2 :: b3 :: rest3)
                                ValidationStatus.overlongEncoding idx idx (by decide)
                            · simp only [hover, ite_false]
                              by_cases hout : (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 +
                                  (b2 - 0x80) * 64 + (b3 - 0x80) > 0x10FFFF
                              · simp only [hout, ite_true]
                                exact failAt_invariants idx (b0 :: b1 :: b2 :: b3 :: rest3)
                                  ValidationStatus.codepointOutOfRange idx idx (by decide)
                              · simp only [hout, ite_false]
                                exact cons_invariants idx (b0 :: b1 :: b2 :: b3 :: rest3) rest3
                                  ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 +
                                    (b2 - 0x80) * 64 + (b3 - 0x80)) 4 (by simp)
                                  (by omega) (Or.inr (by omega))
                                  (ih (idx + 4) rest3 (by simp at hlen; omega))
                          · have hcf : isContinuation b3 = false := Bool.eq_false_iff.mpr hc3
                            simp only [hcf, Bool.not_false, ite_true]
                            exact failAt_invariants idx (b0 :: b1 :: b2 :: b3 :: rest3)
                              ValidationStatus.nonContinuationByte idx (idx + 3) (by decide)
                      · have hcf : isContinuation b2 = false := Bool.eq_false_iff.mpr hc2
                        simp only [hcf, Bool.not_false, ite_true]
                        exact failAt_invariants idx (b0 :: b1 :: b2 :: rest2)
                          ValidationStatus.nonContinuationByte idx (idx + 2) (by decide)
                  · have hcf : isContinuation b1 = false := Bool.eq_false_iff.mpr hc1
                    simp only [hcf, Bool.not_false, ite_true]
                    exact failAt_invariants idx (b0 :: b1 :: rest1)
                      ValidationStatus.nonContinuationByte idx (idx + 1) (by decide)
              · simp only [h5, ite_false]
                exact failAt_invariants idx (b0 :: rest) ValidationStatus.invalidLeadByte idx idx
                  (by decide)

private theorem decodeAux_invariants (idx : Nat) (bs : List Nat) :
    DecodeInvariants idx bs (decodeAux idx bs) :=
  decodeAux_invariants_len bs.length idx bs (Nat.le_refl _)

theorem empty_valid :
    evaluate { bytes := [] } =
      { valid := true
        codepoints := []
        status := ValidationStatus.valid
        consumedBytes := 0
        errorIndex := 0 } := by
  decide

theorem ascii_valid (b : Nat) (hb : b ≤ 0x7F) :
    evaluate { bytes := [b] } =
      { valid := true
        codepoints := [b]
        status := ValidationStatus.valid
        consumedBytes := 1
        errorIndex := 0 } := by
  have hle : ¬ (b > 255) := by omega
  simp [evaluate, findByteOutOfRange, hle, decodeAux, hb]

theorem evaluate_valid_iff_status (input : SpecInput) :
    (evaluate input).valid = true ↔ (evaluate input).status = ValidationStatus.valid := by
  unfold evaluate
  cases h : findByteOutOfRange 0 input.bytes with
  | some errIdx => simp [failAt]
  | none => exact (decodeAux_invariants 0 input.bytes).1

theorem evaluate_invalid_clears_codepoints (input : SpecInput)
    (hinv : (evaluate input).valid = false) :
    (evaluate input).codepoints = [] := by
  unfold evaluate at hinv ⊢
  cases h : findByteOutOfRange 0 input.bytes with
  | some errIdx => simp [failAt]
  | none =>
    simp [h] at hinv
    exact (decodeAux_invariants 0 input.bytes).2.1 hinv

theorem evaluate_valid_consumedBytes (input : SpecInput)
    (hv : (evaluate input).valid = true) :
    (evaluate input).consumedBytes = input.bytes.length ∧ (evaluate input).errorIndex = 0 := by
  unfold evaluate at hv ⊢
  cases h : findByteOutOfRange 0 input.bytes with
  | some errIdx => simp [h, failAt] at hv
  | none =>
    simp [h] at hv
    simpa using (decodeAux_invariants 0 input.bytes).2.2.1 hv

theorem evaluate_codepoints_scalar (input : SpecInput) :
    ∀ cp ∈ (evaluate input).codepoints, cp ≤ 0x10FFFF ∧ (cp < 0xD800 ∨ 0xDFFF < cp) := by
  unfold evaluate
  cases h : findByteOutOfRange 0 input.bytes with
  | some errIdx => simp [failAt]
  | none => exact (decodeAux_invariants 0 input.bytes).2.2.2

theorem evaluate_codepoints_safe (input : SpecInput) :
    ∀ cp ∈ (evaluate input).codepoints, cp ≤ OracleWire.maxSafeInt := by
  intro cp hmem
  have hsc := (evaluate_codepoints_scalar input cp hmem).1
  have hcap : 0x10FFFF ≤ OracleWire.maxSafeInt := by decide
  omega

theorem decode_overlong_2byte (b0 b1 : Nat)
    (h0lo : 0xC0 ≤ b0) (h0hi : b0 ≤ 0xC1) (h1lo : 0x80 ≤ b1) (h1hi : b1 ≤ 0xBF) :
    evaluate { bytes := [b0, b1] } =
      failAt ValidationStatus.overlongEncoding 0 0 := by
  have hrange0 : ¬ (b0 > 255) := by omega
  have hrange1 : ¬ (b1 > 255) := by omega
  have hn1 : ¬ (b0 ≤ 0x7F) := by omega
  have hn2 : ¬ (b0 ≤ 0xBF) := by omega
  have h3 : b0 ≤ 0xDF := by omega
  have hcont : isContinuation b1 = true := by simp [isContinuation, h1lo, h1hi]
  have hover : (b0 - 0xC0) * 64 + (b1 - 0x80) < 0x80 := by omega
  simp [evaluate, findByteOutOfRange, hrange0, hrange1, decodeAux, hn1, hn2, h3, hcont, hover]

theorem decode_surrogate (b1 b2 : Nat)
    (h1lo : 0xA0 ≤ b1) (h1hi : b1 ≤ 0xBF) (h2lo : 0x80 ≤ b2) (h2hi : b2 ≤ 0xBF) :
    evaluate { bytes := [0xED, b1, b2] } =
      failAt ValidationStatus.surrogateCodepoint 0 0 := by
  have hrange1 : ¬ (b1 > 255) := by omega
  have hrange2 : ¬ (b2 > 255) := by omega
  have hc1 : isContinuation b1 = true := by simp [isContinuation]; omega
  have hc2 : isContinuation b2 = true := by simp [isContinuation]; omega
  have hnot_over : ¬ ((0xED - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x800) := by omega
  have hsur : 0xD800 ≤ (0xED - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ∧
      (0xED - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xDFFF := by omega
  simp [evaluate, findByteOutOfRange, hrange1, hrange2, decodeAux, hc1, hc2, hnot_over, hsur]

theorem decode_unexpected_continuation (b0 : Nat)
    (hlo : 0x80 ≤ b0) (hhi : b0 ≤ 0xBF) :
    evaluate { bytes := [b0] } =
      failAt ValidationStatus.unexpectedContinuation 0 0 := by
  have hrange : ¬ (b0 > 255) := by omega
  have hn1 : ¬ (b0 ≤ 0x7F) := by omega
  simp [evaluate, findByteOutOfRange, hrange, decodeAux, hn1, hhi]

theorem decode_encodeScalar_round_trip (cp : Nat)
    (hmax : cp ≤ 0x10FFFF) (hnonsur : cp < 0xD800 ∨ 0xDFFF < cp) :
    evaluate { bytes := encodeScalar cp } =
      { valid := true
        codepoints := [cp]
        status := ValidationStatus.valid
        consumedBytes := (encodeScalar cp).length
        errorIndex := 0 } := by
  unfold encodeScalar
  by_cases h1 : cp ≤ 0x7F
  · simp [h1, ascii_valid]
  · by_cases h2 : cp ≤ 0x7FF
    · simp only [h1, h2, ite_false, ite_true]
      have hr0 : ¬ (0xC0 + cp / 64 > 255) := by omega
      have hr1 : ¬ (0x80 + cp % 64 > 255) := by omega
      have hn1 : ¬ (0xC0 + cp / 64 ≤ 0x7F) := by omega
      have hn2 : ¬ (0xC0 + cp / 64 ≤ 0xBF) := by omega
      have hle : 0xC0 + cp / 64 ≤ 0xDF := by omega
      have hcont : isContinuation (0x80 + cp % 64) = true := by simp [isContinuation]; omega
      have hcp : cp / 64 * 64 + cp % 64 = cp := by omega
      have hnot_over : ¬ (cp < 0x80) := by omega
      simp [evaluate, findByteOutOfRange, hr0, hr1, decodeAux, hn1, hn2, hle, hcont, hcp, hnot_over]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp only [h1, h2, h3, ite_false, ite_true]
        have hr0 : ¬ (0xE0 + cp / 4096 > 255) := by omega
        have hr1 : ¬ (0x80 + (cp / 64) % 64 > 255) := by omega
        have hr2 : ¬ (0x80 + cp % 64 > 255) := by omega
        have hn1 : ¬ (0xE0 + cp / 4096 ≤ 0x7F) := by omega
        have hn2 : ¬ (0xE0 + cp / 4096 ≤ 0xBF) := by omega
        have hn3 : ¬ (0xE0 + cp / 4096 ≤ 0xDF) := by omega
        have hle : 0xE0 + cp / 4096 ≤ 0xEF := by omega
        have hc1 : isContinuation (0x80 + (cp / 64) % 64) = true := by simp [isContinuation]; omega
        have hc2 : isContinuation (0x80 + cp % 64) = true := by simp [isContinuation]; omega
        have hcp : cp / 4096 * 4096 + (cp / 64) % 64 * 64 + cp % 64 = cp := by omega
        have hnot_over : ¬ (cp < 0x800) := by omega
        have hnot_sur : ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by omega
        simp [evaluate, findByteOutOfRange, hr0, hr1, hr2, decodeAux,
          hn1, hn2, hn3, hle, hc1, hc2, hcp, hnot_over, hnot_sur]
      · simp only [h1, h2, h3, ite_false]
        have hr0 : ¬ (0xF0 + cp / 262144 > 255) := by omega
        have hr1 : ¬ (0x80 + (cp / 4096) % 64 > 255) := by omega
        have hr2 : ¬ (0x80 + (cp / 64) % 64 > 255) := by omega
        have hr3 : ¬ (0x80 + cp % 64 > 255) := by omega
        have hn1 : ¬ (0xF0 + cp / 262144 ≤ 0x7F) := by omega
        have hn2 : ¬ (0xF0 + cp / 262144 ≤ 0xBF) := by omega
        have hn3 : ¬ (0xF0 + cp / 262144 ≤ 0xDF) := by omega
        have hn4 : ¬ (0xF0 + cp / 262144 ≤ 0xEF) := by omega
        have hle : 0xF0 + cp / 262144 ≤ 0xF7 := by omega
        have hc1 : isContinuation (0x80 + (cp / 4096) % 64) = true := by simp [isContinuation]; omega
        have hc2 : isContinuation (0x80 + (cp / 64) % 64) = true := by simp [isContinuation]; omega
        have hc3 : isContinuation (0x80 + cp % 64) = true := by simp [isContinuation]; omega
        have hcp : cp / 262144 * 262144 + (cp / 4096) % 64 * 4096 +
            (cp / 64) % 64 * 64 + cp % 64 = cp := by omega
        have hnot_over : ¬ (cp < 0x10000) := by omega
        have hnot_out : ¬ (cp > 0x10FFFF) := by omega
        simp [evaluate, findByteOutOfRange, hr0, hr1, hr2, hr3, decodeAux,
          hn1, hn2, hn3, hn4, hle, hc1, hc2, hc3, hcp, hnot_over, hnot_out]

end Specs.Utf8Validator
