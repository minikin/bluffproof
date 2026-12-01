import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Leb128

open Lean (FromJson Json ToJson)

inductive DecodeStatus where
  | ok
  | emptyInput
  | byteOutOfRange
  | truncated
  | trailingBytes
  | overlongEncoding
  | valueOverflow
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  value : Nat
  bytes : List Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  encodedBytes : List Nat
  decodedValid : Bool
  decodedValue : Nat
  decodeStatus : DecodeStatus
  roundTripValue : Nat
  roundTripOk : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

structure DecodeResult where
  valid : Bool
  value : Nat
  status : DecodeStatus
  deriving Repr, DecidableEq

def encodeAux : Nat → Nat → List Nat
  | 0, n => [n % 128]
  | fuel + 1, n =>
      if n < 128 then [n]
      else (n % 128 + 128) :: encodeAux fuel (n / 128)

def encode (n : Nat) : List Nat :=
  encodeAux 7 n

def allBytesInRange (bs : List Nat) : Bool :=
  bs.all (fun b => decide (b ≤ 255))

def checkStructure (prevHasCont : Bool) : List Nat → DecodeStatus
  | [] =>
      if prevHasCont then DecodeStatus.truncated else DecodeStatus.ok
  | b :: rest =>
      if b < 128 then
        match rest with
        | [] =>
            if prevHasCont && b == 0 then DecodeStatus.overlongEncoding
            else DecodeStatus.ok
        | _ :: _ => DecodeStatus.trailingBytes
      else
        checkStructure true rest

def decodeRaw (pow acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: rest => decodeRaw (pow * 128) (acc + (b % 128) * pow) rest

def decode (bs : List Nat) : DecodeResult :=
  if bs.isEmpty then
    { valid := false, value := 0, status := DecodeStatus.emptyInput }
  else if !allBytesInRange bs then
    { valid := false, value := 0, status := DecodeStatus.byteOutOfRange }
  else
    match checkStructure false bs with
    | DecodeStatus.ok =>
        if bs.length > 8 then
          { valid := false, value := 0, status := DecodeStatus.valueOverflow }
        else
          let v := decodeRaw 1 0 bs
          if v > OracleWire.maxSafeInt then
            { valid := false, value := 0, status := DecodeStatus.valueOverflow }
          else
            { valid := true, value := v, status := DecodeStatus.ok }
    | st => { valid := false, value := 0, status := st }

def evaluate (input : SpecInput) : SpecOutput :=
  let encoded := encode input.value
  let dec := decode input.bytes
  let rt := decode encoded
  { encodedBytes := encoded
    decodedValid := dec.valid
    decodedValue := dec.value
    decodeStatus := dec.status
    roundTripValue := rt.value
    roundTripOk := rt.valid && rt.value == input.value }

def evalWireJson (j : Json) : Except String Json := do
  OracleWire.checkExactKeys "payload" ["value", "bytes"] j
  let bytesJson ← OracleWire.getObjField "payload" "bytes" j
  let _ ← OracleWire.getArrElems "bytes" bytesJson
  let input ← Lean.fromJson? (α := SpecInput) j
  OracleWire.checkSafeNat "value" input.value
  for (b, idx) in input.bytes.zipIdx do
    OracleWire.checkSafeNat s!"bytes[{idx}]" b
  pure (Lean.toJson (evaluate input))

example :
    evaluate { value := 624485, bytes := [128, 0] } =
      { encodedBytes := [229, 142, 38]
        decodedValid := false
        decodedValue := 0
        decodeStatus := DecodeStatus.overlongEncoding
        roundTripValue := 624485
        roundTripOk := true } := by
  decide

example :
    evaluate { value := 9007199254740991, bytes := [255, 255, 255, 255, 255, 255, 255, 15] } =
      { encodedBytes := [255, 255, 255, 255, 255, 255, 255, 15]
        decodedValid := true
        decodedValue := 9007199254740991
        decodeStatus := DecodeStatus.ok
        roundTripValue := 9007199254740991
        roundTripOk := true } := by
  decide

example :
    evaluate { value := 0, bytes := [128, 128, 128, 128, 128, 128, 128, 16] } =
      { encodedBytes := [0]
        decodedValid := false
        decodedValue := 0
        decodeStatus := DecodeStatus.valueOverflow
        roundTripValue := 0
        roundTripOk := true } := by
  decide

example :
    evaluate { value := 128, bytes := [129, 255] } =
      { encodedBytes := [128, 1]
        decodedValid := false
        decodedValue := 0
        decodeStatus := DecodeStatus.truncated
        roundTripValue := 128
        roundTripOk := true } := by
  decide

private theorem encodeAux_nonempty (fuel n : Nat) :
    encodeAux fuel n ≠ [] := by
  cases fuel with
  | zero => simp [encodeAux]
  | succ k =>
    unfold encodeAux
    split <;> simp

private theorem encodeAux_bytes_le_255 (fuel n : Nat) :
    allBytesInRange (encodeAux fuel n) = true := by
  induction fuel generalizing n with
  | zero =>
    have hlt : n % 128 < 128 := Nat.mod_lt n (by decide)
    simp [encodeAux, allBytesInRange]
    omega
  | succ k ih =>
    unfold encodeAux
    split
    · simp [allBytesInRange]; omega
    · have hlt : n % 128 < 128 := Nat.mod_lt n (by decide)
      simp only [allBytesInRange, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ih (n / 128)⟩

private theorem encodeAux_len_le (fuel n : Nat) (hn : n < 128 ^ (fuel + 1)) :
    (encodeAux fuel n).length ≤ fuel + 1 := by
  induction fuel generalizing n with
  | zero => simp [encodeAux]
  | succ k ih =>
    unfold encodeAux
    split
    · simp
    · have hdiv : n / 128 < 128 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [Nat.pow_succ] using hn
      have hlen := ih (n / 128) hdiv
      simp only [List.length_cons]
      omega

private theorem checkStructure_encodeAux (fuel n : Nat) (prevHasCont : Bool)
    (hpos : prevHasCont = false ∨ 0 < n) (hn : n < 128 ^ (fuel + 1)) :
    checkStructure prevHasCont (encodeAux fuel n) = DecodeStatus.ok := by
  induction fuel generalizing n prevHasCont with
  | zero =>
    have hlt : n < 128 := by simpa using hn
    simp only [encodeAux, Nat.mod_eq_of_lt hlt, checkStructure]
    simp only [hlt, ite_true]
    rcases hpos with rfl | hgt
    · simp
    · have hne : n ≠ 0 := Nat.ne_of_gt hgt
      simp [hne]
  | succ k ih =>
    unfold encodeAux
    split
    · rename_i hlt
      simp only [checkStructure, hlt, ite_true]
      rcases hpos with rfl | hgt
      · simp
      · have hne : n ≠ 0 := Nat.ne_of_gt hgt
        simp [hne]
    · rename_i hge
      have hnot : ¬ (n % 128 + 128 < 128) := by omega
      simp only [checkStructure, hnot, ite_false]
      have hdiv_pos : 0 < n / 128 := by omega
      have hdiv_lt : n / 128 < 128 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [Nat.pow_succ] using hn
      exact ih (n / 128) true (Or.inr hdiv_pos) hdiv_lt

private theorem decodeRaw_encodeAux (fuel n pow acc : Nat) (hn : n < 128 ^ (fuel + 1)) :
    decodeRaw pow acc (encodeAux fuel n) = acc + n * pow := by
  induction fuel generalizing n pow acc with
  | zero =>
    have hlt : n < 128 := by simpa using hn
    simp [encodeAux, decodeRaw, Nat.mod_eq_of_lt hlt]
  | succ k ih =>
    unfold encodeAux
    split
    · rename_i hlt
      simp [decodeRaw, Nat.mod_eq_of_lt hlt]
    · rename_i hge
      have hdiv_lt : n / 128 < 128 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [Nat.pow_succ] using hn
      have hmod : (n % 128 + 128) % 128 = n % 128 := by omega
      simp only [decodeRaw, hmod]
      rw [ih (n / 128) (pow * 128) (acc + (n % 128) * pow) hdiv_lt]
      have hdivmod : n % 128 + 128 * (n / 128) = n := Nat.mod_add_div n 128
      calc
        acc + (n % 128) * pow + (n / 128) * (pow * 128)
            = acc + ((n % 128) * pow + (128 * (n / 128)) * pow) := by
              simp [Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
        _ = acc + (n % 128 + 128 * (n / 128)) * pow := by rw [← Nat.add_mul]
        _ = acc + n * pow := by rw [hdivmod]

private theorem maxSafe_lt_pow8 : OracleWire.maxSafeInt < 128 ^ 8 := by
  decide

theorem encode_nonempty (n : Nat) : encode n ≠ [] :=
  encodeAux_nonempty 7 n

theorem encode_bytes_le_255 (n : Nat) : allBytesInRange (encode n) = true :=
  encodeAux_bytes_le_255 7 n

theorem encode_zero : encode 0 = [0] := by
  decide

theorem encode_lt_128 (n : Nat) (hn : n < 128) : encode n = [n] := by
  simp [encode, encodeAux, hn]

theorem encode_length_le_8 (n : Nat) (hn : n ≤ OracleWire.maxSafeInt) :
    (encode n).length ≤ 8 :=
  encodeAux_len_le 7 n (Nat.lt_of_le_of_lt hn maxSafe_lt_pow8)

theorem decode_empty :
    decode [] = { valid := false, value := 0, status := DecodeStatus.emptyInput } := by
  decide

theorem decode_overlong_two (b : Nat) (hb0 : 128 ≤ b) (hb1 : b ≤ 255) :
    decode [b, 0] = { valid := false, value := 0, status := DecodeStatus.overlongEncoding } := by
  have hnot : ¬ (b < 128) := by omega
  simp [decode, allBytesInRange, hb1, checkStructure, hnot]

theorem decode_encode (n : Nat) (hn : n ≤ OracleWire.maxSafeInt) :
    decode (encode n) = { valid := true, value := n, status := DecodeStatus.ok } := by
  have hlt : n < 128 ^ 8 := Nat.lt_of_le_of_lt hn maxSafe_lt_pow8
  have hne : (encode n).isEmpty = false := by
    cases h : encode n with
    | nil => exact False.elim (encode_nonempty n h)
    | cons _ _ => rfl
  have hrange : allBytesInRange (encode n) = true := encode_bytes_le_255 n
  have hstruct : checkStructure false (encode n) = DecodeStatus.ok :=
    checkStructure_encodeAux 7 n false (Or.inl rfl) hlt
  have hlen : ¬ ((encode n).length > 8) := by
    have := encode_length_le_8 n hn
    omega
  have hraw : decodeRaw 1 0 (encode n) = n := by
    simpa [encode] using decodeRaw_encodeAux 7 n 1 0 hlt
  have hnot_over : ¬ (n > OracleWire.maxSafeInt) := by omega
  simp [decode, hne, hrange, hstruct, hlen, hraw, hnot_over]

theorem decode_valid_bounded (bs : List Nat) :
    (decode bs).valid = true → (decode bs).value ≤ OracleWire.maxSafeInt := by
  unfold decode
  split
  · simp
  · split
    · simp
    · split
      · split
        · simp
        · dsimp only
          split
          · simp
          · simp; omega
      · simp

theorem decode_invalid_value_zero (bs : List Nat) :
    (decode bs).valid = false → (decode bs).value = 0 := by
  unfold decode
  split
  · simp
  · split
    · simp
    · split
      · split
        · simp
        · dsimp only
          split
          · simp
          · simp
      · simp

theorem evaluate_round_trip (input : SpecInput) (hn : input.value ≤ OracleWire.maxSafeInt) :
    (evaluate input).roundTripOk = true ∧ (evaluate input).roundTripValue = input.value := by
  simp [evaluate, decode_encode input.value hn]

theorem evaluate_eq (input : SpecInput) :
    evaluate input =
      { encodedBytes := encode input.value
        decodedValid := (decode input.bytes).valid
        decodedValue := (decode input.bytes).value
        decodeStatus := (decode input.bytes).status
        roundTripValue := (decode (encode input.value)).value
        roundTripOk := (decode (encode input.value)).valid &&
          (decode (encode input.value)).value == input.value } :=
  rfl

end Specs.Leb128
