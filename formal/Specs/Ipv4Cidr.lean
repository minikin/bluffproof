import Lean.Data.Json
import Specs.OracleWire

namespace Specs.Ipv4Cidr

open Lean (FromJson ToJson)

inductive CidrStatus where
  | valid
  | invalidOctet
  | invalidPrefix
  | nonZeroHostBits
  deriving Repr, DecidableEq, FromJson, ToJson

inductive AddrStatus where
  | valid
  | invalidOctet
  deriving Repr, DecidableEq, FromJson, ToJson

structure Ipv4Addr where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure CidrBlock where
  addr : Ipv4Addr
  «prefix» : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  primary : CidrBlock
  other : CidrBlock
  probeIp : Ipv4Addr
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  primaryStatus : CidrStatus
  otherStatus : CidrStatus
  probeStatus : AddrStatus
  network : Ipv4Addr
  networkU32 : Nat
  broadcast : Ipv4Addr
  broadcastU32 : Nat
  size : Nat
  containsProbe : Bool
  overlapsOther : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

def zeroAddr : Ipv4Addr :=
  { a := 0, b := 0, c := 0, d := 0 }

def isValidAddr (ip : Ipv4Addr) : Bool :=
  ip.a ≤ 255 && ip.b ≤ 255 && ip.c ≤ 255 && ip.d ≤ 255

def validateAddr (ip : Ipv4Addr) : AddrStatus :=
  if isValidAddr ip then AddrStatus.valid else AddrStatus.invalidOctet

def toU32 (ip : Ipv4Addr) : Nat :=
  ip.a * 16777216 + ip.b * 65536 + ip.c * 256 + ip.d

def fromU32 (n : Nat) : Ipv4Addr :=
  { a := (n / 16777216) % 256
    b := (n / 65536) % 256
    c := (n / 256) % 256
    d := n % 256 }

def blockSize (p : Nat) : Nat :=
  2 ^ (32 - p)

def validateCidr (c : CidrBlock) : CidrStatus :=
  if !isValidAddr c.addr then
    CidrStatus.invalidOctet
  else if c.«prefix» > 32 then
    CidrStatus.invalidPrefix
  else if toU32 c.addr % blockSize c.«prefix» != 0 then
    CidrStatus.nonZeroHostBits
  else
    CidrStatus.valid

abbrev cidrNetU32 (c : CidrBlock) : Nat :=
  toU32 c.addr

abbrev cidrBcastU32 (c : CidrBlock) : Nat :=
  toU32 c.addr + blockSize c.«prefix» - 1

def evaluate (input : SpecInput) : SpecOutput :=
  let primaryStatus := validateCidr input.primary
  let otherStatus := validateCidr input.other
  let probeStatus := validateAddr input.probeIp
  if primaryStatus == CidrStatus.valid then
    let netU32 := cidrNetU32 input.primary
    let sz := blockSize input.primary.«prefix»
    let bcastU32 := cidrBcastU32 input.primary
    let contains :=
      probeStatus == AddrStatus.valid &&
      netU32 ≤ toU32 input.probeIp &&
      toU32 input.probeIp ≤ bcastU32
    let overlaps :=
      otherStatus == CidrStatus.valid &&
      netU32 ≤ cidrBcastU32 input.other &&
      cidrNetU32 input.other ≤ bcastU32
    { primaryStatus := primaryStatus
      otherStatus := otherStatus
      probeStatus := probeStatus
      network := fromU32 netU32
      networkU32 := netU32
      broadcast := fromU32 bcastU32
      broadcastU32 := bcastU32
      size := sz
      containsProbe := contains
      overlapsOther := overlaps }
  else
    { primaryStatus := primaryStatus
      otherStatus := otherStatus
      probeStatus := probeStatus
      network := zeroAddr
      networkU32 := 0
      broadcast := zeroAddr
      broadcastU32 := 0
      size := 0
      containsProbe := false
      overlapsOther := false }

private def checkIpv4Keys (ctx : String) (j : Lean.Json) : Except String Unit :=
  OracleWire.checkExactKeys ctx ["a", "b", "c", "d"] j

private def checkCidrKeys (ctx : String) (j : Lean.Json) : Except String Unit := do
  OracleWire.checkExactKeys ctx ["addr", "prefix"] j
  let addrJson ← OracleWire.getObjField ctx "addr" j
  checkIpv4Keys s!"{ctx}.addr" addrJson

private def checkSafeIpv4 (ctx : String) (ip : Ipv4Addr) : Except String Unit := do
  OracleWire.checkSafeNat s!"{ctx}.a" ip.a
  OracleWire.checkSafeNat s!"{ctx}.b" ip.b
  OracleWire.checkSafeNat s!"{ctx}.c" ip.c
  OracleWire.checkSafeNat s!"{ctx}.d" ip.d

def evalWireJson (j : Lean.Json) : Except String Lean.Json := do
  OracleWire.checkExactKeys "payload" ["primary", "other", "probeIp"] j
  let primaryJson ← OracleWire.getObjField "payload" "primary" j
  checkCidrKeys "primary" primaryJson
  let otherJson ← OracleWire.getObjField "payload" "other" j
  checkCidrKeys "other" otherJson
  let probeJson ← OracleWire.getObjField "payload" "probeIp" j
  checkIpv4Keys "probeIp" probeJson
  let input ← Lean.fromJson? (α := SpecInput) j
  checkSafeIpv4 "primary.addr" input.primary.addr
  OracleWire.checkSafeNat "primary.prefix" input.primary.«prefix»
  checkSafeIpv4 "other.addr" input.other.addr
  OracleWire.checkSafeNat "other.prefix" input.other.«prefix»
  checkSafeIpv4 "probeIp" input.probeIp
  pure (Lean.toJson (evaluate input))

example :
    evaluate
      { primary := { addr := { a := 192, b := 168, c := 1, d := 0 }, «prefix» := 24 }
        other := { addr := { a := 192, b := 168, c := 1, d := 128 }, «prefix» := 25 }
        probeIp := { a := 192, b := 168, c := 1, d := 42 } } =
      { primaryStatus := CidrStatus.valid
        otherStatus := CidrStatus.valid
        probeStatus := AddrStatus.valid
        network := { a := 192, b := 168, c := 1, d := 0 }
        networkU32 := 3232235776
        broadcast := { a := 192, b := 168, c := 1, d := 255 }
        broadcastU32 := 3232236031
        size := 256
        containsProbe := true
        overlapsOther := true } := by
  decide

example :
    evaluate
      { primary := { addr := { a := 0, b := 0, c := 0, d := 0 }, «prefix» := 0 }
        other := { addr := { a := 10, b := 20, c := 30, d := 40 }, «prefix» := 32 }
        probeIp := { a := 255, b := 255, c := 255, d := 255 } } =
      { primaryStatus := CidrStatus.valid
        otherStatus := CidrStatus.valid
        probeStatus := AddrStatus.valid
        network := { a := 0, b := 0, c := 0, d := 0 }
        networkU32 := 0
        broadcast := { a := 255, b := 255, c := 255, d := 255 }
        broadcastU32 := 4294967295
        size := 4294967296
        containsProbe := true
        overlapsOther := true } := by
  decide

example :
    evaluate
      { primary := { addr := { a := 192, b := 168, c := 1, d := 5 }, «prefix» := 24 }
        other := { addr := { a := 10, b := 0, c := 0, d := 0 }, «prefix» := 33 }
        probeIp := { a := 192, b := 168, c := 1, d := 5 } } =
      { primaryStatus := CidrStatus.nonZeroHostBits
        otherStatus := CidrStatus.invalidPrefix
        probeStatus := AddrStatus.valid
        network := zeroAddr
        networkU32 := 0
        broadcast := zeroAddr
        broadcastU32 := 0
        size := 0
        containsProbe := false
        overlapsOther := false } := by
  decide

example :
    evaluate
      { primary := { addr := { a := 172, b := 16, c := 0, d := 0 }, «prefix» := 16 }
        other := { addr := { a := 172, b := 17, c := 0, d := 0 }, «prefix» := 16 }
        probeIp := { a := 172, b := 16, c := 255, d := 255 } } =
      { primaryStatus := CidrStatus.valid
        otherStatus := CidrStatus.valid
        probeStatus := AddrStatus.valid
        network := { a := 172, b := 16, c := 0, d := 0 }
        networkU32 := 2886729728
        broadcast := { a := 172, b := 16, c := 255, d := 255 }
        broadcastU32 := 2886795263
        size := 65536
        containsProbe := true
        overlapsOther := false } := by
  decide

private theorem isValidAddr_iff (ip : Ipv4Addr) :
    isValidAddr ip = true ↔ ip.a ≤ 255 ∧ ip.b ≤ 255 ∧ ip.c ≤ 255 ∧ ip.d ≤ 255 := by
  simp [isValidAddr, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem pow2_mul_blockSize (p : Nat) (hp : p ≤ 32) :
    2 ^ p * blockSize p = 4294967296 := by
  unfold blockSize
  rw [← Nat.pow_add]
  have hsum : p + (32 - p) = 32 := by omega
  rw [hsum]

private theorem evaluate_primaryStatus (input : SpecInput) :
    (evaluate input).primaryStatus = validateCidr input.primary := by
  unfold evaluate
  dsimp only
  split <;> rfl

private theorem evaluate_probeStatus (input : SpecInput) :
    (evaluate input).probeStatus = validateAddr input.probeIp := by
  unfold evaluate
  dsimp only
  split <;> rfl

private theorem blockSize_pos (p : Nat) : 1 ≤ blockSize p :=
  Nat.one_le_two_pow

private theorem blockSize_le_max (p : Nat) (hp : p ≤ 32) : blockSize p ≤ 4294967296 := by
  have hmul := pow2_mul_blockSize p hp
  have hp2 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have : blockSize p ≤ 2 ^ p * blockSize p := Nat.le_mul_of_pos_left (blockSize p) hp2
  omega

private theorem validateCidr_valid_parts (c : CidrBlock) (h : validateCidr c = CidrStatus.valid) :
    isValidAddr c.addr = true ∧ c.«prefix» ≤ 32 ∧ toU32 c.addr % blockSize c.«prefix» = 0 := by
  unfold validateCidr at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · simpa using h1
        · omega
        · simpa using h3

theorem toU32_lt_pow32 (ip : Ipv4Addr) (h : isValidAddr ip = true) :
    toU32 ip < 4294967296 := by
  rw [isValidAddr_iff] at h
  unfold toU32
  omega

theorem fromU32_toU32 (ip : Ipv4Addr) (h : isValidAddr ip = true) :
    fromU32 (toU32 ip) = ip := by
  rw [isValidAddr_iff] at h
  rcases ip with ⟨a, b, c, d⟩
  simp only at h
  simp only [fromU32, toU32]
  have ha : (a * 16777216 + b * 65536 + c * 256 + d) / 16777216 % 256 = a := by
    have hrem : b * 65536 + c * 256 + d < 16777216 := by omega
    have heq : a * 16777216 + b * 65536 + c * 256 + d =
        (b * 65536 + c * 256 + d) + 16777216 * a := by omega
    rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hb : (a * 16777216 + b * 65536 + c * 256 + d) / 65536 % 256 = b := by
    have hrem : c * 256 + d < 65536 := by omega
    have heq : a * 16777216 + b * 65536 + c * 256 + d =
        (c * 256 + d) + 65536 * (b + 256 * a) := by omega
    rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem, Nat.zero_add,
      Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hc : (a * 16777216 + b * 65536 + c * 256 + d) / 256 % 256 = c := by
    have hrem : d < 256 := by omega
    have heq : a * 16777216 + b * 65536 + c * 256 + d =
        d + 256 * (c + 256 * (a * 256 + b)) := by omega
    rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem, Nat.zero_add,
      Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hd : (a * 16777216 + b * 65536 + c * 256 + d) % 256 = d := by
    have heq : a * 16777216 + b * 65536 + c * 256 + d =
        d + 256 * (a * 65536 + b * 256 + c) := by omega
    rw [heq, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ha, hb, hc, hd]

theorem validateCidr_prefix_gt_32 (c : CidrBlock) (haddr : isValidAddr c.addr = true)
    (hpref : 32 < c.«prefix») :
    validateCidr c = CidrStatus.invalidPrefix := by
  simp [validateCidr, haddr, hpref]

theorem validateCidr_nonzero_host (c : CidrBlock) (haddr : isValidAddr c.addr = true)
    (hpref : c.«prefix» ≤ 32) (hhost : toU32 c.addr % blockSize c.«prefix» ≠ 0) :
    validateCidr c = CidrStatus.nonZeroHostBits := by
  have hnot : ¬ c.«prefix» > 32 := Nat.not_lt.mpr hpref
  simp [validateCidr, haddr, hnot, hhost]

theorem evaluate_valid_range (input : SpecInput)
    (hvalid : (evaluate input).primaryStatus = CidrStatus.valid) :
    let out := evaluate input
    out.networkU32 ≤ out.broadcastU32 ∧
    out.broadcastU32 + 1 = out.networkU32 + out.size ∧
    1 ≤ out.size ∧
    out.size ≤ 4294967296 ∧
    out.broadcastU32 < 4294967296 ∧
    out.network = input.primary.addr := by
  have hprim : validateCidr input.primary = CidrStatus.valid := by
    rw [← evaluate_primaryStatus input]
    exact hvalid
  rcases validateCidr_valid_parts input.primary hprim with ⟨haddr, hpref, hmod⟩
  have hlt : toU32 input.primary.addr < 4294967296 := toU32_lt_pow32 input.primary.addr haddr
  have hsz_pos : 1 ≤ blockSize input.primary.«prefix» := blockSize_pos input.primary.«prefix»
  have hsz_le : blockSize input.primary.«prefix» ≤ 4294967296 :=
    blockSize_le_max input.primary.«prefix» hpref
  have hmul : 2 ^ input.primary.«prefix» * blockSize input.primary.«prefix» = 4294967296 :=
    pow2_mul_blockSize input.primary.«prefix» hpref
  have hdiv : toU32 input.primary.addr =
      blockSize input.primary.«prefix» * (toU32 input.primary.addr / blockSize input.primary.«prefix») := by
    have hdm := Nat.div_add_mod (toU32 input.primary.addr) (blockSize input.primary.«prefix»)
    omega
  have hq : toU32 input.primary.addr / blockSize input.primary.«prefix» < 2 ^ input.primary.«prefix» :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact hlt)
  have hsum_le : toU32 input.primary.addr + blockSize input.primary.«prefix» ≤ 4294967296 := by
    have hq1 : toU32 input.primary.addr / blockSize input.primary.«prefix» + 1 ≤ 2 ^ input.primary.«prefix» :=
      hq
    have hmul_le : (toU32 input.primary.addr / blockSize input.primary.«prefix» + 1) *
        blockSize input.primary.«prefix» ≤
        2 ^ input.primary.«prefix» * blockSize input.primary.«prefix» :=
      Nat.mul_le_mul_right _ hq1
    rw [Nat.add_mul, Nat.one_mul, hmul] at hmul_le
    rw [Nat.mul_comm] at hdiv
    omega
  have hfrom : fromU32 (toU32 input.primary.addr) = input.primary.addr :=
    fromU32_toU32 input.primary.addr haddr
  simp only [evaluate, hprim, beq_self_eq_true, ite_true, cidrNetU32, cidrBcastU32]
  refine ⟨by omega, by omega, hsz_pos, hsz_le, by omega, hfrom⟩

theorem evaluate_contains_network_addr (input : SpecInput)
    (hvalid : (evaluate input).primaryStatus = CidrStatus.valid)
    (hsame : input.probeIp = input.primary.addr) :
    (evaluate input).containsProbe = true := by
  have hprim : validateCidr input.primary = CidrStatus.valid := by
    rw [← evaluate_primaryStatus input]
    exact hvalid
  rcases validateCidr_valid_parts input.primary hprim with ⟨haddr, _, _⟩
  have hsz_pos : 1 ≤ blockSize input.primary.«prefix» := blockSize_pos input.primary.«prefix»
  simp only [evaluate, hprim, beq_self_eq_true, ite_true, hsame, validateAddr, haddr,
    cidrNetU32, cidrBcastU32, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.le_refl _, by omega⟩

theorem evaluate_slash32_contains_iff (input : SpecInput)
    (hvalid : (evaluate input).primaryStatus = CidrStatus.valid)
    (hprobe : (evaluate input).probeStatus = AddrStatus.valid)
    (h32 : input.primary.«prefix» = 32) :
    (evaluate input).containsProbe = true ↔ input.probeIp = input.primary.addr := by
  have hprim : validateCidr input.primary = CidrStatus.valid := by
    rw [← evaluate_primaryStatus input]
    exact hvalid
  have hprobeV : validateAddr input.probeIp = AddrStatus.valid := by
    rw [← evaluate_probeStatus input]
    exact hprobe
  have hprobeAddr : isValidAddr input.probeIp = true := by
    unfold validateAddr at hprobeV
    split at hprobeV
    · assumption
    · cases hprobeV
  rcases validateCidr_valid_parts input.primary hprim with ⟨hprimAddr, _, _⟩
  have hbs : blockSize input.primary.«prefix» = 1 := by
    simp [blockSize, h32]
  simp only [evaluate, hprim, hprobeV, beq_self_eq_true, ite_true, cidrNetU32, cidrBcastU32, hbs]
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hle1, hle2⟩
    have hu : toU32 input.probeIp = toU32 input.primary.addr := by omega
    have hfrom := congrArg fromU32 hu
    rw [fromU32_toU32 input.probeIp hprobeAddr, fromU32_toU32 input.primary.addr hprimAddr] at hfrom
    exact hfrom
  · intro heq
    rw [heq]
    exact ⟨Nat.le_refl _, by omega⟩

theorem evaluate_overlaps_symmetric (a b : CidrBlock) (p : Ipv4Addr) :
    (evaluate { primary := a, other := b, probeIp := p }).overlapsOther =
    (evaluate { primary := b, other := a, probeIp := p }).overlapsOther := by
  unfold evaluate
  cases ha : validateCidr a <;> cases hb : validateCidr b <;> simp [Bool.and_comm]

theorem evaluate_overlaps_refl (a : CidrBlock) (p : Ipv4Addr)
    (hvalid : validateCidr a = CidrStatus.valid) :
    (evaluate { primary := a, other := a, probeIp := p }).overlapsOther = true := by
  have hsz_pos : 1 ≤ blockSize a.«prefix» := blockSize_pos a.«prefix»
  simp only [evaluate, hvalid, beq_self_eq_true, ite_true, cidrNetU32, cidrBcastU32]
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by omega⟩

/-- The probe address is valid exactly when each of its four numbers fits into a byte. -/
theorem evaluate_probe_valid_iff (input : SpecInput) :
    (evaluate input).probeStatus = AddrStatus.valid ↔
      input.probeIp.a ≤ 255 ∧ input.probeIp.b ≤ 255 ∧
        input.probeIp.c ≤ 255 ∧ input.probeIp.d ≤ 255 := by
  rw [evaluate_probeStatus, ← isValidAddr_iff]
  cases h : isValidAddr input.probeIp <;> simp [validateAddr, h]

/-- Containment holds exactly when `primary` and `probeIp` are valid and `toU32 probeIp` lies in `[networkU32, broadcastU32]`. -/
theorem evaluate_containsProbe_iff (input : SpecInput) :
    (evaluate input).containsProbe = true ↔
      (evaluate input).primaryStatus = CidrStatus.valid ∧
      (evaluate input).probeStatus = AddrStatus.valid ∧
      (evaluate input).networkU32 ≤ toU32 input.probeIp ∧
      toU32 input.probeIp ≤ (evaluate input).broadcastU32 := by
  unfold evaluate
  dsimp only
  cases hprim : validateCidr input.primary <;>
    simp [cidrNetU32, cidrBcastU32, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- An invalid probe address is never contained in `primary`. -/
theorem evaluate_containsProbe_invalid_probe (input : SpecInput)
    (hinvalid : (evaluate input).probeStatus ≠ AddrStatus.valid) :
    (evaluate input).containsProbe = false := by
  cases h : (evaluate input).containsProbe
  · rfl
  · exfalso
    exact hinvalid ((evaluate_containsProbe_iff input).mp h).2.1

/-- Overlap holds exactly when `primary` and `other` are valid and their 32-bit ranges intersect. -/
theorem evaluate_overlapsOther_iff (input : SpecInput) :
    (evaluate input).overlapsOther = true ↔
      (evaluate input).primaryStatus = CidrStatus.valid ∧
      (evaluate input).otherStatus = CidrStatus.valid ∧
      (evaluate input).networkU32 ≤ cidrBcastU32 input.other ∧
      cidrNetU32 input.other ≤ (evaluate input).broadcastU32 := by
  unfold evaluate
  dsimp only
  cases hprim : validateCidr input.primary <;>
    simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- An invalid `primary` block zeros the derived range and disables containment and overlap. -/
theorem evaluate_invalid_primary (input : SpecInput)
    (hinvalid : (evaluate input).primaryStatus ≠ CidrStatus.valid) :
    let out := evaluate input
    out.network = zeroAddr ∧
    out.networkU32 = 0 ∧
    out.broadcast = zeroAddr ∧
    out.broadcastU32 = 0 ∧
    out.size = 0 ∧
    out.containsProbe = false ∧
    out.overlapsOther = false := by
  have hprim : validateCidr input.primary ≠ CidrStatus.valid := by
    rw [← evaluate_primaryStatus input]
    exact hinvalid
  simp [evaluate, hprim]

end Specs.Ipv4Cidr
