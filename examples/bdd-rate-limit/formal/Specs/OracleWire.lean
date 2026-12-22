import Lean.Data.Json

namespace Specs.OracleWire

open Lean (Json)

def maxSafeInt : Nat := 9007199254740991

def checkSafeNat (field : String) (v : Nat) : Except String Unit :=
  if v ≤ maxSafeInt then
    Except.ok ()
  else
    Except.error s!"field '{field}' exceeds MAX_SAFE_INT ({maxSafeInt})"

/-- The longest number token the oracle reads. A JSON-safe integer has at most 16 digits, and
parsing time grows with the square of the length. -/
def maxNumberDigits : Nat := 64

/-- Lean decodes each invalid UTF-8 sequence in a request to this character. -/
private def replacementChar : Char := '\uFFFD'

private def invalidUtf8 : Except String Unit :=
  Except.error "invalid UTF-8 in request; write a genuine U+FFFD as the escape \\ufffd"

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then
    some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then
    some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then
    some (c.toNat - 'A'.toNat + 10)
  else
    none

private def parseHex4 (a b c d : Char) : Option Nat := do
  let n1 ← hexDigitVal a
  let n2 ← hexDigitVal b
  let n3 ← hexDigitVal c
  let n4 ← hexDigitVal d
  pure (n1 * 4096 + n2 * 256 + n3 * 16 + n4)

private def isHighSurrogate (cp : Nat) : Bool :=
  0xD800 ≤ cp && cp ≤ 0xDBFF

private def isLowSurrogate (cp : Nat) : Bool :=
  0xDC00 ≤ cp && cp ≤ 0xDFFF

private inductive ScanMode where
  | top
  | str
  | numAfterMinus
  | numBody (digits : Nat)

private def scanTokens (allowSigned : Bool) (mode : ScanMode) (chars : List Char) :
    Except String Unit :=
  match chars with
  | [] =>
      match mode with
      | .numAfterMinus => Except.error "trailing '-' in number token"
      | .str => Except.error "unterminated string literal"
      | _ => Except.ok ()
  | c :: rest =>
      match mode with
      | .top =>
          if c == '"' then
            scanTokens allowSigned .str rest
          else if c == '-' then
            if allowSigned then
              scanTokens allowSigned .numAfterMinus rest
            else
              Except.error "negative or '-0' integer token is not allowed"
          else if c.isDigit then
            scanTokens allowSigned (.numBody 1) rest
          else if c == replacementChar then
            invalidUtf8
          else
            scanTokens allowSigned .top rest
      | .str =>
          if c == replacementChar then
            invalidUtf8
          else if 0xD800 ≤ c.toNat && c.toNat ≤ 0xDFFF then
            Except.error "unpaired surrogate code point in JSON string"
          else if c == '\\' then
            match rest with
            | 'u' :: d1 :: d2 :: d3 :: d4 :: afterHex =>
                match parseHex4 d1 d2 d3 d4 with
                | none => Except.error "invalid \\uXXXX escape in JSON string"
                | some cp =>
                    if isLowSurrogate cp then
                      Except.error "unpaired low UTF-16 surrogate escape in JSON string"
                    else if isHighSurrogate cp then
                      match afterHex with
                      | '\\' :: 'u' :: e1 :: e2 :: e3 :: e4 :: afterPair =>
                          match parseHex4 e1 e2 e3 e4 with
                          | some lo =>
                              if isLowSurrogate lo then
                                scanTokens allowSigned .str afterPair
                              else
                                Except.error "unpaired high UTF-16 surrogate escape in JSON string"
                          | none => Except.error "invalid trailing \\uXXXX surrogate escape"
                      | _ => Except.error "unpaired high UTF-16 surrogate escape in JSON string"
                    else
                      scanTokens allowSigned .str afterHex
            | 'u' :: _ => Except.error "truncated \\uXXXX escape in JSON string"
            | _ :: afterEsc => scanTokens allowSigned .str afterEsc
            | [] => Except.error "trailing '\\' in JSON string"
          else if c == '"' then
            scanTokens allowSigned .top rest
          else
            scanTokens allowSigned .str rest
      | .numAfterMinus =>
          if c == '0' then
            Except.error "'-0' or '-0...' integer token is not allowed"
          else if c.isDigit then
            scanTokens allowSigned (.numBody 1) rest
          else
            Except.error "invalid '-' outside string literal"
      | .numBody digits =>
          if c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-' then
            Except.error s!"non-canonical integer number token containing '{c}'"
          else if c.isDigit then
            if digits < maxNumberDigits then
              scanTokens allowSigned (.numBody (digits + 1)) rest
            else
              Except.error s!"number token longer than {maxNumberDigits} digits"
          else if c == '"' then
            scanTokens allowSigned .str rest
          else if c == replacementChar then
            invalidUtf8
          else
            scanTokens allowSigned .top rest
termination_by chars.length

def validateRawNumberTokens (allowSigned : Bool) (raw : String) : Except String Unit :=
  scanTokens allowSigned .top raw.toList

def checkExactKeys (ctx : String) (expected : List String) (j : Json) : Except String Unit := do
  let obj ← j.getObj?
  let entries := obj.toList
  for (k, _) in entries do
    unless expected.contains k do
      throw s!"{ctx}: unknown field '{k}'"
  for reqKey in expected do
    unless entries.any (fun (k, _) => k == reqKey) do
      throw s!"{ctx}: missing required field '{reqKey}'"

def getObjField (ctx : String) (field : String) (j : Json) : Except String Json := do
  let obj ← j.getObj?
  match obj.toList.find? (fun (k, _) => k == field) with
  | some (_, v) => pure v
  | none => throw s!"{ctx}: missing required field '{field}'"

def requireStrField (ctx : String) (field : String) (j : Json) : Except String Unit := do
  let val ← getObjField ctx field j
  match val with
  | .str _ => pure ()
  | _ => throw s!"{ctx}.{field}: expected JSON string"

def getArrElems (ctx : String) (j : Json) : Except String (List Json) := do
  match j with
  | .arr elems => pure elems.toList
  | _ => throw s!"{ctx}: expected JSON array"

end Specs.OracleWire
