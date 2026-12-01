import Lean.Data.Json
import Specs.OracleWire
import Specs.TokenBucket
import Specs.LeakyBucket
import Specs.Gcra
import Specs.SlidingWindow
import Specs.CircuitBreaker
import Specs.AimdBackoff
import Specs.Ipv4Cidr
import Specs.Semver
import Specs.Leb128
import Specs.Utf8Validator
import Specs.JsonPointer
import Specs.JsonMergePatch
import Specs.LamportClock
import Specs.VectorClock
import Specs.RaftVote
import Specs.TwoPhaseCommit
import Specs.LeaseLock
import Specs.SnowflakeId
import Specs.GCounter
import Specs.PnCounter
import Specs.LwwRegister
import Specs.TwoPhaseSet
import Specs.OrSet
import Specs.MvRegister
import Specs.LruCache
import Specs.LfuCache
import Specs.SmoothWrr
import Specs.EdfScheduler
import Specs.ConsistentHash
import Specs.RingBuffer
import Specs.LuhnChecksum
import Specs.HttpByteRange
import Specs.RbacPolicy
import Specs.TotpWindow
import Specs.DoubleEntryLedger
import Specs.IntervalMerge

open Lean
open Specs.OracleWire

private def validateTokenBucketKeys (j : Json) : Except String Unit := do
  checkExactKeys "payload" ["config", "requests"] j
  let cfgJson ← getObjField "payload" "config" j
  checkExactKeys "config" ["capacity", "initialTokens", "refillPerMs", "initialTimeMs"] cfgJson
  let reqsJson ← getObjField "payload" "requests" j
  let reqElems ← getArrElems "requests" reqsJson
  for (item, idx) in reqElems.zipIdx do
    checkExactKeys s!"requests[{idx}]" ["requestId", "timestampMs", "cost"] item

private def validateTokenBucketRequest
    (req : Specs.TokenBucket.OracleRequest) : Except String Specs.TokenBucket.OracleRequest := do
  checkSafeNat "config.capacity" req.config.capacity
  checkSafeNat "config.initialTokens" req.config.initialTokens
  checkSafeNat "config.refillPerMs" req.config.refillPerMs
  checkSafeNat "config.initialTimeMs" req.config.initialTimeMs
  for r in req.requests do
    checkSafeNat "request.requestId" r.requestId
    checkSafeNat "request.timestampMs" r.timestampMs
    checkSafeNat "request.cost" r.cost
  pure req

private def evalTokenBucketJson (j : Json) : Except String Json := do
  validateTokenBucketKeys j
  let req ← fromJson? (α := Specs.TokenBucket.OracleRequest) j
  let validated ← validateTokenBucketRequest req
  pure (toJson (Specs.TokenBucket.evaluate validated))

private def dispatchSpec (slug : String) (inputJson : Json) : Except String Json :=
  match slug with
  | "token-bucket" | "01-token-bucket" => evalTokenBucketJson inputJson
  | "leaky-bucket" | "02-leaky-bucket" => Specs.LeakyBucket.evalWireJson inputJson
  | "gcra" | "03-gcra" => Specs.Gcra.evalWireJson inputJson
  | "sliding-window" | "04-sliding-window" => Specs.SlidingWindow.evalWireJson inputJson
  | "circuit-breaker" | "05-circuit-breaker" => Specs.CircuitBreaker.evalWireJson inputJson
  | "aimd-backoff" | "06-aimd-backoff" => Specs.AimdBackoff.evalWireJson inputJson
  | "ipv4-cidr" | "07-ipv4-cidr" => Specs.Ipv4Cidr.evalWireJson inputJson
  | "semver" | "08-semver" => Specs.Semver.evalWireJson inputJson
  | "leb128" | "09-leb128" => Specs.Leb128.evalWireJson inputJson
  | "utf8-validator" | "10-utf8-validator" => Specs.Utf8Validator.evalWireJson inputJson
  | "json-pointer" | "11-json-pointer" => Specs.JsonPointer.evalWireJson inputJson
  | "json-merge-patch" | "12-json-merge-patch" => Specs.JsonMergePatch.evalWireJson inputJson
  | "lamport-clock" | "13-lamport-clock" => Specs.LamportClock.evalWireJson inputJson
  | "vector-clock" | "14-vector-clock" => Specs.VectorClock.evalWireJson inputJson
  | "raft-vote" | "15-raft-vote" => Specs.RaftVote.evalWireJson inputJson
  | "two-phase-commit" | "16-two-phase-commit" => Specs.TwoPhaseCommit.evalWireJson inputJson
  | "lease-lock" | "17-lease-lock" => Specs.LeaseLock.evalWireJson inputJson
  | "snowflake-id" | "18-snowflake-id" => Specs.SnowflakeId.evalWireJson inputJson
  | "g-counter" | "19-g-counter" => Specs.GCounter.evalWireJson inputJson
  | "pn-counter" | "20-pn-counter" => Specs.PnCounter.evalWireJson inputJson
  | "lww-register" | "21-lww-register" => Specs.LwwRegister.evalWireJson inputJson
  | "two-phase-set" | "22-two-phase-set" => Specs.TwoPhaseSet.evalWireJson inputJson
  | "or-set" | "23-or-set" => Specs.OrSet.evalWireJson inputJson
  | "mv-register" | "24-mv-register" => Specs.MvRegister.evalWireJson inputJson
  | "lru-cache" | "25-lru-cache" => Specs.LruCache.evalWireJson inputJson
  | "lfu-cache" | "26-lfu-cache" => Specs.LfuCache.evalWireJson inputJson
  | "smooth-wrr" | "27-smooth-wrr" => Specs.SmoothWrr.evalWireJson inputJson
  | "edf-scheduler" | "28-edf-scheduler" => Specs.EdfScheduler.evalWireJson inputJson
  | "consistent-hash" | "29-consistent-hash" => Specs.ConsistentHash.evalWireJson inputJson
  | "ring-buffer" | "30-ring-buffer" => Specs.RingBuffer.evalWireJson inputJson
  | "luhn-checksum" | "31-luhn-checksum" => Specs.LuhnChecksum.evalWireJson inputJson
  | "http-byte-range" | "32-http-byte-range" => Specs.HttpByteRange.evalWireJson inputJson
  | "rbac-policy" | "33-rbac-policy" => Specs.RbacPolicy.evalWireJson inputJson
  | "totp-window" | "34-totp-window" => Specs.TotpWindow.evalWireJson inputJson
  | "double-entry-ledger" | "35-double-entry-ledger" => Specs.DoubleEntryLedger.evalWireJson inputJson
  | "interval-merge" | "36-interval-merge" => Specs.IntervalMerge.evalWireJson inputJson
  | other => Except.error s!"unknown spec '{other}'"

private def processPayload (j : Json) : Except String Json := do
  match j with
  | .obj kvs =>
      if kvs.contains "spec" || kvs.contains "input" then
        checkExactKeys "envelope" ["spec", "input"] j
        let specJson ← getObjField "envelope" "spec" j
        let slug ← specJson.getStr?
        let inputJson ← getObjField "envelope" "input" j
        dispatchSpec slug inputJson
      else
        evalTokenBucketJson j
  | _ => Except.error "payload must be a JSON object"

private def processLine (line : String) : String :=
  let outcome : Except String Json := do
    validateRawNumberTokens false line
    let j ← Json.parse line
    processPayload j
  match outcome with
  | Except.ok out => out.compress
  | Except.error msg => (Json.mkObj [("error", toJson msg)]).compress

private partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    pure ()
  else
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      stdout.putStrLn (Json.mkObj [("error", toJson "empty request line")]).compress
      stdout.flush
    else
      stdout.putStrLn (processLine trimmed)
      stdout.flush
    loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
