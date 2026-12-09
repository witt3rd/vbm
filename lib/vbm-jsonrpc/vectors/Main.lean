import VbmJsonrpc
import LeanJson.PrintBytes

open VbmJsonrpc

private def req1 : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"subtract\",\"params\":[42,23],\"id\":1}"

private def notif1 : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"params\":[1,2,3,4,5]}"

private def respOk1 : String :=
  "{\"jsonrpc\":\"2.0\",\"result\":19,\"id\":1}"

private def respErr1 : String :=
  "{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32601,\"message\":\"Method not found\"},\"id\":\"1\"}"

private def batch1 : String :=
  "[" ++ req1 ++ "," ++ notif1 ++ "]"

private def badEmptyBatch : String := "[]"
private def badVersion : String := "{\"jsonrpc\":\"1.0\",\"method\":\"foo\",\"id\":1}"
private def badBothResultError : String := "{\"jsonrpc\":\"2.0\",\"result\":1,\"error\":{\"code\":-32600,\"message\":\"Invalid Request\"},\"id\":1}"

private def checkDecodeOk (label : String) (input : String) : IO Unit := do
  match decodeBytes input.toUTF8 with
  | .error e => throw <| IO.userError s!"{label}: unexpected decode error: {repr e}"
  | .ok p =>
    let reencoded := encodeBytes p
    match decodeBytes reencoded with
    | .error e => throw <| IO.userError s!"{label}: roundtrip decode error: {repr e}"
    | .ok p2 =>
      if p != p2 then
        throw <| IO.userError s!"{label}: roundtrip mismatch"

private def checkDecodeErr (label : String) (input : String) (expected : CodecError) : IO Unit := do
  match decodeBytes input.toUTF8 with
  | .ok _ => throw <| IO.userError s!"{label}: expected error {repr expected}, got ok"
  | .error e =>
    if e != expected then
      throw <| IO.userError s!"{label}: expected error {repr expected}, got {repr e}"

def main (args : List String) : IO UInt32 := do
  let checkOnly := args.contains "--check"
  let selftest := args.contains "--selftest"
  checkDecodeOk "req1" req1
  checkDecodeOk "notif1" notif1
  checkDecodeOk "respOk1" respOk1
  checkDecodeOk "respErr1" respErr1
  checkDecodeOk "batch1" batch1
  checkDecodeErr "emptyBatch" badEmptyBatch .emptyBatch
  checkDecodeErr "badVersion" badVersion (.badVersion "1.0")
  checkDecodeErr "ambiguousResponse" badBothResultError .ambiguousResponse
  -- Negative selftest: verify a tampered payload is rejected
  if selftest then
    match decodeBytes "{\"jsonrpc\":\"2.0\",\"id\":1}".toUTF8 with
    | .error .missingResponseBody => pure ()
    | _ => throw <| IO.userError "selftest: tampered payload was not rejected"
  let _ := checkOnly
  IO.println "vbm-jsonrpc-vectors: 9 cases ok"
  pure 0
