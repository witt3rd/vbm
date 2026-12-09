module

public import VbmJsonrpc.Types
public import VbmJsonrpc.Wire
public import LeanJson.Parse
public import LeanJson.PrintBytes
/-! # `VbmJsonrpc.Codec`: JSON-RPC 2.0 classification, decoding, and encoding

Total, deterministic classification and encoding over `LeanJson.Value` and raw bytes (`ByteArray`).
- `decodeValue` classifies any `LeanJson.Value` as a `Message` or refuses with `CodecError`.
- `encodeMessage` encodes any `Message` to a canonical `LeanJson.Value`.
- `decodePayload` / `encodePayload` handle single messages and non-empty batches (§6).
- `decodeBytes` / `encodeBytes` compose with `LeanJson.parseFast` / `LeanJson.printBytes`.
-/
namespace VbmJsonrpc

@[expose] public section

def decodeId (v : LeanJson.Value) : Except CodecError RpcId :=
  match v with
  | .str s => .ok (.str s)
  | .num n => .ok (.num n)
  | .null => .ok .null
  | _ => .error .badId

def encodeId : RpcId → LeanJson.Value
  | .str s => .str s
  | .num n => .num n
  | .null => .null

def decodeParams (v : LeanJson.Value) : Except CodecError Params :=
  match v with
  | .arr xs => .ok (.arr xs)
  | .obj ms => .ok (.obj ms)
  | _ => .error .badParams

def decodeErrorObject (v : LeanJson.Value) : Except CodecError RpcError :=
  match v with
  | .obj ms =>
    match lookupOpt ms "code", lookupOpt ms "message" with
    | some (.num n), some (.str msg) =>
      match numberToInt? n with
      | some c => .ok { code := c, message := msg, data := lookupOpt ms "data" }
      | none => .error .badErrorObject
    | _, _ => .error .badErrorObject
  | _ => .error .badErrorObject

def encodeErrorObject (e : RpcError) : LeanJson.Value :=
  let base := [("code", LeanJson.Value.num (intToNumber e.code)), ("message", LeanJson.Value.str e.message)]
  let ms := match e.data with
    | none => base
    | some d => base ++ [("data", d)]
  .obj ms

/-- Classify and decode a single JSON-RPC 2.0 `LeanJson.Value` (§4, §5). -/
def decodeMessage (v : LeanJson.Value) : Except CodecError Message :=
  match v with
  | .obj ms =>
    match lookupOpt ms "jsonrpc" with
    | none => .error .missingVersion
    | some (.str ver) =>
      if ver != jsonrpcVersion then .error (.badVersion ver)
      else
        match lookupOpt ms "method" with
        | some (.str m) =>
          let paramsRes : Except CodecError (Option Params) := match lookupOpt ms "params" with
            | none => .ok none
            | some pv => (decodeParams pv).map some
          match paramsRes with
          | .error e => .error e
          | .ok ps =>
            match lookupOpt ms "id" with
            | none => .ok (.notification { method := m, params := ps })
            | some idv => (decodeId idv).map fun rid => .request { method := m, params := ps, id := rid }
        | some _ => .error .badMethod
        | none =>
          -- Must be a Response: requires `id` and (`result` XOR `error`)
          match lookupOpt ms "id" with
          | none => .error .missingId
          | some idv =>
            match decodeId idv with
            | .error e => .error e
            | .ok rid =>
              match lookupOpt ms "result", lookupOpt ms "error" with
              | some _, some _ => .error .ambiguousResponse
              | none, none => .error .missingResponseBody
              | some res, none => .ok (.response { body := .ok res, id := rid })
              | none, some errv =>
                (decodeErrorObject errv).map fun err => .response { body := .err err, id := rid }
    | some _ => .error .missingVersion
  | _ => .error .notAnObject

def encodeMessage : Message → LeanJson.Value
  | .request req =>
    let base := [("jsonrpc", LeanJson.Value.str jsonrpcVersion), ("method", LeanJson.Value.str req.method)]
    let withParams := match req.params with
      | none => base
      | some p => base ++ [("params", p.toValue)]
    .obj (withParams ++ [("id", encodeId req.id)])
  | .notification notif =>
    let base := [("jsonrpc", LeanJson.Value.str jsonrpcVersion), ("method", LeanJson.Value.str notif.method)]
    let withParams := match notif.params with
      | none => base
      | some p => base ++ [("params", p.toValue)]
    .obj withParams
  | .response resp =>
    let base := [("jsonrpc", LeanJson.Value.str jsonrpcVersion)]
    let withBody := match resp.body with
      | .ok res => base ++ [("result", res)]
      | .err e => base ++ [("error", encodeErrorObject e)]
    .obj (withBody ++ [("id", encodeId resp.id)])

def decodeBatch (xs : List LeanJson.Value) : Except CodecError (List Message) :=
  xs.mapM decodeMessage

def decodePayload (v : LeanJson.Value) : Except CodecError Payload :=
  match v with
  | .arr [] => .error .emptyBatch
  | .arr xs => (decodeBatch xs).map .batch
  | _ => (decodeMessage v).map .single

def encodePayload : Payload → LeanJson.Value
  | .single m => encodeMessage m
  | .batch ms => .arr (ms.map encodeMessage)

def decodeBytes (bs : ByteArray) : Except CodecError Payload :=
  match LeanJson.parseFast bs with
  | .error e => .error (.parseError e)
  | .ok v => decodePayload v

def encodeBytes (p : Payload) : ByteArray :=
  LeanJson.printBytes (encodePayload p)

end

end VbmJsonrpc
