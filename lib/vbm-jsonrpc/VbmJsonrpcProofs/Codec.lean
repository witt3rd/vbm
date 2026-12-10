module

public import VbmJsonrpc.Codec
public import VbmJsonrpcProofs.Wire
/-! # `VbmJsonrpcProofs.Codec`: classification, error codes, and encode/decode theorems -/
namespace VbmJsonrpcProofs

open VbmJsonrpc

@[expose] public section

theorem errorCode_roundtrip_parseError : ErrorCode.ofInt (ErrorCode.parseError.toInt) = .parseError := rfl
theorem errorCode_roundtrip_invalidRequest : ErrorCode.ofInt (ErrorCode.invalidRequest.toInt) = .invalidRequest := rfl
theorem errorCode_roundtrip_methodNotFound : ErrorCode.ofInt (ErrorCode.methodNotFound.toInt) = .methodNotFound := rfl
theorem errorCode_roundtrip_invalidParams : ErrorCode.ofInt (ErrorCode.invalidParams.toInt) = .invalidParams := rfl
theorem errorCode_roundtrip_internalError : ErrorCode.ofInt (ErrorCode.internalError.toInt) = .internalError := rfl

theorem reserved_codes_are_reserved :
    ErrorCode.isReserved (-32700) = true ∧
    ErrorCode.isReserved (-32600) = true ∧
    ErrorCode.isReserved (-32601) = true ∧
    ErrorCode.isReserved (-32602) = true ∧
    ErrorCode.isReserved (-32603) = true ∧
    ErrorCode.isReserved (-32000) = true ∧
    ErrorCode.isReserved (-32099) = true := by
  decide

theorem decodeMessage_nonobject_refused (v : LeanJson.Value) (h : ∀ ms, v ≠ .obj ms) :
    decodeMessage v = .error .notAnObject := by
  cases v <;> simp_all [decodeMessage]

theorem decodePayload_empty_batch_refused :
    decodePayload (.arr []) = .error .emptyBatch := rfl

theorem decodeMessage_missing_version (ms : List (String × LeanJson.Value))
    (h : lookupOpt ms "jsonrpc" = none) :
    decodeMessage (.obj ms) = .error .missingVersion := by
  simp [decodeMessage, h]

theorem decodeMessage_bad_version (ms : List (String × LeanJson.Value)) (ver : String)
    (h : lookupOpt ms "jsonrpc" = some (.str ver)) (hne : ver ≠ jsonrpcVersion) :
    decodeMessage (.obj ms) = .error (.badVersion ver) := by
  simp [decodeMessage, h, bne_iff_ne, hne]

theorem decodeMessage_encodeMessage_request (req : Request) :
    decodeMessage (encodeMessage (.request req)) = .ok (.request req) := by
  cases req with
  | mk m ps rid =>
    cases ps with
    | none =>
      cases rid <;> simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion, decodeId, encodeId, Except.map]
    | some p =>
      cases p with
      | arr xs =>
        cases rid <;> simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion, decodeId, encodeId, decodeParams, Params.toValue, Except.map]
      | obj ms =>
        cases rid <;> simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion, decodeId, encodeId, decodeParams, Params.toValue, Except.map]

theorem decodeMessage_encodeMessage_notification (notif : Notification) :
    decodeMessage (encodeMessage (.notification notif)) = .ok (.notification notif) := by
  cases notif with
  | mk m ps =>
    cases ps with
    | none =>
      simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion]
    | some p =>
      cases p with
      | arr xs =>
        simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion, decodeParams, Params.toValue, Except.map]
      | obj ms =>
        simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion, decodeParams, Params.toValue, Except.map]

theorem decodeErrorObject_encodeErrorObject (e : RpcError) :
    decodeErrorObject (encodeErrorObject e) = .ok e := by
  cases e with
  | mk c m d =>
    cases d with
    | none =>
      simp [encodeErrorObject, decodeErrorObject, lookupOpt, numberToInt?_intToNumber]
    | some dv =>
      simp [encodeErrorObject, decodeErrorObject, lookupOpt, numberToInt?_intToNumber]

theorem decodeMessage_encodeMessage_response (resp : Response) :
    decodeMessage (encodeMessage (.response resp)) = .ok (.response resp) := by
  cases resp with
  | mk body rid =>
    cases body with
    | ok res =>
      cases rid <;> simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion, decodeId, encodeId]
    | err e =>
      cases rid <;> simp [encodeMessage, decodeMessage, lookupOpt, jsonrpcVersion, decodeId, encodeId, decodeErrorObject_encodeErrorObject, Except.map]

theorem decodeMessage_encodeMessage (msg : Message) :
    decodeMessage (encodeMessage msg) = .ok msg := by
  cases msg with
  | request req => exact decodeMessage_encodeMessage_request req
  | notification notif => exact decodeMessage_encodeMessage_notification notif
  | response resp => exact decodeMessage_encodeMessage_response resp

end

end VbmJsonrpcProofs
