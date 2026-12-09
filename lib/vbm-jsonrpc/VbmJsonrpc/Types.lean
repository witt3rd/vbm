module

public import LeanJson.Value
public import LeanJson.Policy
/-! # `VbmJsonrpc.Types`: JSON-RPC 2.0 core types

JSON-RPC 2.0 Specification (2010-03-26, frozen):
- Section 2: `"jsonrpc": "2.0"` version string (exact).
- Section 4: Request (`method`, optional `params`, optional `id`) and Notification (request without `id`).
  `id` MUST be String, Number (SHOULD NOT contain fractional parts), or Null; we represent `RpcId` as `str`, `num`, or `null`.
  `params` if present MUST be Structured (Object or Array).
- Section 5: Response (`result` XOR `error`, plus required `id` which is `RpcId`).
- Section 5.1: Error object (`code` : Int, `message` : String, optional `data` : LeanJson.Value).
  Reserved error codes: Parse error (-32700), Invalid Request (-32600), Method not found (-32601),
  Invalid params (-32602), Internal error (-32603), Server error (-32099..-32000).
-/
namespace VbmJsonrpc

@[expose] public section

/-- JSON-RPC 2.0 protocol version string. -/
def jsonrpcVersion : String := "2.0"

/-- Request/Response identifier (`String`, `Number`, or `Null` per JSON-RPC 2.0 §4, §5). -/
inductive RpcId where
  | str (s : String)
  | num (n : LeanJson.Number)
  | null
  deriving DecidableEq, Repr, Inhabited

/-- Structured parameters (`Array` or `Object` per JSON-RPC 2.0 §4.2). -/
inductive Params where
  | arr (xs : List LeanJson.Value)
  | obj (ms : List (String × LeanJson.Value))
  deriving Repr, Inhabited, BEq

def Params.toValue : Params → LeanJson.Value
  | .arr xs => .arr xs
  | .obj ms => .obj ms

/-- Standard JSON-RPC 2.0 error codes (§5.1). -/
inductive ErrorCode where
  | parseError
  | invalidRequest
  | methodNotFound
  | invalidParams
  | internalError
  | serverError (code : Int)
  | applicationError (code : Int)
  deriving DecidableEq, Repr, Inhabited

def ErrorCode.toInt : ErrorCode → Int
  | .parseError => -32700
  | .invalidRequest => -32600
  | .methodNotFound => -32601
  | .invalidParams => -32602
  | .internalError => -32603
  | .serverError c => c
  | .applicationError c => c

def ErrorCode.ofInt (c : Int) : ErrorCode :=
  if c == -32700 then .parseError
  else if c == -32600 then .invalidRequest
  else if c == -32601 then .methodNotFound
  else if c == -32602 then .invalidParams
  else if c == -32603 then .internalError
  else if -32099 ≤ c && c ≤ -32000 then .serverError c
  else .applicationError c

def ErrorCode.isReserved (c : Int) : Bool :=
  c == -32700 || c == -32600 || c == -32601 || c == -32602 || c == -32603 || (-32099 ≤ c && c ≤ -32000)

/-- JSON-RPC 2.0 Error object (§5.1). -/
structure RpcError where
  code    : Int
  message : String
  data    : Option LeanJson.Value := none
  deriving Repr, Inhabited, BEq

/-- JSON-RPC 2.0 Request object (§4). -/
structure Request where
  method : String
  params : Option Params := none
  id     : RpcId
  deriving Repr, Inhabited, BEq

/-- JSON-RPC 2.0 Notification object (§4.1): a Request without an `id` member. -/
structure Notification where
  method : String
  params : Option Params := none
  deriving Repr, Inhabited, BEq

/-- JSON-RPC 2.0 Response object (§5): `result` XOR `error`, with `id`. -/
inductive ResponseBody where
  | ok  (result : LeanJson.Value)
  | err (error  : RpcError)
  deriving Repr, Inhabited, BEq

structure Response where
  body : ResponseBody
  id   : RpcId
  deriving Repr, Inhabited, BEq

/-- A classified single JSON-RPC 2.0 message. -/
inductive Message where
  | request      (req : Request)
  | notification (notif : Notification)
  | response     (resp : Response)
  deriving Repr, Inhabited, BEq

/-- A JSON-RPC 2.0 payload: single message or batch (§6). -/
inductive Payload where
  | single (msg : Message)
  | batch  (msgs : List Message)
  deriving Repr, Inhabited, BEq

/-- Typed codec refusal reasons. -/
inductive CodecError where
  | parseError (e : LeanJson.Error)
  | notAnObject
  | emptyBatch
  | missingVersion
  | badVersion (got : String)
  | missingMethod
  | badMethod
  | badParams
  | badId
  | missingId
  | ambiguousResponse
  | missingResponseBody
  | badErrorObject
  | invalidMessage
  deriving DecidableEq, Repr, Inhabited

end

end VbmJsonrpc
