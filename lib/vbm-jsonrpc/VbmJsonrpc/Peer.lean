module

public import VbmJsonrpc.Types
/-! # `VbmJsonrpc.Peer`: sans-I/O bounded peer state machine

Tracks outstanding requests in a bounded table:
- `maxPending`: named capacity limit; sending when full is refused with `PeerError.tableFull`.
- No duplicate `id` among outstanding requests (`PeerError.duplicateId`); `RpcId.null` is refused for outbound requests (`PeerError.nullIdNotAllowed`).
- `step : Peer → PeerEvent → Except PeerError (Peer × List PeerEffect)`:
  - `sendRequest id method params`: inserts `(id, method, tick)` into `pending`, emits `sendMessage`.
  - `recvResponse resp`: matches `resp.id` in `pending`, removes it, emits `deliverResponse`; if not found, emits `protocolError` or refuses with `unknownResponseId`.
  - `cancelRequest id`: removes `id` if pending, emits `sendCancel`.
  - `tick now`: expires entries with `now - sentAt ≥ timeoutTicks`, emitting `timeoutRequest` for each.
-/
namespace VbmJsonrpc

@[expose] public section

structure PendingEntry where
  id     : RpcId
  method : String
  sentAt : Nat
  deriving DecidableEq, Repr, Inhabited

structure PeerConfig where
  maxPending   : Nat := 64
  timeoutTicks : Nat := 100
  deriving DecidableEq, Repr, Inhabited

structure Peer where
  config  : PeerConfig
  now     : Nat := 0
  pending : List PendingEntry := []
  deriving DecidableEq, Repr, Inhabited

inductive PeerEvent where
  | sendRequest (method : String) (params : Option Params) (id : RpcId)
  | recvResponse (resp : Response)
  | cancelRequest (id : RpcId)
  | tick (delta : Nat)
  deriving Repr, Inhabited, BEq

inductive PeerEffect where
  | sendMessage (msg : Message)
  | deliverResponse (method : String) (resp : Response)
  | timeoutRequest (id : RpcId) (method : String)
  deriving Repr, Inhabited, BEq

inductive PeerError where
  | tableFull
  | duplicateId
  | nullIdNotAllowed
  | unknownResponseId
  deriving DecidableEq, Repr, Inhabited

def Peer.hasId (p : Peer) (id : RpcId) : Bool :=
  p.pending.any (fun e => e.id == id)

def removeFirstById (id : RpcId) : List PendingEntry → Option (PendingEntry × List PendingEntry)
  | [] => none
  | e :: rest =>
    if e.id == id then some (e, rest)
    else match removeFirstById id rest with
      | none => none
      | some (found, rest') => some (found, e :: rest')

def step (p : Peer) (ev : PeerEvent) : Except PeerError (Peer × List PeerEffect) :=
  match ev with
  | .sendRequest method params id =>
    if id == .null then .error .nullIdNotAllowed
    else if p.hasId id then .error .duplicateId
    else if p.pending.length >= p.config.maxPending then .error .tableFull
    else
      let entry : PendingEntry := { id := id, method := method, sentAt := p.now }
      let msg : Message := .request { method := method, params := params, id := id }
      .ok ({ p with pending := p.pending ++ [entry] }, [.sendMessage msg])
  | .recvResponse resp =>
    match removeFirstById resp.id p.pending with
    | none => .error .unknownResponseId
    | some (entry, rest) =>
      .ok ({ p with pending := rest }, [.deliverResponse entry.method resp])
  | .cancelRequest id =>
    match removeFirstById id p.pending with
    | none => .ok (p, [])
    | some (_, rest) =>
      let notif : Message := .notification {
        method := "$/cancelRequest"
        params := some (.obj [("id", match id with
          | .str s => .str s
          | .num n => .num n
          | .null => .null)])
      }
      .ok ({ p with pending := rest }, [.sendMessage notif])
  | .tick delta =>
    let now' := p.now + delta
    let (expired, kept) := p.pending.partition (fun e => now' - e.sentAt >= p.config.timeoutTicks)
    let effects := expired.map (fun e => PeerEffect.timeoutRequest e.id e.method)
    .ok ({ p with now := now', pending := kept }, effects)

end

end VbmJsonrpc
