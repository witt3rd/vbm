module

public import VbmAcp.Types
public import VbmJsonrpc.Peer
/-! # `VbmAcp.Session`: sans-I/O ACP core profile session state machine

Enforces:
- Lifecycle gating (`uninitialized -> initializing -> initialized -> sessionReady -> closed`),
- Bounded concurrent prompt turns (`inFlightPrompts ≤ config.maxInFlightPrompts`),
- Bounded pending permission requests (`pendingPermissions.length ≤ config.maxPendingPermissions`),
- Permission resolution before normal prompt completion, and clean cancellation,
- Bounded JSON-RPC pending requests via `VbmJsonrpc.Peer`.
-/
namespace VbmAcp

@[expose] public section

structure AcpState where
  config             : AcpConfig := {}
  phase              : SessionPhase := .uninitialized
  protocolVer        : Nat := 1
  clientCaps         : ClientCapabilities := {}
  agentCaps          : AgentCapabilities := {}
  activeSessionId    : Option String := none
  inFlightPrompts    : Nat := 0
  pendingPermissions : List VbmJsonrpc.RpcId := []
  peer               : VbmJsonrpc.Peer
  deriving DecidableEq, Repr, Inhabited

def AcpState.init (cfg : AcpConfig := {}) : AcpState :=
  { config := cfg
    phase := .uninitialized
    protocolVer := 1
    peer := { config := { maxPending := cfg.maxPending, timeoutTicks := cfg.timeoutTicks } } }

inductive AcpEvent where
  | sendInitialize (id : VbmJsonrpc.RpcId) (offeredVersion : Nat) (caps : ClientCapabilities)
  | recvInitializeResult (resp : VbmJsonrpc.Response) (negotiatedVersion : Nat) (caps : AgentCapabilities)
  | openSession (id : VbmJsonrpc.RpcId) (sessionId : String)
  | sendPrompt (id : VbmJsonrpc.RpcId) (promptText : String)
  | requestPermission (id : VbmJsonrpc.RpcId)
  | answerPermission (id : VbmJsonrpc.RpcId)
  | promptComplete (reason : StopReason)
  | cancelPrompt
  | recvResponse (resp : VbmJsonrpc.Response)
  | tick (delta : Nat)
  | close
  deriving Repr, Inhabited, BEq

inductive AcpEffect where
  | rpcEffects (effs : List VbmJsonrpc.PeerEffect)
  | initialized (version : Nat) (caps : AgentCapabilities)
  | sessionReady (sessionId : String)
  | promptFinished (reason : StopReason)
  | permissionAnswered (id : VbmJsonrpc.RpcId)
  | sessionClosed
  deriving Repr, Inhabited, BEq

def removePermissionId (id : VbmJsonrpc.RpcId) : List VbmJsonrpc.RpcId → Option (List VbmJsonrpc.RpcId)
  | [] => none
  | x :: xs =>
    if x == id then some xs
    else match removePermissionId id xs with
      | none => none
      | some rest => some (x :: rest)

def step (st : AcpState) (ev : AcpEvent) : Except AcpError (AcpState × List AcpEffect) :=
  match ev with
  | .close =>
    if st.phase == .closed then .error .sessionClosed
    else .ok ({ st with phase := .closed, inFlightPrompts := 0, pendingPermissions := [] }, [.sessionClosed])
  | .sendInitialize id offeredVersion caps =>
    if st.phase == .closed then .error .sessionClosed
    else if st.phase != .uninitialized then .error .alreadyInitialized
    else
      match negotiateVersion offeredVersion with
      | none => .error (.unsupportedVersion offeredVersion)
      | some ver =>
        let verPart : LeanJson.IntPart := if ver == 2 then .nz ⟨1, by decide⟩ [] else .nz ⟨0, by decide⟩ []
        let params := VbmJsonrpc.Params.obj [
          ("protocolVersion", .num ⟨false, verPart, none, none⟩)
        ]
        match VbmJsonrpc.step st.peer (.sendRequest "initialize" (some params) id) with
        | .error e => .error (.rpcError e)
        | .ok (peer', effs) =>
          .ok ({ st with phase := .initializing, protocolVer := ver, clientCaps := caps, peer := peer' }, [.rpcEffects effs])
  | .recvInitializeResult resp negotiatedVersion caps =>
    if st.phase == .closed then .error .sessionClosed
    else if st.phase != .initializing then .error .notInitialized
    else
      match negotiateVersion negotiatedVersion with
      | none => .error (.unsupportedVersion negotiatedVersion)
      | some ver =>
        match VbmJsonrpc.step st.peer (.recvResponse resp) with
        | .error e => .error (.rpcError e)
        | .ok (peer', effs) =>
          .ok ({ st with phase := .initialized, protocolVer := ver, agentCaps := caps, peer := peer' },
               [.rpcEffects effs, .initialized ver caps])
  | .openSession id sessionId =>
    if st.phase == .closed then .error .sessionClosed
    else if st.phase == .uninitialized || st.phase == .initializing then .error .notInitialized
    else
      let params := VbmJsonrpc.Params.obj [("sessionId", .str sessionId)]
      match VbmJsonrpc.step st.peer (.sendRequest "session/new" (some params) id) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) =>
        .ok ({ st with phase := .sessionReady, activeSessionId := some sessionId, peer := peer' },
             [.rpcEffects effs, .sessionReady sessionId])
  | .sendPrompt id promptText =>
    if st.phase == .closed then .error .sessionClosed
    else if st.phase == .uninitialized || st.phase == .initializing then .error .notInitialized
    else if st.phase != .sessionReady then .error .sessionNotReady
    else if st.inFlightPrompts >= st.config.maxInFlightPrompts then .error .promptAlreadyInFlight
    else
      let params := VbmJsonrpc.Params.obj [("prompt", .str promptText)]
      match VbmJsonrpc.step st.peer (.sendRequest "session/prompt" (some params) id) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) =>
        .ok ({ st with inFlightPrompts := st.inFlightPrompts + 1, peer := peer' }, [.rpcEffects effs])
  | .requestPermission id =>
    if st.phase == .closed then .error .sessionClosed
    else if st.phase != .sessionReady then .error .sessionNotReady
    else if st.inFlightPrompts == 0 then .error .noActivePrompt
    else if st.pendingPermissions.length >= st.config.maxPendingPermissions then .error .permissionLimitExceeded
    else
      .ok ({ st with pendingPermissions := st.pendingPermissions ++ [id] }, [])
  | .answerPermission id =>
    if st.phase == .closed then .error .sessionClosed
    else
      match removePermissionId id st.pendingPermissions with
      | none => .error (.unknownPermissionId id)
      | some rest => .ok ({ st with pendingPermissions := rest }, [.permissionAnswered id])
  | .promptComplete reason =>
    if st.phase == .closed then .error .sessionClosed
    else if st.inFlightPrompts == 0 then .error .noActivePrompt
    else if !st.pendingPermissions.isEmpty then .error .unresolvedPermissions
    else
      .ok ({ st with inFlightPrompts := st.inFlightPrompts - 1 }, [.promptFinished reason])
  | .cancelPrompt =>
    if st.phase == .closed then .error .sessionClosed
    else if st.inFlightPrompts == 0 then .error .noActivePrompt
    else
      let notif : VbmJsonrpc.Message := .notification { method := "session/cancel", params := none }
      .ok ({ st with inFlightPrompts := 0, pendingPermissions := [] },
           [.rpcEffects [.sendMessage notif], .promptFinished .cancelled])
  | .recvResponse resp =>
    if st.phase == .closed then .error .sessionClosed
    else
      match VbmJsonrpc.step st.peer (.recvResponse resp) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) => .ok ({ st with peer := peer' }, [.rpcEffects effs])
  | .tick delta =>
    if st.phase == .closed then .error .sessionClosed
    else
      match VbmJsonrpc.step st.peer (.tick delta) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) => .ok ({ st with peer := peer' }, [.rpcEffects effs])

end

end VbmAcp
