module

public import VbmMcp.Types
public import VbmJsonrpc.Peer
/-! # `VbmMcp.Client`: sans-I/O MCP client profile state machine

Enforces:
- Legacy lifecycle gating (`uninitialized -> initializing -> ready -> closed`),
- Modern per-request stateless mode (`2026-07-28`),
- Capability gating (`tools/*`, `resources/*`, `prompts/*` require advertised server capability),
- Bounded pending requests via `VbmJsonrpc.Peer` and bounded multi-round-trip continuations (`maxRoundTrips`).
-/
namespace VbmMcp

@[expose] public section

structure ClientState where
  config        : ClientConfig := {}
  era           : ProtocolEra := .legacy
  phase         : SessionPhase := .uninitialized
  protocolVer   : String := "2025-06-18"
  clientCaps    : ClientCapabilities := {}
  serverCaps    : ServerCapabilities := {}
  roundTrips    : Nat := 0
  peer          : VbmJsonrpc.Peer
  deriving DecidableEq, Repr, Inhabited

def ClientState.init (cfg : ClientConfig := {}) (era : ProtocolEra := .legacy) : ClientState :=
  let (ver, ph) := match era with
    | .legacy => ("2025-06-18", SessionPhase.uninitialized)
    | .modern => ("2026-07-28", SessionPhase.ready)
  { config := cfg
    era := era
    phase := ph
    protocolVer := ver
    peer := { config := { maxPending := cfg.maxPending, timeoutTicks := cfg.timeoutTicks } } }

inductive ClientEvent where
  | sendInitialize (id : VbmJsonrpc.RpcId) (clientName clientVersion : String)
  | recvInitializeResult (resp : VbmJsonrpc.Response) (negotiatedVersion : String) (caps : ServerCapabilities)
  | sendRequest (method : McpMethod) (params : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
  | recvResponse (resp : VbmJsonrpc.Response)
  | advanceRoundTrip
  | resetRoundTrip
  | cancelRequest (id : VbmJsonrpc.RpcId)
  | tick (delta : Nat)
  | close
  deriving Repr, Inhabited, BEq

inductive ClientEffect where
  | rpcEffects (effs : List VbmJsonrpc.PeerEffect)
  | sessionReady (version : String) (caps : ServerCapabilities)
  | sessionClosed
  deriving Repr, Inhabited, BEq

/-- Check whether `serverCaps` permits `method`. `initialize`, `serverDiscover`, and `ping` require no server capability. -/
def hasCapabilityFor (caps : ServerCapabilities) : McpMethod → Option String
  | .toolsList     => if caps.tools then none else some "tools"
  | .toolsCall     => if caps.tools then none else some "tools"
  | .resourcesList => if caps.resources then none else some "resources"
  | .resourcesRead => if caps.resources then none else some "resources"
  | .promptsList   => if caps.prompts then none else some "prompts"
  | .promptsGet    => if caps.prompts then none else some "prompts"
  | _              => none

def step (st : ClientState) (ev : ClientEvent) : Except McpError (ClientState × List ClientEffect) :=
  match ev with
  | .close =>
    if st.phase == .closed then .error .sessionClosed
    else .ok ({ st with phase := .closed }, [.sessionClosed])
  | .sendInitialize id clientName clientVersion =>
    if st.phase == .closed then .error .sessionClosed
    else if st.phase != .uninitialized then .error .alreadyInitialized
    else
      let params := VbmJsonrpc.Params.obj [
        ("protocolVersion", .str st.protocolVer),
        ("clientInfo", .obj [("name", .str clientName), ("version", .str clientVersion)])
      ]
      match VbmJsonrpc.step st.peer (.sendRequest "initialize" (some params) id) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) =>
        .ok ({ st with phase := .initializing, peer := peer' }, [.rpcEffects effs])
  | .recvInitializeResult resp negotiatedVersion caps =>
    if st.phase == .closed then .error .sessionClosed
    else if st.phase != .initializing then .error .notInitialized
    else
      match negotiateVersion negotiatedVersion with
      | none => .error (.unsupportedVersion negotiatedVersion)
      | some (ver, era') =>
        match VbmJsonrpc.step st.peer (.recvResponse resp) with
        | .error e => .error (.rpcError e)
        | .ok (peer', effs) =>
          let notif : VbmJsonrpc.Message := .notification { method := "notifications/initialized", params := none }
          .ok ({ st with phase := .ready, era := era', protocolVer := ver, serverCaps := caps, peer := peer' },
               [.rpcEffects (effs ++ [.sendMessage notif]), .sessionReady ver caps])
  | .sendRequest m params id =>
    if st.phase == .closed then .error .sessionClosed
    else if m == .initialize then .error .alreadyInitialized
    else if st.era == .legacy && st.phase != .ready then .error .notInitialized
    else
      match hasCapabilityFor st.serverCaps m with
      | some cap => .error (.missingCapability cap)
      | none =>
        match VbmJsonrpc.step st.peer (.sendRequest m.wireName params id) with
        | .error e => .error (.rpcError e)
        | .ok (peer', effs) => .ok ({ st with peer := peer' }, [.rpcEffects effs])
  | .recvResponse resp =>
    if st.phase == .closed then .error .sessionClosed
    else
      match VbmJsonrpc.step st.peer (.recvResponse resp) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) => .ok ({ st with peer := peer' }, [.rpcEffects effs])
  | .advanceRoundTrip =>
    if st.phase == .closed then .error .sessionClosed
    else if st.roundTrips >= st.config.maxRoundTrips then .error .roundTripLimitExceeded
    else .ok ({ st with roundTrips := st.roundTrips + 1 }, [])
  | .resetRoundTrip =>
    if st.phase == .closed then .error .sessionClosed
    else .ok ({ st with roundTrips := 0 }, [])
  | .cancelRequest id =>
    if st.phase == .closed then .error .sessionClosed
    else
      match VbmJsonrpc.step st.peer (.cancelRequest id) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) => .ok ({ st with peer := peer' }, [.rpcEffects effs])
  | .tick delta =>
    if st.phase == .closed then .error .sessionClosed
    else
      match VbmJsonrpc.step st.peer (.tick delta) with
      | .error e => .error (.rpcError e)
      | .ok (peer', effs) => .ok ({ st with peer := peer' }, [.rpcEffects effs])

end

end VbmMcp
