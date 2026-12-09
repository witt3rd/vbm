module

public import VbmJsonrpc.Types
public import VbmJsonrpc.Peer
/-! # `VbmMcp.Types`: Model Context Protocol client profile types, limits, and refusals

Follows `docs/spec.md` (v0.1.0):
- Dual-era support: legacy lifecycle (`uninitialized -> initializing -> ready -> closed`)
  and modern per-request stateless profile (`2026-07-28`+).
- Named limits (`ClientConfig`).
- Typed refusals (`McpError`).
-/
namespace VbmMcp

@[expose] public section

/-- Protocol era corresponding to the negotiated MCP revision. -/
inductive ProtocolEra where
  | legacy
  | modern
  deriving DecidableEq, Repr, Inhabited

/-- Pinned supported MCP protocol revisions, ordered newest-first. -/
def supportedVersions : List String :=
  ["2026-07-28", "2025-06-18", "2025-03-26", "2024-11-05"]

/-- Classify a supported version string into its protocol era, or `none` if unsupported. -/
def classifyVersion (v : String) : Option ProtocolEra :=
  if v == "2026-07-28" then some .modern
  else if v == "2025-06-18" || v == "2025-03-26" || v == "2024-11-05" then some .legacy
  else none

/-- Negotiate a mutual protocol version given the server's offered/returned version. -/
def negotiateVersion (serverVersion : String) : Option (String × ProtocolEra) :=
  match classifyVersion serverVersion with
  | some era => some (serverVersion, era)
  | none => none

/-- Client capabilities advertised during initialization/discovery. -/
structure ClientCapabilities where
  roots       : Bool := false
  sampling    : Bool := false
  elicitation : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Server capabilities tracked by the client for capability gating. -/
structure ServerCapabilities where
  tools       : Bool := false
  resources   : Bool := false
  prompts     : Bool := false
  logging     : Bool := false
  completions : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Client lifecycle phase (used in legacy era; modern starts ready once version is pinned). -/
inductive SessionPhase where
  | uninitialized
  | initializing
  | ready
  | closed
  deriving DecidableEq, Repr, Inhabited

/-- Named limits for the MCP client profile (`docs/spec.md` §3). -/
structure ClientConfig where
  maxPending    : Nat := 64
  timeoutTicks  : Nat := 100
  maxRoundTrips : Nat := 16
  maxTools      : Nat := 1024
  deriving DecidableEq, Repr, Inhabited

/-- MCP client operations supported by the pinned profile. -/
inductive McpMethod where
  | initialize
  | serverDiscover
  | toolsList
  | toolsCall
  | resourcesList
  | resourcesRead
  | promptsList
  | promptsGet
  | ping
  deriving DecidableEq, Repr, Inhabited

def McpMethod.wireName : McpMethod → String
  | .initialize     => "initialize"
  | .serverDiscover => "server/discover"
  | .toolsList      => "tools/list"
  | .toolsCall      => "tools/call"
  | .resourcesList  => "resources/list"
  | .resourcesRead  => "resources/read"
  | .promptsList    => "prompts/list"
  | .promptsGet     => "prompts/get"
  | .ping           => "ping"

/-- Typed refusal reasons for MCP client transitions (`docs/spec.md` §4). -/
inductive McpError where
  | notInitialized
  | alreadyInitialized
  | sessionClosed
  | unsupportedVersion (got : String)
  | missingCapability (cap : String)
  | roundTripLimitExceeded
  | rpcError (err : VbmJsonrpc.PeerError)
  | codecError (err : VbmJsonrpc.CodecError)
  | invalidParams (reason : String)
  deriving DecidableEq, Repr, Inhabited

end

end VbmMcp
