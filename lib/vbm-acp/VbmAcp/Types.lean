module

public import VbmJsonrpc.Types
public import VbmJsonrpc.Peer
/-! # `VbmAcp.Types`: Agent Client Protocol core profile types, limits, and refusals

Follows `docs/spec.md` (v0.1.0):
- Version negotiation over pinned ACP major versions (`[2, 1]`).
- Lifecycle phases (`uninitialized -> initializing -> initialized -> sessionReady -> closed`).
- Named limits (`AcpConfig`).
- Typed refusals (`AcpError`).
-/
namespace VbmAcp

@[expose] public section

/-- Pinned supported ACP protocol major versions, ordered newest-first. -/
def supportedVersions : List Nat := [2, 1]

/-- Negotiate a mutual ACP protocol version against `supportedVersions`. -/
def negotiateVersion (offered : Nat) : Option Nat :=
  if offered == 2 then some 2
  else if offered == 1 then some 1
  else none

/-- Client capabilities advertised during `initialize`. -/
structure ClientCapabilities where
  fsReadTextFile  : Bool := false
  fsWriteTextFile : Bool := false
  terminal        : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Agent capabilities advertised in `InitializeResult`. -/
structure AgentCapabilities where
  loadSession     : Bool := false
  promptAudio     : Bool := false
  promptImage     : Bool := false
  promptContext   : Bool := false
  mcpHttp         : Bool := false
  mcpSse          : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- ACP session lifecycle phase. -/
inductive SessionPhase where
  | uninitialized
  | initializing
  | initialized
  | sessionReady
  | closed
  deriving DecidableEq, Repr, Inhabited

/-- Named limits for the ACP core profile (`docs/spec.md` §3). -/
structure AcpConfig where
  maxPending            : Nat := 64
  timeoutTicks          : Nat := 100
  maxSessions           : Nat := 16
  maxInFlightPrompts    : Nat := 1
  maxPendingPermissions : Nat := 16
  deriving DecidableEq, Repr, Inhabited

/-- ACP core profile methods. -/
inductive AcpMethod where
  | initialize
  | sessionNew
  | sessionLoad
  | sessionPrompt
  | sessionCancel
  | sessionRequestPermission
  deriving DecidableEq, Repr, Inhabited

def AcpMethod.wireName : AcpMethod → String
  | .initialize               => "initialize"
  | .sessionNew               => "session/new"
  | .sessionLoad              => "session/load"
  | .sessionPrompt            => "session/prompt"
  | .sessionCancel            => "session/cancel"
  | .sessionRequestPermission => "session/request_permission"

/-- Stop reason for a completed ACP prompt turn. -/
inductive StopReason where
  | endTurn
  | maxTokens
  | maxTurnRequests
  | refusal
  | cancelled
  deriving DecidableEq, Repr, Inhabited

/-- Typed refusal reasons for ACP core profile transitions (`docs/spec.md` §4). -/
inductive AcpError where
  | notInitialized
  | alreadyInitialized
  | sessionNotReady
  | sessionClosed
  | unsupportedVersion (got : Nat)
  | promptAlreadyInFlight
  | noActivePrompt
  | permissionLimitExceeded
  | unknownPermissionId (id : VbmJsonrpc.RpcId)
  | unresolvedPermissions
  | rpcError (err : VbmJsonrpc.PeerError)
  | codecError (err : VbmJsonrpc.CodecError)
  deriving DecidableEq, Repr, Inhabited

end

end VbmAcp
