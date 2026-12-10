module

public import VbmMcp.Client
public import VbmJsonrpcProofs.Peer
/-! # `VbmMcpProofs.Client`: version negotiation, lifecycle gating, capability gating, and boundedness proofs -/
namespace VbmMcpProofs

open VbmMcp

@[expose] public section

theorem negotiateVersion_sound (s v : String) (era : ProtocolEra)
    (h : negotiateVersion s = some (v, era)) :
    v ∈ supportedVersions := by
  simp only [negotiateVersion, classifyVersion] at h
  by_cases h1 : s == "2026-07-28"
  · simp only [h1, ↓reduceIte] at h
    cases h
    have hs : s = "2026-07-28" := beq_iff_eq.mp h1
    simp [supportedVersions, hs]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (s == "2025-06-18" || s == "2025-03-26" || s == "2024-11-05")
    · simp only [h2, ↓reduceIte] at h
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (rfl | rfl) | rfl <;> simp [supportedVersions]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem sendRequest_closed_refused (st : ClientState) (m : McpMethod)
    (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hclosed : st.phase = .closed) :
    step st (.sendRequest m ps id) = .error .sessionClosed := by
  simp [step, hclosed]

theorem sendRequest_uninitialized_refused (st : ClientState) (m : McpMethod)
    (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hera : st.era = .legacy) (hphase : st.phase = .uninitialized) (hnotinit : m ≠ .initialize) :
    step st (.sendRequest m ps id) = .error .notInitialized := by
  have hbeq : (m == .initialize) = false := beq_false_of_ne hnotinit
  simp [step, hera, hphase, hbeq]

theorem sendInitialize_already_refused (st : ClientState) (id : VbmJsonrpc.RpcId) (cn cv : String)
    (hnotclosed : st.phase ≠ .closed) (hnotuninit : st.phase ≠ .uninitialized) :
    step st (.sendInitialize id cn cv) = .error .alreadyInitialized := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : (st.phase != .uninitialized) = true := by
    simp [bne_iff_ne, hnotuninit]
  simp [step, h1, h2]

theorem sendRequest_missing_tools_cap (st : ClientState) (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hready : st.phase = .ready) (hnocap : st.serverCaps.tools = false) :
    step st (.sendRequest .toolsCall ps id) = .error (.missingCapability "tools") := by
  simp [step, hready, hasCapabilityFor, hnocap]

theorem sendRequest_missing_toolsList_cap (st : ClientState) (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hready : st.phase = .ready) (hnocap : st.serverCaps.tools = false) :
    step st (.sendRequest .toolsList ps id) = .error (.missingCapability "tools") := by
  simp [step, hready, hasCapabilityFor, hnocap]

theorem sendRequest_missing_resourcesList_cap (st : ClientState) (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hready : st.phase = .ready) (hnocap : st.serverCaps.resources = false) :
    step st (.sendRequest .resourcesList ps id) = .error (.missingCapability "resources") := by
  simp [step, hready, hasCapabilityFor, hnocap]

theorem sendRequest_missing_resourcesRead_cap (st : ClientState) (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hready : st.phase = .ready) (hnocap : st.serverCaps.resources = false) :
    step st (.sendRequest .resourcesRead ps id) = .error (.missingCapability "resources") := by
  simp [step, hready, hasCapabilityFor, hnocap]

theorem sendRequest_missing_promptsList_cap (st : ClientState) (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hready : st.phase = .ready) (hnocap : st.serverCaps.prompts = false) :
    step st (.sendRequest .promptsList ps id) = .error (.missingCapability "prompts") := by
  simp [step, hready, hasCapabilityFor, hnocap]

theorem sendRequest_missing_promptsGet_cap (st : ClientState) (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hready : st.phase = .ready) (hnocap : st.serverCaps.prompts = false) :
    step st (.sendRequest .promptsGet ps id) = .error (.missingCapability "prompts") := by
  simp [step, hready, hasCapabilityFor, hnocap]

theorem modern_init_is_ready (cfg : ClientConfig) :
    (ClientState.init cfg .modern).phase = .ready ∧
    (ClientState.init cfg .modern).era = .modern ∧
    (ClientState.init cfg .modern).protocolVer = "2026-07-28" := by
  simp [ClientState.init]

theorem modern_ping_succeeds (cfg : ClientConfig) (ps : Option VbmJsonrpc.Params)
    (id : VbmJsonrpc.RpcId) (hne : id ≠ .null) (hpos : 0 < cfg.maxPending) :
    ∃ st' effs, step (ClientState.init cfg .modern) (.sendRequest .ping ps id) = .ok (st', effs) := by
  have hbeq : (id == .null) = false := beq_false_of_ne hne
  have hne0 : cfg.maxPending ≠ 0 := Nat.ne_of_gt hpos
  simp [ClientState.init, step, hasCapabilityFor, VbmJsonrpc.step, VbmJsonrpc.Peer.hasId, hbeq, hne0]

theorem modern_initialize_refused (cfg : ClientConfig) (id : VbmJsonrpc.RpcId) (cn cv : String) :
    step (ClientState.init cfg .modern) (.sendInitialize id cn cv) = .error .alreadyInitialized := by
  simp [ClientState.init, step]

theorem recvInitializeResult_unsupported_refused (st : ClientState) (resp : VbmJsonrpc.Response)
    (ver : String) (caps : ServerCapabilities)
    (hinit : st.phase = .initializing) (hunsup : negotiateVersion ver = none) :
    step st (.recvInitializeResult resp ver caps) = .error (.unsupportedVersion ver) := by
  simp [step, hinit, hunsup]

theorem advanceRoundTrip_limit_refused (st : ClientState)
    (hnotclosed : st.phase ≠ .closed) (hfull : st.roundTrips ≥ st.config.maxRoundTrips) :
    step st .advanceRoundTrip = .error .roundTripLimitExceeded := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  simp [step, h1, hfull]

theorem step_peer_bounded (st st' : ClientState) (ev : ClientEvent) (effs : List ClientEffect)
    (hbound : st.peer.pending.length ≤ st.peer.config.maxPending)
    (hstep : step st ev = .ok (st', effs)) :
    st'.peer.pending.length ≤ st'.peer.config.maxPending := by
  cases ev with
  | close =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hstep; exact hbound
  | sendInitialize id cn cv =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hrpc : VbmJsonrpc.step st.peer _ with
        | error e => rw [hrpc] at hstep; cases hstep
        | ok pair =>
          rw [hrpc] at hstep
          cases hstep
          exact VbmJsonrpcProofs.step_bounded st.peer pair.1 _ pair.2 hbound hrpc
  | recvInitializeResult resp ver caps =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hneg : negotiateVersion ver with
        | none => simp [hneg] at hstep
        | some nv =>
          simp only [hneg] at hstep
          cases hrpc : VbmJsonrpc.step st.peer (.recvResponse resp) with
          | error e => rw [hrpc] at hstep; cases hstep
          | ok pair =>
            rw [hrpc] at hstep
            cases hstep
            exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.recvResponse resp) pair.2 hbound hrpc
  | sendRequest m ps id =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hcap : hasCapabilityFor st.serverCaps m with
          | some cap => simp [hcap] at hstep
          | none =>
            simp only [hcap] at hstep
            cases hrpc : VbmJsonrpc.step st.peer (.sendRequest m.wireName ps id) with
            | error e => rw [hrpc] at hstep; cases hstep
            | ok pair =>
              rw [hrpc] at hstep
              cases hstep
              exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.sendRequest m.wireName ps id) pair.2 hbound hrpc
  | recvResponse resp =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer (.recvResponse resp) with
      | error e => rw [hrpc] at hstep; cases hstep
      | ok pair =>
        rw [hrpc] at hstep
        cases hstep
        exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.recvResponse resp) pair.2 hbound hrpc
  | advanceRoundTrip =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; exact hbound
  | resetRoundTrip =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hstep; exact hbound
  | cancelRequest id =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer (.cancelRequest id) with
      | error e => rw [hrpc] at hstep; cases hstep
      | ok pair =>
        rw [hrpc] at hstep
        cases hstep
        exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.cancelRequest id) pair.2 hbound hrpc
  | tick delta =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer (.tick delta) with
      | error e => rw [hrpc] at hstep; cases hstep
      | ok pair =>
        rw [hrpc] at hstep
        cases hstep
        exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.tick delta) pair.2 hbound hrpc

theorem step_roundTrips_bounded (st st' : ClientState) (ev : ClientEvent) (effs : List ClientEffect)
    (hbound : st.roundTrips ≤ st.config.maxRoundTrips)
    (hstep : step st ev = .ok (st', effs)) :
    st'.roundTrips ≤ st'.config.maxRoundTrips := by
  cases ev with
  | advanceRoundTrip =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep
        rename_i _ hlt
        dsimp only
        omega
  | resetRoundTrip =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hstep; simp
  | close =>
    simp only [step] at hstep
    split at hstep <;> cases hstep; exact hbound
  | sendInitialize _ _ _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hrpc : VbmJsonrpc.step st.peer _ with
        | error _ => rw [hrpc] at hstep; cases hstep
        | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | recvInitializeResult resp ver caps =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hneg : negotiateVersion ver with
        | none => simp [hneg] at hstep
        | some _ =>
          simp only [hneg] at hstep
          cases hrpc : VbmJsonrpc.step st.peer _ with
          | error _ => rw [hrpc] at hstep; cases hstep
          | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | sendRequest _ _ _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hcap : hasCapabilityFor _ _ with
          | some _ => rw [hcap] at hstep; cases hstep
          | none =>
            rw [hcap] at hstep
            cases hrpc : VbmJsonrpc.step st.peer _ with
            | error _ => rw [hrpc] at hstep; cases hstep
            | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | recvResponse _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer _ with
      | error _ => rw [hrpc] at hstep; cases hstep
      | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | cancelRequest _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer _ with
      | error _ => rw [hrpc] at hstep; cases hstep
      | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | tick _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer _ with
      | error _ => rw [hrpc] at hstep; cases hstep
      | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound

/-! ## Non-vacuity witnesses -/

def witnessLegacyInit : ClientState := ClientState.init {} .legacy
def witnessModernInit : ClientState := ClientState.init { maxRoundTrips := 2 } .modern
def witnessClosed : ClientState := { ClientState.init {} .legacy with phase := .closed }
def witnessReadyNoCaps : ClientState := { ClientState.init {} .legacy with phase := .ready }
def witnessInitializing : ClientState := { ClientState.init {} .legacy with phase := .initializing }
def witnessDummyResp : VbmJsonrpc.Response := { body := .ok .null, id := .str "init-1" }

example : negotiateVersion "2026-07-28" = some ("2026-07-28", .modern) := by rfl
example : negotiateVersion "1999-01-01" = none := by rfl
example : step witnessClosed (.sendRequest .ping none (.str "p1")) = .error .sessionClosed := by rfl
example : step witnessLegacyInit (.sendRequest .toolsCall none (.str "t1")) = .error .notInitialized := by rfl
example : step witnessReadyNoCaps (.sendRequest .toolsCall none (.str "t2")) = .error (.missingCapability "tools") := by rfl
example : step witnessReadyNoCaps (.sendRequest .resourcesRead none (.str "r1")) = .error (.missingCapability "resources") := by rfl
example : step witnessReadyNoCaps (.sendRequest .promptsGet none (.str "g1")) = .error (.missingCapability "prompts") := by rfl
example : step witnessModernInit (.sendInitialize (.str "i1") "c" "1.0") = .error .alreadyInitialized := by rfl
example : step witnessInitializing (.recvInitializeResult witnessDummyResp "1999-01-01" {}) = .error (.unsupportedVersion "1999-01-01") := by rfl
example : (step witnessModernInit (.sendRequest .ping none (.str "p2"))).isOk = true := by rfl

end

end VbmMcpProofs
