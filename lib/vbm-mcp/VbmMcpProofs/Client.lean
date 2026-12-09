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

end

end VbmMcpProofs
