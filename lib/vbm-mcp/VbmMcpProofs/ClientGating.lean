module

public import VbmMcp.Client
/-! # `VbmMcpProofs.ClientGating`: capability, era, and lifecycle gating proofs with non-vacuity witnesses -/
namespace VbmMcpProofs

open VbmMcp

@[expose] public section

/-! ## Era and version negotiation -/

theorem classifyVersion_modern_iff (v : String) :
    classifyVersion v = some .modern ↔ v = "2026-07-28" := by
  constructor
  · intro h
    simp only [classifyVersion] at h
    by_cases h1 : v == "2026-07-28"
    · exact beq_iff_eq.mp h1
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h
  · rintro rfl
    rfl

theorem negotiateVersion_supported_complete (v : String) (hv : v ∈ supportedVersions) :
    ∃ era, negotiateVersion v = some (v, era) := by
  simp only [supportedVersions, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨.modern, rfl⟩
  · exact ⟨.legacy, rfl⟩
  · exact ⟨.legacy, rfl⟩
  · exact ⟨.legacy, rfl⟩

/-! ## Closed-session finality -/

theorem step_closed_refused (st : ClientState) (ev : ClientEvent)
    (hclosed : st.phase = .closed) :
    step st ev = .error .sessionClosed := by
  cases ev <;> simp [step, hclosed]

theorem close_transitions_to_closed (st : ClientState)
    (hnotclosed : st.phase ≠ .closed) :
    step st .close = .ok ({ st with phase := .closed }, [.sessionClosed]) := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  simp [step, h1]

/-! ## Initialization lifecycle -/

theorem sendInitialize_transitions_to_initializing (st st' : ClientState)
    (id : VbmJsonrpc.RpcId) (cn cv : String) (effs : List ClientEffect)
    (hstep : step st (.sendInitialize id cn cv) = .ok (st', effs)) :
    st.phase = .uninitialized ∧ st'.phase = .initializing := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · rename_i _ hnotuninit
      have huninit : st.phase = .uninitialized := by
        simpa [bne_iff_ne] using hnotuninit
      cases hrpc : VbmJsonrpc.step st.peer _ with
      | error _ => rw [hrpc] at hstep; cases hstep
      | ok pair =>
        rw [hrpc] at hstep
        cases hstep
        exact ⟨huninit, rfl⟩

theorem recvInitializeResult_not_initializing_refused (st : ClientState) (resp : VbmJsonrpc.Response)
    (ver : String) (caps : ServerCapabilities)
    (hnotclosed : st.phase ≠ .closed) (hnotiniting : st.phase ≠ .initializing) :
    step st (.recvInitializeResult resp ver caps) = .error .notInitialized := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : (st.phase != .initializing) = true := by simp [bne_iff_ne, hnotiniting]
  simp [step, h1, h2]

theorem recvInitializeResult_transitions_to_ready (st : ClientState) (resp : VbmJsonrpc.Response)
    (ver ver' : String) (era' : ProtocolEra) (caps : ServerCapabilities)
    (peer' : VbmJsonrpc.Peer) (rpcEffs : List VbmJsonrpc.PeerEffect)
    (hiniting : st.phase = .initializing)
    (hneg : negotiateVersion ver = some (ver', era'))
    (hrpc : VbmJsonrpc.step st.peer (.recvResponse resp) = .ok (peer', rpcEffs)) :
    ∃ st' effs,
      step st (.recvInitializeResult resp ver caps) = .ok (st', effs) ∧
      st'.phase = .ready ∧ st'.era = era' ∧ st'.protocolVer = ver' ∧ st'.serverCaps = caps := by
  refine ⟨{ st with phase := .ready, era := era', protocolVer := ver', serverCaps := caps, peer := peer' },
          [.rpcEffects (rpcEffs ++ [.sendMessage (.notification { method := "notifications/initialized", params := none })]),
           .sessionReady ver' caps],
          ?_, rfl, rfl, rfl, rfl⟩
  simp [step, hiniting, hneg, hrpc]

/-! ## Era and capability gating for `sendRequest` -/

theorem sendRequest_legacy_not_ready_refused (st : ClientState) (m : McpMethod)
    (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hera : st.era = .legacy) (hnotclosed : st.phase ≠ .closed)
    (hnotready : st.phase ≠ .ready) (hnotinit : m ≠ .initialize) :
    step st (.sendRequest m ps id) = .error .notInitialized := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : (m == .initialize) = false := beq_false_of_ne hnotinit
  have h3 : (st.phase != .ready) = true := by simp [bne_iff_ne, hnotready]
  simp [step, hera, h1, h2, h3]

theorem sendRequest_initialize_refused (st : ClientState)
    (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (hnotclosed : st.phase ≠ .closed) :
    step st (.sendRequest .initialize ps id) = .error .alreadyInitialized := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  simp [step, h1]

theorem sendRequest_missing_capability (st : ClientState) (m : McpMethod)
    (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId) (cap : String)
    (hnotclosed : st.phase ≠ .closed) (hnotinit : m ≠ .initialize)
    (hready : st.era = .legacy → st.phase = .ready)
    (hcap : hasCapabilityFor st.serverCaps m = some cap) :
    step st (.sendRequest m ps id) = .error (.missingCapability cap) := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : (m == .initialize) = false := beq_false_of_ne hnotinit
  have h3 : (st.era == .legacy && st.phase != .ready) = false := by
    cases hera : st.era with
    | modern => rfl
    | legacy => simp [hready hera]
  simp [step, h1, h2, h3, hcap]

theorem sendRequest_permitted_succeeds (st : ClientState) (m : McpMethod)
    (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId)
    (peer' : VbmJsonrpc.Peer) (rpcEffs : List VbmJsonrpc.PeerEffect)
    (hnotclosed : st.phase ≠ .closed) (hnotinit : m ≠ .initialize)
    (hready : st.era = .legacy → st.phase = .ready)
    (hcap : hasCapabilityFor st.serverCaps m = none)
    (hrpc : VbmJsonrpc.step st.peer (.sendRequest m.wireName ps id) = .ok (peer', rpcEffs)) :
    step st (.sendRequest m ps id) = .ok ({ st with peer := peer' }, [.rpcEffects rpcEffs]) := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : (m == .initialize) = false := beq_false_of_ne hnotinit
  have h3 : (st.era == .legacy && st.phase != .ready) = false := by
    cases hera : st.era with
    | modern => rfl
    | legacy => simp [hready hera]
  simp [step, h1, h2, h3, hcap, hrpc]

theorem sendRequest_phase_preserved (st st' : ClientState) (m : McpMethod)
    (ps : Option VbmJsonrpc.Params) (id : VbmJsonrpc.RpcId) (effs : List ClientEffect)
    (hstep : step st (.sendRequest m ps id) = .ok (st', effs)) :
    st'.phase = st.phase ∧ st'.era = st.era ∧ st'.serverCaps = st.serverCaps := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hcap : hasCapabilityFor st.serverCaps m with
        | some _ => simp [hcap] at hstep
        | none =>
          simp only [hcap] at hstep
          cases hrpc : VbmJsonrpc.step st.peer (.sendRequest m.wireName ps id) with
          | error _ => rw [hrpc] at hstep; cases hstep
          | ok _ => rw [hrpc] at hstep; cases hstep; exact ⟨rfl, rfl, rfl⟩

/-! ## Round-trip lifecycle -/

theorem advanceRoundTrip_increments (st : ClientState)
    (hnotclosed : st.phase ≠ .closed) (hlt : st.roundTrips < st.config.maxRoundTrips) :
    step st .advanceRoundTrip = .ok ({ st with roundTrips := st.roundTrips + 1 }, []) := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : ¬ (st.roundTrips ≥ st.config.maxRoundTrips) := Nat.not_le_of_lt hlt
  simp [step, h1, h2]

theorem resetRoundTrip_zeroes (st : ClientState) (hnotclosed : st.phase ≠ .closed) :
    step st .resetRoundTrip = .ok ({ st with roundTrips := 0 }, []) := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  simp [step, h1]

/-! ## Non-vacuity witnesses -/

private def cgLegacyInit : ClientState := ClientState.init { maxRoundTrips := 2 } .legacy
private def cgInitializing : ClientState :=
  match step cgLegacyInit (.sendInitialize (.str "init-1") "vbm-test" "0.1.0") with
  | .ok (st', _) => st'
  | .error _ => cgLegacyInit
private def cgAllCaps : ServerCapabilities :=
  { tools := true, resources := true, prompts := true }
private def cgReadyAllCaps : ClientState :=
  { cgLegacyInit with phase := .ready, serverCaps := cgAllCaps }
private def cgModernInit : ClientState := ClientState.init {} .modern
private def cgClosed : ClientState := { cgReadyAllCaps with phase := .closed }
private def cgInitResp : VbmJsonrpc.Response := { body := .ok .null, id := .str "init-1" }

example : (step cgClosed .close) = .error .sessionClosed := by rfl
example : (step cgClosed (.tick 1)) = .error .sessionClosed := by rfl
example : cgInitializing.phase = .initializing := by rfl
example : step cgLegacyInit (.recvInitializeResult cgInitResp "2025-06-18" cgAllCaps) = .error .notInitialized := by rfl
example :
    (step cgInitializing (.recvInitializeResult cgInitResp "2026-07-28" cgAllCaps)).map
      (fun (st', _) => (st'.phase, st'.era, st'.protocolVer)) = .ok (.ready, .modern, "2026-07-28") := by rfl
example : step cgInitializing (.sendRequest .ping none (.str "p0")) = .error .notInitialized := by rfl
example : step cgReadyAllCaps (.sendRequest .initialize none (.str "i0")) = .error .alreadyInitialized := by rfl
example : (step cgReadyAllCaps (.sendRequest .toolsCall none (.str "t1"))).isOk = true := by rfl
example : (step cgReadyAllCaps (.sendRequest .resourcesRead none (.str "r1"))).isOk = true := by rfl
example : (step cgReadyAllCaps (.sendRequest .promptsGet none (.str "g1"))).isOk = true := by rfl
example : (step cgModernInit (.sendRequest .serverDiscover none (.str "d1"))).isOk = true := by rfl
example : step cgModernInit (.sendRequest .toolsList none (.str "t2")) = .error (.missingCapability "tools") := by rfl
example :
    (step cgReadyAllCaps .advanceRoundTrip).bind (fun (s1, _) =>
      (step s1 .advanceRoundTrip).bind (fun (s2, _) => step s2 .advanceRoundTrip)) =
    .error .roundTripLimitExceeded := by rfl
example :
    (step { cgReadyAllCaps with roundTrips := 2 } .resetRoundTrip).map (fun (s, _) => s.roundTrips) = .ok 0 := by rfl
example :
    (step cgReadyAllCaps .close).map (fun (s, _) => s.phase) = .ok .closed := by rfl

end

end VbmMcpProofs
