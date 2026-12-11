module

public import VbmMcp.Types
public import VbmMcp.Client
public import VbmMcp.Framing
import VbmMcpProofs.Client
import VbmMcpProofs.Framing
import VbmMcpProofs.ClientGating

/-! # Non-vacuity witnesses for `VbmMcpProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Client`, `Framing`, and `ClientGating` are satisfiable. -/

namespace VbmMcpProofs

open VbmMcp

@[expose] public section

/-! ### Version negotiation & lifecycle witnesses -/

/-- Witness: `negotiateVersion_sound`, `classifyVersion_modern_iff`, and
`negotiateVersion_supported_complete` hypotheses hold. -/
example :
    negotiateVersion "2026-07-28" = some ("2026-07-28", .modern) ∧
    "2026-07-28" ∈ supportedVersions ∧
    classifyVersion "2026-07-28" = some .modern ∧
    (∃ era, negotiateVersion "2025-06-18" = some ("2025-06-18", era)) := by
  have hneg : negotiateVersion "2026-07-28" = some ("2026-07-28", .modern) := rfl
  refine ⟨hneg, negotiateVersion_sound _ _ _ hneg,
    (classifyVersion_modern_iff "2026-07-28").mpr rfl,
    negotiateVersion_supported_complete "2025-06-18" (by decide)⟩

/-- Witness: `sendRequest_closed_refused`, `sendRequest_uninitialized_refused`,
`sendInitialize_already_refused`, `sendRequest_missing_*_cap`,
`recvInitializeResult_unsupported_refused`, and `advanceRoundTrip_limit_refused`
hypotheses hold on concrete `ClientState` values. -/
example :
    let legacyInit : ClientState := ClientState.init { maxRoundTrips := 1 } .legacy
    let modernInit : ClientState := ClientState.init { maxRoundTrips := 1 } .modern
    let closedSt : ClientState := { legacyInit with phase := .closed }
    let initingSt : ClientState := { legacyInit with phase := .initializing }
    let readyNoCaps : ClientState := { legacyInit with phase := .ready }
    let roundFull : ClientState := { readyNoCaps with roundTrips := 1 }
    let dummyResp : VbmJsonrpc.Response := { body := .ok .null, id := .str "init-1" }
    step closedSt (.sendRequest .ping none (.str "p1")) = .error .sessionClosed ∧
    step legacyInit (.sendRequest .toolsCall none (.str "t1")) = .error .notInitialized ∧
    step modernInit (.sendInitialize (.str "i1") "c" "1.0") = .error .alreadyInitialized ∧
    step readyNoCaps (.sendRequest .toolsCall none (.str "t2")) = .error (.missingCapability "tools") ∧
    step readyNoCaps (.sendRequest .resourcesRead none (.str "r1")) = .error (.missingCapability "resources") ∧
    step readyNoCaps (.sendRequest .promptsGet none (.str "g1")) = .error (.missingCapability "prompts") ∧
    step initingSt (.recvInitializeResult dummyResp "1999-01-01" {}) = .error (.unsupportedVersion "1999-01-01") ∧
    step roundFull .advanceRoundTrip = .error .roundTripLimitExceeded := by
  dsimp only
  refine ⟨sendRequest_closed_refused _ _ _ _ rfl,
    sendRequest_uninitialized_refused _ _ _ _ rfl rfl (by decide),
    sendInitialize_already_refused _ _ _ _ (by decide) (by decide),
    sendRequest_missing_tools_cap _ _ _ rfl rfl,
    sendRequest_missing_resourcesRead_cap _ _ _ rfl rfl,
    sendRequest_missing_promptsGet_cap _ _ _ rfl rfl,
    recvInitializeResult_unsupported_refused _ _ _ _ rfl rfl,
    advanceRoundTrip_limit_refused _ (by decide) (by decide)⟩

/-! ### Boundedness & gating witnesses -/

/-- Witness: `modern_ping_succeeds`, `step_peer_bounded`, `step_roundTrips_bounded`,
`sendRequest_permitted_succeeds`, `sendRequest_phase_preserved`, and
`advanceRoundTrip_increments` hypotheses hold. -/
example :
    let cfg : ClientConfig := { maxRoundTrips := 2 }
    let modernInit := ClientState.init cfg .modern
    modernInit.peer.pending.length ≤ modernInit.peer.config.maxPending ∧
    (∃ st' effs, step modernInit (.sendRequest .ping none (.str "p1")) = .ok (st', effs) ∧
      st'.peer.pending.length ≤ st'.peer.config.maxPending ∧
      st'.phase = modernInit.phase ∧ st'.era = modernInit.era) ∧
    modernInit.roundTrips ≤ modernInit.config.maxRoundTrips ∧
    (∃ st' effs, step modernInit .advanceRoundTrip = .ok (st', effs) ∧
      st'.roundTrips ≤ st'.config.maxRoundTrips) := by
  dsimp only
  let cfg : ClientConfig := { maxRoundTrips := 2 }
  let modernInit := ClientState.init cfg .modern
  have hpeer : modernInit.peer.pending.length ≤ modernInit.peer.config.maxPending := by decide
  have hrt : modernInit.roundTrips ≤ modernInit.config.maxRoundTrips := by decide
  have hping : ∃ st' effs, step modernInit (.sendRequest .ping none (.str "p1")) = .ok (st', effs) :=
    modern_ping_succeeds cfg none (.str "p1") (by decide) (by decide)
  obtain ⟨st1, eff1, hstep1⟩ := hping
  have hpb := step_peer_bounded modernInit st1 (.sendRequest .ping none (.str "p1")) eff1 hpeer hstep1
  have hpres := sendRequest_phase_preserved modernInit st1 .ping none (.str "p1") eff1 hstep1
  have hadv : step modernInit .advanceRoundTrip = .ok ({ modernInit with roundTrips := modernInit.roundTrips + 1 }, []) :=
    advanceRoundTrip_increments modernInit (by decide) (by decide)
  have hrt' := step_roundTrips_bounded modernInit { modernInit with roundTrips := modernInit.roundTrips + 1 } .advanceRoundTrip [] hrt hadv
  exact ⟨hpeer, ⟨st1, eff1, hstep1, hpb, hpres.1, hpres.2.1⟩, hrt,
    ⟨{ modernInit with roundTrips := modernInit.roundTrips + 1 }, [], hadv, hrt'⟩⟩

/-! ### Framing witnesses -/

/-- Witness: `splitStdioFrames_torn_refused` and `splitStdioFrames_single_line`
hypotheses hold on concrete `ByteArray` inputs. -/
example :
    ∀ bs1 bs2 : ByteArray,
      bs1.toList = [0x7b, 0x7d, 0x0a] →
      bs2.toList = [0x7b, 0x7d] →
      splitStdioFrames bs1 = .ok [⟨#[0x7b, 0x7d]⟩] ∧
      splitStdioFrames bs2 = .error (.parseError .syntax) := by
  intro bs1 bs2 h1 h2
  refine ⟨splitStdioFrames_single_line bs1 [0x7b, 0x7d] h1 (by decide) (by decide), ?_⟩
  apply splitStdioFrames_torn_refused bs2
  · rw [h2]; decide
  · rw [h2]; decide

end

end VbmMcpProofs
