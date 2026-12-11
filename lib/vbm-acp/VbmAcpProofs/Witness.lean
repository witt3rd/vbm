module

public import VbmAcp.Types
public import VbmAcp.Session
public import VbmAcp.Framing
import VbmAcpProofs.Framing
import VbmAcpProofs.Session
import VbmAcpProofs.SessionBounds
import VbmAcpProofs.SessionTurnBounds
import VbmAcpProofs.SessionTransitions

/-! # Non-vacuity witnesses for `VbmAcpProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Framing`, `Session`, `SessionBounds`, `SessionTurnBounds`, and `SessionTransitions`
are satisfiable. -/

namespace VbmAcpProofs

open VbmAcp

@[expose] public section

/-! ### Version negotiation & lifecycle witnesses -/

/-- Witness: `negotiateVersion_sound` and `negotiateVersion_unsupported` hypotheses hold. -/
example :
    negotiateVersion 2 = some 2 ∧ 2 ∈ supportedVersions ∧
    (99 ≠ 2 ∧ 99 ≠ 1) ∧ negotiateVersion 99 = none := by
  have h2 : negotiateVersion 2 = some 2 := rfl
  refine ⟨h2, negotiateVersion_sound 2 2 h2, ⟨by decide, by decide⟩,
    negotiateVersion_unsupported 99 (by decide) (by decide)⟩

/-- Witness: `close_terminal`, `sendPrompt_*_refused`, `sendInitialize_already_refused`,
`sendPrompt_inFlight_refused`, `requestPermission_limit_refused`, and
`promptComplete_unresolved_refused` hypotheses hold on concrete `AcpState` values. -/
example :
    let initSt : AcpState := AcpState.init {}
    let initdSt : AcpState := { initSt with phase := .initialized, protocolVer := 2 }
    let readySt : AcpState := { initdSt with phase := .sessionReady, activeSessionId := some "s-1" }
    let activeSt : AcpState := { readySt with inFlightPrompts := 1 }
    let permSt : AcpState := { activeSt with config := { maxPendingPermissions := 1 }, pendingPermissions := [.str "perm-1"] }
    let closedSt : AcpState := { initSt with phase := .closed }
    closedSt.phase = .closed ∧
    step closedSt (.sendPrompt (.str "p-1") "hi") = .error .sessionClosed ∧
    initSt.phase = .uninitialized ∧
    step initSt (.sendPrompt (.str "p-1") "hi") = .error .notInitialized ∧
    initdSt.phase = .initialized ∧
    step initdSt (.sendPrompt (.str "p-1") "hi") = .error .sessionNotReady ∧
    initdSt.phase ≠ .closed ∧ initdSt.phase ≠ .uninitialized ∧
    step initdSt (.sendInitialize (.str "i-1") 2 {}) = .error .alreadyInitialized ∧
    activeSt.inFlightPrompts ≥ activeSt.config.maxInFlightPrompts ∧
    step activeSt (.sendPrompt (.str "p-2") "hi") = .error .promptAlreadyInFlight ∧
    permSt.pendingPermissions.length ≥ permSt.config.maxPendingPermissions ∧
    step permSt (.requestPermission (.str "perm-2")) = .error .permissionLimitExceeded ∧
    permSt.pendingPermissions ≠ [] ∧
    step permSt (.promptComplete .endTurn) = .error .unresolvedPermissions := by
  dsimp only
  refine ⟨rfl, sendPrompt_closed_refused _ _ _ rfl,
    rfl, sendPrompt_uninitialized_refused _ _ _ rfl,
    rfl, sendPrompt_not_ready_refused _ _ _ rfl,
    by decide, by decide, sendInitialize_already_refused _ _ _ _ (by decide) (by decide),
    by decide, sendPrompt_inFlight_refused _ _ _ rfl (by decide),
    by decide, requestPermission_limit_refused _ _ rfl (by decide) (by decide),
    by decide, promptComplete_unresolved_refused _ _ (by decide) (by decide) (by decide)⟩

/-! ### Boundedness & transition witnesses -/

/-- Witness: `step_peer_bounded`, `step_inFlight_bounded`, `step_permissions_bounded`,
`openSession_transitions_to_ready`, `answerPermission_removes_and_emits`, and
`promptComplete_decrements` hypotheses hold on concrete transitions. -/
example :
    let initSt : AcpState := AcpState.init {}
    let initdSt : AcpState := { initSt with phase := .initialized, protocolVer := 2 }
    let readySt : AcpState := { initdSt with phase := .sessionReady, activeSessionId := some "s-1" }
    let activeSt : AcpState := { readySt with inFlightPrompts := 1 }
    let permSt : AcpState := { activeSt with pendingPermissions := [.str "perm-1", .str "perm-2"] }
    initdSt.peer.pending.length ≤ initdSt.peer.config.maxPending ∧
    (∃ st' effs, step initdSt (.openSession (.str "o-1") "s-1") = .ok (st', effs) ∧
      st'.phase = .sessionReady ∧ st'.activeSessionId = some "s-1" ∧
      st'.peer.pending.length ≤ st'.peer.config.maxPending) ∧
    (∃ st' effs, step permSt (.answerPermission (.str "perm-1")) = .ok (st', effs) ∧
      st'.pendingPermissions.length ≤ st'.config.maxPendingPermissions ∧
      effs = [.permissionAnswered (.str "perm-1")]) ∧
    (∃ st' effs, step activeSt (.promptComplete .endTurn) = .ok (st', effs) ∧
      st'.inFlightPrompts = 0 ∧
      st'.inFlightPrompts ≤ st'.config.maxInFlightPrompts) := by
  dsimp only
  let initSt : AcpState := AcpState.init {}
  let initdSt : AcpState := { initSt with phase := .initialized, protocolVer := 2 }
  let readySt : AcpState := { initdSt with phase := .sessionReady, activeSessionId := some "s-1" }
  let activeSt : AcpState := { readySt with inFlightPrompts := 1 }
  let permSt : AcpState := { activeSt with pendingPermissions := [.str "perm-1", .str "perm-2"] }
  have hpeer : initdSt.peer.pending.length ≤ initdSt.peer.config.maxPending := by decide
  have hopen : ∃ st' effs, step initdSt (.openSession (.str "o-1") "s-1") = .ok (st', effs) := by
    exact ⟨_, _, rfl⟩
  obtain ⟨stOpen, effOpen, hstepOpen⟩ := hopen
  have hop := openSession_transitions_to_ready initdSt stOpen (.str "o-1") "s-1" effOpen hstepOpen
  have hpb := step_peer_bounded initdSt stOpen (.openSession (.str "o-1") "s-1") effOpen hpeer hstepOpen
  have hpermBound : permSt.pendingPermissions.length ≤ permSt.config.maxPendingPermissions := by decide
  have hans : ∃ st' effs, step permSt (.answerPermission (.str "perm-1")) = .ok (st', effs) :=
    ⟨_, _, rfl⟩
  obtain ⟨stAns, effAns, hstepAns⟩ := hans
  have hperm' := step_permissions_bounded permSt stAns (.answerPermission (.str "perm-1")) effAns hpermBound hstepAns
  have heffAns := (answerPermission_removes_and_emits permSt stAns (.str "perm-1") effAns hstepAns).2
  have hifBound : activeSt.inFlightPrompts ≤ activeSt.config.maxInFlightPrompts := by decide
  have hcomp : ∃ st' effs, step activeSt (.promptComplete .endTurn) = .ok (st', effs) :=
    ⟨_, _, rfl⟩
  obtain ⟨stComp, effComp, hstepComp⟩ := hcomp
  have hdec : stComp.inFlightPrompts = 0 := by
    have hd := promptComplete_decrements activeSt stComp .endTurn effComp hstepComp
    have ha : activeSt.inFlightPrompts = 1 := rfl
    omega
  have hif' := step_inFlight_bounded activeSt stComp (.promptComplete .endTurn) effComp hifBound hstepComp
  exact ⟨hpeer, ⟨stOpen, effOpen, hstepOpen, hop.1, hop.2, hpb⟩,
    ⟨stAns, effAns, hstepAns, hperm', heffAns⟩,
    ⟨stComp, effComp, hstepComp, hdec, hif'⟩⟩

end

end VbmAcpProofs
