module

public import VbmAcp.Session
/-! # `VbmAcpProofs.Session`: version negotiation, lifecycle gating, transition invariants, and non-vacuity witnesses -/
namespace VbmAcpProofs

open VbmAcp

@[expose] public section

theorem negotiateVersion_sound (offered ver : Nat)
    (h : negotiateVersion offered = some ver) :
    ver ∈ supportedVersions := by
  simp only [negotiateVersion] at h
  by_cases h2 : offered == 2
  · simp only [h2, ↓reduceIte] at h
    cases h
    simp [supportedVersions]
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : offered == 1
    · simp only [h1, ↓reduceIte] at h
      cases h
      simp [supportedVersions]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem negotiateVersion_unsupported (offered : Nat) (h2 : offered ≠ 2) (h1 : offered ≠ 1) :
    negotiateVersion offered = none := by
  have hb2 : (offered == 2) = false := beq_false_of_ne h2
  have hb1 : (offered == 1) = false := beq_false_of_ne h1
  simp [negotiateVersion, hb2, hb1]

theorem close_terminal (st : AcpState) (ev : AcpEvent)
    (hclosed : st.phase = .closed) :
    step st ev = .error .sessionClosed := by
  cases ev <;> simp [step, hclosed]

theorem sendPrompt_closed_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (txt : String)
    (hclosed : st.phase = .closed) :
    step st (.sendPrompt id txt) = .error .sessionClosed :=
  close_terminal st (.sendPrompt id txt) hclosed

theorem sendPrompt_uninitialized_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (txt : String)
    (huninit : st.phase = .uninitialized) :
    step st (.sendPrompt id txt) = .error .notInitialized := by
  simp [step, huninit]

theorem sendPrompt_not_ready_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (txt : String)
    (hinitd : st.phase = .initialized) :
    step st (.sendPrompt id txt) = .error .sessionNotReady := by
  simp [step, hinitd]

theorem sendInitialize_already_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (ver : Nat) (caps : ClientCapabilities)
    (hnotclosed : st.phase ≠ .closed) (hnotuninit : st.phase ≠ .uninitialized) :
    step st (.sendInitialize id ver caps) = .error .alreadyInitialized := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : (st.phase != .uninitialized) = true := by simp [bne_iff_ne, hnotuninit]
  simp [step, h1, h2]

theorem sendPrompt_inFlight_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (txt : String)
    (hready : st.phase = .sessionReady) (hfull : st.inFlightPrompts ≥ st.config.maxInFlightPrompts) :
    step st (.sendPrompt id txt) = .error .promptAlreadyInFlight := by
  simp [step, hready, hfull]

theorem requestPermission_limit_refused (st : AcpState) (id : VbmJsonrpc.RpcId)
    (hready : st.phase = .sessionReady) (hactive : st.inFlightPrompts ≠ 0)
    (hfull : st.pendingPermissions.length ≥ st.config.maxPendingPermissions) :
    step st (.requestPermission id) = .error .permissionLimitExceeded := by
  have hact : (st.inFlightPrompts == 0) = false := beq_false_of_ne hactive
  simp [step, hready, hact, hfull]

theorem promptComplete_unresolved_refused (st : AcpState) (reason : StopReason)
    (hnotclosed : st.phase ≠ .closed) (hactive : st.inFlightPrompts ≠ 0)
    (hperms : st.pendingPermissions ≠ []) :
    step st (.promptComplete reason) = .error .unresolvedPermissions := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  have h2 : (st.inFlightPrompts == 0) = false := beq_false_of_ne hactive
  have h3 : (!st.pendingPermissions.isEmpty) = true := by
    cases h : st.pendingPermissions with
    | nil => contradiction
    | cons _ _ => rfl
  simp [step, h1, h2, h3]

theorem promptComplete_decrements (st st' : AcpState) (reason : StopReason) (effs : List AcpEffect)
    (hstep : step st (.promptComplete reason) = .ok (st', effs)) :
    st'.inFlightPrompts = st.inFlightPrompts - 1 := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl

theorem cancelPrompt_clears (st st' : AcpState) (effs : List AcpEffect)
    (hstep : step st .cancelPrompt = .ok (st', effs)) :
    st'.inFlightPrompts = 0 ∧ st'.pendingPermissions = [] := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · cases hstep; simp

theorem close_transitions_to_closed (st st' : AcpState) (effs : List AcpEffect)
    (hstep : step st .close = .ok (st', effs)) :
    st'.phase = .closed ∧ st'.inFlightPrompts = 0 ∧ st'.pendingPermissions = [] := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · cases hstep; simp

/-! ## Non-vacuity witnesses: every hypothesis above can hold -/

def witnessInitState : AcpState := AcpState.init {}
def witnessInitializedState : AcpState := { witnessInitState with phase := .initialized, protocolVer := 2 }
def witnessReadyState : AcpState := { witnessInitializedState with phase := .sessionReady, activeSessionId := some "s-1" }
def witnessActivePromptState : AcpState := { witnessReadyState with inFlightPrompts := 1 }
def witnessActivePermState : AcpState := { witnessActivePromptState with pendingPermissions := [.str "perm-1"] }
def witnessClosedState : AcpState := { witnessInitState with phase := .closed }

example : negotiateVersion 2 = some 2 := by rfl
example : negotiateVersion 1 = some 1 := by rfl
example : negotiateVersion 99 = none := by rfl

example : step witnessClosedState (.sendPrompt (.str "p-1") "hi") = .error .sessionClosed := by rfl
example : step witnessInitState (.sendPrompt (.str "p-1") "hi") = .error .notInitialized := by rfl
example : step witnessInitializedState (.sendPrompt (.str "p-1") "hi") = .error .sessionNotReady := by rfl
example : step witnessInitializedState (.sendInitialize (.str "i-1") 2 {}) = .error .alreadyInitialized := by rfl
example : step witnessActivePromptState (.sendPrompt (.str "p-2") "hi") = .error .promptAlreadyInFlight := by rfl
example : step witnessActivePermState (.promptComplete .endTurn) = .error .unresolvedPermissions := by rfl

example :
    let fullPerms : AcpState := { witnessActivePromptState with config := { maxPendingPermissions := 1 }, pendingPermissions := [.str "perm-1"] }
    step fullPerms (.requestPermission (.str "perm-2")) = .error .permissionLimitExceeded := by rfl

example :
    (step witnessActivePromptState (.promptComplete .endTurn)).map (fun (st', _) => st'.inFlightPrompts) = .ok 0 := by rfl

example :
    (step witnessActivePermState .cancelPrompt).map (fun (st', _) => (st'.inFlightPrompts, st'.pendingPermissions)) = .ok (0, []) := by rfl

example :
    (step witnessReadyState .close).map (fun (st', _) => st'.phase) = .ok .closed := by rfl

end

end VbmAcpProofs
