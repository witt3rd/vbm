module

public import VbmAcp.Session
/-! # `VbmAcpProofs.SessionTransitions`: `openSession` and `answerPermission` proofs and non-vacuity witnesses -/
namespace VbmAcpProofs

open VbmAcp

@[expose] public section

theorem openSession_closed_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (sessionId : String)
    (hclosed : st.phase = .closed) :
    step st (.openSession id sessionId) = .error .sessionClosed :=
  by simp [step, hclosed]

theorem openSession_uninitialized_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (sessionId : String)
    (huninit : st.phase = .uninitialized) :
    step st (.openSession id sessionId) = .error .notInitialized := by
  simp [step, huninit]

theorem openSession_initializing_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (sessionId : String)
    (hiniting : st.phase = .initializing) :
    step st (.openSession id sessionId) = .error .notInitialized := by
  simp [step, hiniting]

theorem openSession_transitions_to_ready (st st' : AcpState) (id : VbmJsonrpc.RpcId) (sessionId : String)
    (effs : List AcpEffect)
    (hstep : step st (.openSession id sessionId) = .ok (st', effs)) :
    st'.phase = .sessionReady ∧ st'.activeSessionId = some sessionId := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer _ with
      | error _ => rw [hrpc] at hstep; cases hstep
      | ok _ => rw [hrpc] at hstep; cases hstep; simp

theorem answerPermission_closed_refused (st : AcpState) (id : VbmJsonrpc.RpcId)
    (hclosed : st.phase = .closed) :
    step st (.answerPermission id) = .error .sessionClosed := by
  simp [step, hclosed]

theorem answerPermission_unknown_refused (st : AcpState) (id : VbmJsonrpc.RpcId)
    (hnotclosed : st.phase ≠ .closed)
    (hnone : removePermissionId id st.pendingPermissions = none) :
    step st (.answerPermission id) = .error (.unknownPermissionId id) := by
  have h1 : (st.phase == .closed) = false := beq_false_of_ne hnotclosed
  simp [step, h1, hnone]

theorem answerPermission_removes_and_emits (st st' : AcpState) (id : VbmJsonrpc.RpcId)
    (effs : List AcpEffect)
    (hstep : step st (.answerPermission id) = .ok (st', effs)) :
    removePermissionId id st.pendingPermissions = some st'.pendingPermissions ∧
    effs = [.permissionAnswered id] := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · cases hrem : removePermissionId id st.pendingPermissions with
    | none => simp [hrem] at hstep
    | some rest =>
      simp only [hrem] at hstep
      cases hstep
      simp

/-! ## Non-vacuity witnesses: every hypothesis above can hold -/

private def wtInit : AcpState := AcpState.init {}
private def wtInitializing : AcpState := { wtInit with phase := .initializing }
private def wtInitialized : AcpState := { wtInit with phase := .initialized, protocolVer := 2 }
private def wtClosed : AcpState := { wtInit with phase := .closed }
private def wtActivePerm : AcpState :=
  { wtInitialized with
      phase := .sessionReady
      activeSessionId := some "s-1"
      inFlightPrompts := 1
      pendingPermissions := [.str "perm-1", .str "perm-2"] }

example : step wtClosed (.openSession (.str "o-1") "s-1") = .error .sessionClosed := by rfl
example : step wtInit (.openSession (.str "o-1") "s-1") = .error .notInitialized := by rfl
example : step wtInitializing (.openSession (.str "o-1") "s-1") = .error .notInitialized := by rfl

example :
    (step wtInitialized (.openSession (.str "o-1") "s-1")).map
      (fun (st', _) => (st'.phase, st'.activeSessionId)) = .ok (.sessionReady, some "s-1") := by rfl

example : step wtClosed (.answerPermission (.str "perm-1")) = .error .sessionClosed := by rfl
example : step wtInitialized (.answerPermission (.str "missing")) = .error (.unknownPermissionId (.str "missing")) := by rfl

example :
    (step wtActivePerm (.answerPermission (.str "perm-1"))).map
      (fun (st', effs) => (st'.pendingPermissions, effs)) =
      .ok ([.str "perm-2"], [.permissionAnswered (.str "perm-1")]) := by rfl

end

end VbmAcpProofs
