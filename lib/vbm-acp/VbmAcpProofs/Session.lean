module

public import VbmAcp.Session
public import VbmJsonrpcProofs.Peer
/-! # `VbmAcpProofs.Session`: version negotiation, lifecycle gating, prompt/permission invariants, and boundedness proofs -/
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

theorem sendPrompt_closed_refused (st : AcpState) (id : VbmJsonrpc.RpcId) (txt : String)
    (hclosed : st.phase = .closed) :
    step st (.sendPrompt id txt) = .error .sessionClosed := by
  simp [step, hclosed]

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

theorem cancelPrompt_clears (st st' : AcpState) (effs : List AcpEffect)
    (hstep : step st .cancelPrompt = .ok (st', effs)) :
    st'.inFlightPrompts = 0 ∧ st'.pendingPermissions = [] := by
  simp only [step] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · cases hstep; simp

theorem removePermissionId_length_lt (id : VbmJsonrpc.RpcId) (xs rest : List VbmJsonrpc.RpcId)
    (h : removePermissionId id xs = some rest) :
    rest.length + 1 = xs.length := by
  induction xs generalizing rest with
  | nil => simp [removePermissionId] at h
  | cons x xs ih =>
    simp only [removePermissionId] at h
    split at h
    · cases h; simp
    · cases hrec : removePermissionId id xs with
      | none => simp [hrec] at h
      | some r =>
        simp [hrec] at h
        obtain ⟨rfl⟩ := h
        have := ih r hrec
        simp [List.length_cons]
        omega

theorem step_peer_bounded (st st' : AcpState) (ev : AcpEvent) (effs : List AcpEffect)
    (hbound : st.peer.pending.length ≤ st.peer.config.maxPending)
    (hstep : step st ev = .ok (st', effs)) :
    st'.peer.pending.length ≤ st'.peer.config.maxPending := by
  cases ev with
  | close =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hstep; exact hbound
  | sendInitialize id ver caps =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hneg : negotiateVersion ver with
        | none => simp [hneg] at hstep
        | some v =>
          simp only [hneg] at hstep
          cases hrpc : VbmJsonrpc.step st.peer _ with
          | error _ => rw [hrpc] at hstep; cases hstep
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
        | some v =>
          simp only [hneg] at hstep
          cases hrpc : VbmJsonrpc.step st.peer (.recvResponse resp) with
          | error _ => rw [hrpc] at hstep; cases hstep
          | ok pair =>
            rw [hrpc] at hstep
            cases hstep
            exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.recvResponse resp) pair.2 hbound hrpc
  | openSession id sid =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hrpc : VbmJsonrpc.step st.peer _ with
        | error _ => rw [hrpc] at hstep; cases hstep
        | ok pair =>
          rw [hrpc] at hstep
          cases hstep
          exact VbmJsonrpcProofs.step_bounded st.peer pair.1 _ pair.2 hbound hrpc
  | sendPrompt id txt =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hrpc : VbmJsonrpc.step st.peer _ with
            | error _ => rw [hrpc] at hstep; cases hstep
            | ok pair =>
              rw [hrpc] at hstep
              cases hstep
              exact VbmJsonrpcProofs.step_bounded st.peer pair.1 _ pair.2 hbound hrpc
  | requestPermission id =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; exact hbound
  | answerPermission id =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrem : removePermissionId id st.pendingPermissions with
      | none => simp [hrem] at hstep
      | some rest => simp only [hrem] at hstep; cases hstep; exact hbound
  | promptComplete reason =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; exact hbound
  | cancelPrompt =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; exact hbound
  | recvResponse resp =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer (.recvResponse resp) with
      | error _ => rw [hrpc] at hstep; cases hstep
      | ok pair =>
        rw [hrpc] at hstep
        cases hstep
        exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.recvResponse resp) pair.2 hbound hrpc
  | tick delta =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrpc : VbmJsonrpc.step st.peer (.tick delta) with
      | error _ => rw [hrpc] at hstep; cases hstep
      | ok pair =>
        rw [hrpc] at hstep
        cases hstep
        exact VbmJsonrpcProofs.step_bounded st.peer pair.1 (.tick delta) pair.2 hbound hrpc

theorem step_inFlight_bounded (st st' : AcpState) (ev : AcpEvent) (effs : List AcpEffect)
    (hbound : st.inFlightPrompts ≤ st.config.maxInFlightPrompts)
    (hstep : step st ev = .ok (st', effs)) :
    st'.inFlightPrompts ≤ st'.config.maxInFlightPrompts := by
  cases ev with
  | close =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hstep; simp
  | sendInitialize _ ver _ =>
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
  | recvInitializeResult _ ver _ =>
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
  | openSession _ _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hrpc : VbmJsonrpc.step st.peer _ with
        | error _ => rw [hrpc] at hstep; cases hstep
        | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | sendPrompt _ _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · rename_i _ _ _ hlt
            cases hrpc : VbmJsonrpc.step st.peer _ with
            | error _ => rw [hrpc] at hstep; cases hstep
            | ok _ =>
              rw [hrpc] at hstep
              cases hstep
              dsimp only
              omega
  | requestPermission _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; exact hbound
  | answerPermission id =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrem : removePermissionId id st.pendingPermissions with
      | none => simp [hrem] at hstep
      | some _ => simp only [hrem] at hstep; cases hstep; exact hbound
  | promptComplete _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; dsimp only; omega
  | cancelPrompt =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; simp
  | recvResponse _ =>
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

theorem step_permissions_bounded (st st' : AcpState) (ev : AcpEvent) (effs : List AcpEffect)
    (hbound : st.pendingPermissions.length ≤ st.config.maxPendingPermissions)
    (hstep : step st ev = .ok (st', effs)) :
    st'.pendingPermissions.length ≤ st'.config.maxPendingPermissions := by
  cases ev with
  | close =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hstep; simp
  | sendInitialize _ ver _ =>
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
  | recvInitializeResult _ ver _ =>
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
  | openSession _ _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hrpc : VbmJsonrpc.step st.peer _ with
        | error _ => rw [hrpc] at hstep; cases hstep
        | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | sendPrompt _ _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hrpc : VbmJsonrpc.step st.peer _ with
            | error _ => rw [hrpc] at hstep; cases hstep
            | ok _ => rw [hrpc] at hstep; cases hstep; exact hbound
  | requestPermission _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · rename_i _ _ _ hlt
            cases hstep
            simp only [List.length_append, List.length_singleton]
            omega
  | answerPermission id =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · cases hrem : removePermissionId id st.pendingPermissions with
      | none => simp [hrem] at hstep
      | some rest =>
        simp only [hrem] at hstep
        cases hstep
        have hlen := removePermissionId_length_lt id st.pendingPermissions rest hrem
        dsimp only
        omega
  | promptComplete _ =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; exact hbound
  | cancelPrompt =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; simp
  | recvResponse _ =>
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

end VbmAcpProofs
