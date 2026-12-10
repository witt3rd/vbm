module

public import VbmAcp.Session
public import VbmJsonrpcProofs.Peer
/-! # `VbmAcpProofs.SessionBounds`: JSON-RPC peer boundedness invariant for ACP session state transitions -/
namespace VbmAcpProofs

open VbmAcp

@[expose] public section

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

end

end VbmAcpProofs
