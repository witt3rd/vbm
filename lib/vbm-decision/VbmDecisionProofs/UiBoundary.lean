module

public import VbmDecision.UiBoundary

/-!
# `VbmDecisionProofs.UiBoundary`: Proofs of the UI authority-boundary laws
-/

namespace VbmDecision.UiBoundary

@[expose] public section

theorem lawDeclarativeUiNeverMutatesOrApproves : LawDeclarativeUiNeverMutatesOrApproves := by
  intro a ctx ha
  unfold uiSurfaceMayPerform
  simp [ha]

theorem lawMcpAppRequiresAuthorityGate : LawMcpAppRequiresAuthorityGate := by
  intro a ctx ha hperf
  unfold uiSurfaceMayPerform authorityGatePermits at hperf
  simp [ha] at hperf
  exact hperf.1

theorem lawMcpAppNeverBypassesReserved : LawMcpAppNeverBypassesReserved := by
  intro a ctx ha hres hperf
  unfold uiSurfaceMayPerform authorityGatePermits at hperf
  simp [ha, hres] at hperf
  exact hperf.2

theorem lawUiSurfaceNeverElevatesAuthority : LawUiSurfaceNeverElevatesAuthority := by
  intro s a ctx ha hgate
  unfold uiSurfaceMayPerform
  cases s <;> simp [ha, hgate]

/-! ## Non-vacuity witnesses -/

example :
    UiActionKind.approveDecision.isAuthorityBearing = true ∧
    uiSurfaceMayPerform .declarativeDecisionUi .approveDecision
      { gateAuthorized := true, isReserved := false, humanApproved := true } = false := by
  decide

example :
    UiActionKind.mutateState.isAuthorityBearing = true ∧
    uiSurfaceMayPerform .mcpApp .mutateState
      { gateAuthorized := true, isReserved := true, humanApproved := true } = true := by
  decide

end

end VbmDecision.UiBoundary