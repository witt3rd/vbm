module

/-!
# `VbmDecision.UiBoundary`: Declarative Decision UI vs. Interactive App Authority Boundary

Formalizes the authority boundary between declarative Decision UI surfaces
and interactive app surfaces (such as MCP Apps or native surfaces):

1. **Declarative UI never mutates or approves**: rendering, collecting input,
   or proposing options never grants state mutation, decision approval, or
   external effect execution.
2. **Interactive apps pass through the authority gate**: authority-bearing
   actions are permitted only when the underlying authority gate authorizes
   them, and reserved classes still require explicit human approval.
3. **No UI surface elevates authority**: no surface can grant an action that
   the authority gate denies.
-/

namespace VbmDecision.UiBoundary

@[expose] public section

/-- The kind of UI surface presenting or invoking an action. -/
inductive UiSurfaceKind where
  | declarativeDecisionUi
  | mcpApp
  | nativeSurface
  deriving DecidableEq, Repr

/-- The kind of action a UI surface may attempt. -/
inductive UiActionKind where
  | render
  | collectInput
  | proposeOption
  | mutateState
  | approveDecision
  | executeExternalEffect
  deriving DecidableEq, Repr

/-- Whether an action is authority-bearing (mutates state, approves a decision,
or executes an external effect). -/
def UiActionKind.isAuthorityBearing : UiActionKind → Bool
  | .render => false
  | .collectInput => false
  | .proposeOption => false
  | .mutateState => true
  | .approveDecision => true
  | .executeExternalEffect => true

/-- Authority context evaluated by the underlying decision/authority gate. -/
structure UiAuthorityContext where
  gateAuthorized : Bool
  isReserved : Bool
  humanApproved : Bool
  deriving DecidableEq, Repr

/-- Whether the underlying authority gate permits an authority-bearing action.
Reserved actions always require explicit human approval in addition to gate
authorization. -/
def authorityGatePermits (ctx : UiAuthorityContext) : Bool :=
  ctx.gateAuthorized && (!ctx.isReserved || ctx.humanApproved)

/-- Whether a UI surface is permitted to perform `action` under `ctx`.
- Presentation/input actions (`render`, `collectInput`, `proposeOption`) are
  always allowed.
- A `declarativeDecisionUi` never performs authority-bearing actions.
- `mcpApp` and `nativeSurface` may perform authority-bearing actions only when
  `authorityGatePermits ctx = true`. -/
def uiSurfaceMayPerform (surface : UiSurfaceKind) (action : UiActionKind)
    (ctx : UiAuthorityContext) : Bool :=
  if !action.isAuthorityBearing then
    true
  else
    match surface with
    | .declarativeDecisionUi => false
    | .mcpApp => authorityGatePermits ctx
    | .nativeSurface => authorityGatePermits ctx

/-! ## Authority-boundary laws (proofs live in `VbmDecisionProofs.UiBoundary`) -/

/-- **Law 1: declarative Decision UI never mutates state, approves decisions,
or executes external effects**, regardless of authority context. -/
def LawDeclarativeUiNeverMutatesOrApproves : Prop :=
  ∀ (a : UiActionKind) (ctx : UiAuthorityContext),
    a.isAuthorityBearing = true →
    uiSurfaceMayPerform .declarativeDecisionUi a ctx = false

/-- **Law 2: MCP Apps require the authority gate for any authority-bearing
action.** -/
def LawMcpAppRequiresAuthorityGate : Prop :=
  ∀ (a : UiActionKind) (ctx : UiAuthorityContext),
    a.isAuthorityBearing = true →
    uiSurfaceMayPerform .mcpApp a ctx = true →
    ctx.gateAuthorized = true

/-- **Law 3: MCP Apps never bypass reserved-class human approval.** -/
def LawMcpAppNeverBypassesReserved : Prop :=
  ∀ (a : UiActionKind) (ctx : UiAuthorityContext),
    a.isAuthorityBearing = true →
    ctx.isReserved = true →
    uiSurfaceMayPerform .mcpApp a ctx = true →
    ctx.humanApproved = true

/-- **Law 4: no UI surface ever elevates caller authority beyond the authority
gate.** -/
def LawUiSurfaceNeverElevatesAuthority : Prop :=
  ∀ (s : UiSurfaceKind) (a : UiActionKind) (ctx : UiAuthorityContext),
    a.isAuthorityBearing = true →
    authorityGatePermits ctx = false →
    uiSurfaceMayPerform s a ctx = false

end

end VbmDecision.UiBoundary
