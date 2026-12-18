module

public import VbmAreas.Decide
/-! # The reuse decision (S5)

A landing validated on base B1 finds the trunk at B2. `mine` is the decision of the landing, `moved` the decision of the paths the trunk changed in between, `passed` the names of the areas of `mine` that ran and passed on B1. An area of `mine` that ran, has steps, passed, and is not touched by `moved` is REUSED; every other area of `mine` with steps RUNS AGAIN; an area with no steps is neither. A full `mine` or a full `moved` reuses nothing: reuse only ever fails toward running. -/
namespace VbmAreas

@[expose] public section

/-- The areas of the decision's configuration that have steps, by name (`inert` and every declared stepless area have none). -/
def Config.hasSteps (cfg : Config) (n : String) : Bool := cfg.file.areas.any (fun a => a.name == n && !a.steps.isEmpty)

/-- The outcome: the areas whose verdict on the old base stands, and the areas that run again. -/
structure Reuse where
  reused : List String
  rerun : List String
  deriving DecidableEq, Repr

/-- The verdict on the old base stands for `n`: neither side is full, `n` passed, and `moved` does not touch it. -/
def Reuse.stands (mine moved : Decision) (passed : List String) (n : String) : Bool :=
  !mine.full && !moved.full && passed.contains n && !moved.touched.contains n

/-- The reuse decision: of the areas of `mine` that ran and have steps, the ones whose verdict stands are reused, the others run again. -/
def Reuse.decide (cfg : Config) (mine moved : Decision) (passed : List String) : Reuse :=
  let cand := mine.run.filter cfg.hasSteps
  { reused := cand.filter (Reuse.stands mine moved passed), rerun := cand.filter (fun n => !Reuse.stands mine moved passed n) }

/-- Judge movement invalidates prior passes independently of the selected canary scope.
    Only the evidence input changes; the candidate's required areas are untouched. -/
def Reuse.assess (cfg : Config) (mine moved : Decision) (passed : List String) : Reuse :=
  Reuse.decide cfg mine moved (if moved.gateDefining = [] then passed else [])

/-- Compare dispositions, not their union. This cannot authenticate a receipt. -/
def Reuse.agrees (plan report : Reuse) : Bool :=
  Decidable.decide (plan.reused ⊆ report.reused ∧ report.reused ⊆ plan.reused ∧
          plan.rerun ⊆ report.rerun ∧ report.rerun ⊆ plan.rerun)

/-- Opaque issuer references. Equality does not establish authenticity. -/
structure StepIdentity where
  candidate : String
  judge : String
  area : String
  step : String
  dependencies : String
  attempt : String
  deriving DecidableEq, Repr

inductive StepOutcome where
  | passed | failed | unavailable
  deriving DecidableEq, Repr

structure StepReceipt where
  identity : StepIdentity
  outcome : StepOutcome
  deriving Repr

/-- For fresh work only. Prior evidence requires a separate reuse justification. -/
def StepReceipt.freshPass (r : StepReceipt) (expected : StepIdentity) : Bool :=
  decide (r.outcome = .passed ∧ r.identity = expected)

/-- Require positive evidence and no contradictory outcome for each fresh identity. -/
def StepReceipt.covers (required : List StepIdentity) (evidence : List StepReceipt) : Bool :=
  required.all fun e =>
    evidence.any (fun r => r.freshPass e) &&
    evidence.all (fun r => decide (r.identity = e → r.outcome = .passed))

/-- Origin of the assessed passes, supplied independently of the receipts. -/
structure Baseline where
  candidate : String
  attempt : String
  deriving Repr

def Baseline.source (b : Baseline) (e : StepIdentity) : StepIdentity :=
  { e with candidate := b.candidate, attempt := b.attempt }

/-- Check the original evidence, not a receipt relabeled as current. -/
def Baseline.supports (b : Baseline) (plan : Reuse) (e : StepIdentity)
    (rs : List StepReceipt) : Bool :=
  decide (b.attempt ≠ e.attempt ∧ e.area ∈ plan.reused) && StepReceipt.covers [b.source e] rs

end

end VbmAreas
