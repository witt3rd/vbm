module
public import VbmAreas.Eligibility
namespace VbmAreas
@[expose] public section

/-- One physical invocation, regardless of how many obligations it serves. -/
structure Invocation where
  candidate : String
  judge : String
  step : Step
  dependencies : String
  attempt : String
  deriving DecidableEq, Repr

def StepIdentity.invocation (e : StepIdentity) : Invocation :=
  ⟨e.candidate, e.judge, e.step, e.dependencies, e.attempt⟩

structure Observation where
  key : Invocation
  outcome : StepOutcome
  deriving Repr

/-- All outcomes for this invocation must agree. Never infer success from landing. -/
def Observation.covers (rs : List Observation) (e : StepIdentity) : Bool :=
  rs.any (fun r => decide (r.key = e.invocation)) &&
  rs.all (fun r => decide (r.key = e.invocation → r.outcome = .passed))

end
end VbmAreas
