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

/-- Supervisor facts about the command, not a wrapper's numeric status. -/
inductive Termination where
  | exited (code : Nat)
  | signaled (signal : Nat)
  | timedOut | launchFailed | unknown
  deriving Repr, DecidableEq

def Invocation.issue (k : Invocation) (t : Termination) : Observation :=
  ⟨k, match t with
    | .exited 0 => .passed
    | .exited (_ + 1) => .failed
    | _ => .unavailable⟩

/-- Project all and only matching outcomes; do not select just the green one. -/
def Observation.attributeTo (rs : List Observation) (e : StepIdentity) : List StepReceipt :=
  rs.filterMap fun r => if r.key = e.invocation then some ⟨e, r.outcome⟩ else none

end
end VbmAreas
