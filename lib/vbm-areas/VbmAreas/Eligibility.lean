module
public import VbmAreas.Reuse
namespace VbmAreas
@[expose] public section

structure Execution where
  candidate : String
  judge : String
  attempt : String
  snapshot : String → Step → String

def Execution.expected (x : Execution) (area : String) (s : Step) : StepIdentity :=
  ⟨x.candidate, x.judge, area, s, x.snapshot area s, x.attempt⟩

def Execution.eligible (x : Execution) (cfg : Config) (mine moved : Decision)
    (passed : List String) (report : Reuse) (b : Baseline) (rs : List StepReceipt) : Bool :=
  let plan := Reuse.assess cfg mine moved passed
  plan.agrees report && cfg.file.areas.all fun a =>
    !mine.run.contains a.name || a.steps.all fun s =>
      let e := x.expected a.name s
      (plan.rerun.contains a.name && StepReceipt.covers [e] rs) || b.supports plan e rs

end
end VbmAreas
