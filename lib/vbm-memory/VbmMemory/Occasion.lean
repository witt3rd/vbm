module

/-! README §Memory at an occasion of use. A case includes the history, reader,
cue and time. The application specifies the contrasts; no text is interpreted
here. A path observes only what actually reaches this reader by the decision. -/
namespace VbmMemory.Occasion
@[expose] public section

variable {H V : Type}

/-- A joint observation, not a union of stored artifacts. Keep the path order. -/
def view (paths : List (H → V)) (h : H) : List V := paths.map (· h)

/-- Return counterexamples, not just a count. Equal observations may include
an identical failure status. No storage state is modified. -/
def gaps [DecidableEq V] (cases : List (H × H)) (paths : List (H → V)) : List (H × H) :=
  cases.filter fun p => decide (view paths p.1 = view paths p.2)

end
end VbmMemory.Occasion
