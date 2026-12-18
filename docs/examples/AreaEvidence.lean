module
public import Correspondence.Finite
public meta import Correspondence.Finite

@[expose] public section
namespace AreaEvidence
open Correspondence

-- Successful final attempt; two required areas with distinct nonempty steps.
-- true means the area's verdict was carried forward, not freshly obtained.
abbrev State := Bool × Bool
def states : List State := [(false,false), (false,true), (true,false), (true,true)]
theorem coverage (s : State) : s ∈ states := by
  rcases s with ⟨a,b⟩; cases a <;> cases b <;> decide

-- outcome's tier1 vs reused, excluding inert by construction.
def allReused (s : State) := s.1 && s.2
def anyFresh (s : State) := !s.1 || !s.2
def allFresh (s : State) := !s.1 && !s.2

theorem adequateForSome : check states allReused anyFresh = none := by decide

theorem mixedCollision : check states allReused allFresh =
    some ((false,false), (false,true)) := by decide

theorem cannotInferAll : ¬ ∃ q, ExactOn states allReused allFresh q :=
  conflict_excludes_reader (check_failure mixedCollision)

-- General repair: known required set and the actual reused subset, for successful
-- runs where each required area has exactly one disposition. Not proof of that partition.
theorem readFresh {α : Type} (required reused : List α)
    (subset : ∀ x ∈ reused, x ∈ required) :
    reused = [] ↔ ∀ x ∈ required, x ∉ reused := by
  constructor
  · intro h; simp [h]
  · intro h
    cases reused with
    | nil => rfl
    | cons x xs => exact False.elim (h x (subset x (by simp)) (by simp))

#eval check states allReused anyFresh
#eval check states allReused allFresh
end AreaEvidence
end
