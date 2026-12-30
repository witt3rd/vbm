module
public import VbmMemory.Occasion

namespace VbmMemory.Occasion
@[expose] public section
variable {H V : Type} [DecidableEq V] (cases : List (H × H)) (paths : List (H → V))

/-- README, Coverage: identical joint observations mean no delivered path
separates the pair, not that the histories themselves are identical. -/
theorem gap_iff (p : H × H) :
    p ∈ gaps cases paths ↔ p ∈ cases ∧ ∀ f ∈ paths, f p.1 = f p.2 := by
  simp [gaps, view, List.map_inj_left]

theorem coverage : gaps cases paths = [] ↔
    ∀ p ∈ cases, ∃ f ∈ paths, f p.1 ≠ f p.2 := by
  simp only [List.eq_nil_iff_forall_not_mem, gap_iff]
  simp

/-- README, Residual: for unchanged old channels, discovery of what remains
unresolved can precede selection of additional channels without loss. -/
theorem residual (extra : List (H → V)) :
    gaps cases (paths ++ extra) = gaps (gaps cases paths) extra := by
  unfold gaps
  rw [List.filter_filter]
  congr 1
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [view, decide_eq_true_eq, Bool.and_eq_true, List.map_inj_left, List.forall_mem_append]
  exact and_comm

/-- README, Necessity: removal matters iff the remainder misses a contrast
that this path supplied. Full coverage is required for this interpretation. -/
theorem indispensable (f : H → V) (full : gaps cases (f :: paths) = []) :
    gaps cases paths ≠ [] ↔ ∃ p ∈ cases, f p.1 ≠ f p.2 ∧ ∀ g ∈ paths, g p.1 = g p.2 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨inside, same⟩ := (gap_iff cases paths p).mp hp
    refine ⟨p, inside, ?_, same⟩
    obtain ⟨g, hg, diff⟩ := (coverage cases (f :: paths)).mp full p inside
    rcases List.mem_cons.mp hg with rfl | member
    · exact diff
    · exact False.elim (diff (same g member))
  · rintro ⟨p, inside, _, same⟩ empty
    have hp := (gap_iff cases paths p).mpr ⟨inside, same⟩
    simp [empty] at hp

private inductive Phase where
  | expected | arrived | acknowledged
  deriving DecidableEq
private def back : Phase → Bool | .expected => false | _ => true
private def greeted : Phase → Bool | .acknowledged => true | _ => false
private def contrasts : List (Phase × Phase) :=
  [(.expected,.arrived),(.arrived,.acknowledged),(.expected,.acknowledged)]

example : gaps contrasts [back] = [(.arrived,.acknowledged)] := by decide
example : gaps contrasts [greeted] = [(.expected,.arrived)] := by decide
example : gaps contrasts [back,greeted] = [] := by decide
example : gaps contrasts [back,back] = gaps contrasts [back] := by decide
example : gaps (gaps contrasts [back,greeted]) ([] : List (Phase → Bool)) = [] := by decide

end
end VbmMemory.Occasion
