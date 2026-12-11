module

public import VbmProb.Prob.Bayes
public import VbmProb.Scaled
public import VbmProb.Apportion
public import VbmProb.Dist.Quantile
public import VbmProb.Dist.Mixture
public import VbmProb.Dist.Map
public import VbmProb.Dist.Condition
public import VbmProb.Dist.Scaled
import VbmProbProofs.Limits
import VbmProbProofs.Prob
import VbmProbProofs.Prob.Bayes
import VbmProbProofs.Scaled
import VbmProbProofs.Apportion
import VbmProbProofs.Dist
import VbmProbProofs.Dist.Canon
import VbmProbProofs.Dist.Query
import VbmProbProofs.Dist.Quantile
import VbmProbProofs.Dist.Normalize
import VbmProbProofs.Dist.Mixture
import VbmProbProofs.Dist.Map
import VbmProbProofs.Dist.Condition
import VbmProbProofs.Dist.Scaled

/-! # Non-vacuity witnesses for `VbmProbProofs`

Concrete examples showing that the hypotheses of the conditional theorems across `VbmProbProofs`
(including `Prob`, `Bayes`, `Scaled`, `Apportion`, `Dist`, `Normalize`, `Query`, `Quantile`,
`Mixture`, `Map`, `Condition`, and `Dist.Scaled`) are satisfiable. -/

namespace VbmProbProofs

open VbmProb
open VbmProb.Dist

@[expose] public section

private def wp (q : Rat) (h0 : 0 ≤ q := by decide +kernel) (h1 : q ≤ 1 := by decide +kernel) : Prob :=
  ⟨q, h0, h1⟩

private def wsc (n : Nat) (h : 0 < n := by decide) : Scale := ⟨n, h⟩

private def wdA : Dist Int where
  atoms := [(100, wp (1 / 4)), (200, wp (1 / 2)), (300, wp (1 / 4))]
  sorted := by decide +kernel
  positive := by decide +kernel
  total := by decide +kernel

private def wdB : Dist Int where
  atoms := [(200, wp (1 / 2)), (300, wp (1 / 2))]
  sorted := by decide +kernel
  positive := by decide +kernel
  total := by decide +kernel

/-! ### `Prob` and `Prob.Bayes` (`add_ok_iff`, `bayes_ok_iff`, `bayes_eq_conditional`, `conditional_ok_iff`) -/

/-- Witness: `Prob.add`, `Prob.bayes`, and `Prob.conditional` hypotheses hold on concrete probabilities. -/
example :
    (wp (1 / 3)).val + (wp (1 / 2)).val ≤ 1 ∧
    (Prob.evidence (wp (1 / 100)) (wp (99 / 100)) (wp (5 / 100))).val ≠ 0 ∧
    (wp (1 / 2)).val ≠ 0 ∧ (wp (1 / 4)).val ≤ (wp (1 / 2)).val ∧
    (∃ r, Prob.conditional (wp (1 / 4)) (wp (1 / 2)) = .ok r ∧ r.val = 1 / 2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨r, hr⟩ := (Prob.conditional_ok_iff (wp (1 / 4)) (wp (1 / 2))).mpr ⟨by decide +kernel, by decide +kernel⟩
  refine ⟨r, hr, Prob.rat_eq_of_mul_eq (c := 1 / 2) (by decide +kernel) ?_⟩
  have hm := Prob.conditional_mul hr
  change r.val * (1 / 2) = 1 / 4 at hm
  rw [hm]; decide +kernel

/-! ### `Scaled` and `Apportion` (`Scale.make_ok`, `ofScaled_ok_iff`, `apportion_sum`, `apportion_tie`, `apportion_idem`) -/

/-- Witness: `Scale.make`, `ofScaled`, and `apportion` hypotheses hold on concrete inputs. -/
example :
    (1000 : Nat) ≠ 0 ∧ (1000 : Nat) ≤ Limits.default.maxScale ∧
    (∃ s, Scale.make 1000 Limits.default = .ok s ∧ s.n = 1000) ∧
    (250 : Nat) ≤ (wsc 1000).n ∧
    (∃ p, ofScaled (wsc 1000) 250 = .ok p ∧ p.val = 1 / 4) ∧
    (0 : Nat) < 4 ∧ ([1, 2, 1] : List Nat).sum = 4 ∧
    apportion 4 [1, 2, 1] = .ok [1, 2, 1] := by
  refine ⟨by decide, by decide +kernel, Scale.make_ok (by decide) (by decide +kernel), by decide, ?_,
    by decide, by decide, apportion_idem (by decide) (by decide)⟩
  obtain ⟨p, hp⟩ := (ofScaled_ok_iff (wsc 1000) 250).mpr (by decide)
  exact ⟨p, hp, by rw [ofScaled_val hp]; decide +kernel⟩

/-! ### `Dist`, `Normalize`, `Query`, `Quantile` (`make_ok_iff`, `normalize_ok`, `quantile_ok`, `quantile_galois`) -/

/-- Witness: `Dist.make`, `Dist.normalize`, `Dist.quantile`, and `quantile_galois` hypotheses hold. -/
example :
    ([1, 2] : List Nat).length ≤ Limits.default.maxAtoms ∧
    (0 : Rat) < 1 / 2 ∧ (1 / 2 : Rat) ≤ 1 ∧
    (∀ k, wdA.cdf k = wdA.mass (fun x => Key.le x k)) ∧
    (match wdA.quantile (1 / 2) with | .error x => Sum.inl x | .ok a => Sum.inr a) = .inr 200 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, fun _ => rfl, ?_⟩
  decide +kernel

/-! ### `Mixture`, `Condition`, and `Dist.Scaled` (`mixture_ok_iff`, `condition_ok_iff`, `ofScaled_ok_iff`) -/

/-- Witness: `Dist.mixture`, `Dist.condition`, `Dist.toScaled`, and `Dist.ofScaled` hypotheses hold. -/
example :
    ¬ Limits.default.maxBits < (wp (1 / 2)).val.bits ∧
    ¬ Limits.default.maxAtoms < Dist.unionSize wdA wdB ∧
    (∃ d : Dist Int, Dist.mixture Limits.default (wp (1 / 2)) wdA wdB = .ok d) ∧
    (wdA.mass (fun x => decide (100 < x))).val ≠ 0 ∧
    (∃ d', wdA.condition (fun x => decide (100 < x)) = .ok d' ∧ d'.mass (fun x => decide (100 < x)) = Prob.one) ∧
    (∃ d : Dist Int, Dist.ofScaled Limits.default (wsc 4) [((100 : Int), 1), (200, 2), (300, 1)] = .ok d ∧
      ∃ p, (200, p) ∈ d.atoms ∧ p.val = 1 / 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact (Dist.mixture_ok_iff Limits.default (wp (1 / 2)) wdA wdB).mpr ⟨by decide +kernel, by decide +kernel⟩
  · obtain ⟨d', hd'⟩ := (Dist.condition_ok_iff wdA (fun x => decide (100 < x))).mpr (by decide +kernel)
    exact ⟨d', hd', Dist.mass_condition_self hd'⟩
  · obtain ⟨d, hd⟩ := (Dist.ofScaled_ok_iff Limits.default (wsc 4) [((100 : Int), 1), (200, 2), (300, 1)]).mpr
      ⟨by decide, by decide, by decide, by decide +kernel⟩
    obtain ⟨p, hmem, hval⟩ := Dist.ofScaled_prob hd (k := 200) (w := 2) (by decide) (by decide)
    have hv : p.val = 1 / 2 := by
      rw [hval]
      change ((2 : Nat) : Rat) / ((4 : Nat) : Rat) = 1 / 2
      decide +kernel
    exact ⟨d, hd, p, hmem, hv⟩

end

end VbmProbProofs
