module

public import VbmForecast.Core
public import VbmForecast.Rep
public import VbmForecast.Brier
public import VbmForecast.Ordered
public import VbmForecast.LogScore
public import VbmForecast.Calibration
public import VbmForecast.Compare
import VbmForecastProofs.Core
import VbmForecastProofs.Rep
import VbmForecastProofs.Brier
import VbmForecastProofs.Ordered
import VbmForecastProofs.LogScore
import VbmForecastProofs.Calibration
import VbmForecastProofs.Compare

/-! # Non-vacuity witnesses for `VbmForecastProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Core`, `Rep`, `Brier`, `Ordered`, `LogScore`, `Calibration`, and `Compare`
are satisfiable. -/

namespace VbmForecastProofs

open VbmForecast

@[expose] public section

/-! ### Core & Rep witnesses -/

/-- Witness: `libraryName_nonempty`, `Ratio.le_trans`, `Ratio.eqv_trans`, and `validateCategorical_ok` hypotheses hold. -/
example :
    libraryName = "vbm-forecast" ∧
    libraryName ≠ "" ∧
    Ratio.le ⟨1, 2, by decide⟩ ⟨2, 3, by decide⟩ ∧
    Ratio.le ⟨2, 3, by decide⟩ ⟨3, 4, by decide⟩ ∧
    Ratio.le ⟨1, 2, by decide⟩ ⟨3, 4, by decide⟩ ∧
    validateCategorical 10 witLim ⟨[5, 3, 2], 0⟩ = .ok () ∧
    validateOrdered 10 witLim ⟨[1, 2, 3], [5, 3, 2], 2⟩ = .ok () ∧
    validateInterval 10 ⟨1, 2, 6, 9⟩ = .ok () := by
  refine ⟨rfl, libraryName_nonempty, by decide, by decide,
    Ratio.le_trans (b := ⟨2, 3, by decide⟩) (by decide) (by decide), rfl, rfl, rfl⟩

/-! ### Brier witnesses -/

/-- Witness: `brierBinary_le`, `expBrierBinary_eq_iff`, `brierCategorical_le`, `expBrierCat_eq_iff`, and `brierMean_ok` hypotheses hold. -/
example :
    (0 < (10 : Scale) ∧ (0 : Int) ≤ 7 ∧ (7 : Int) ≤ 10) ∧
    brierBinary 10 ⟨7, true⟩ ≤ (10 : Int) * 10 ∧
    expBrierBinary 10 7 7 = expBrierBinary 10 7 7 ∧
    (∀ p ∈ ([5, 3, 2] : List Int), 0 ≤ p ∧ p ≤ (10 : Int)) ∧
    sumInt [5, 3, 2] = (10 : Int) ∧
    brierCategorical 10 [5, 3, 2] 0 ≤ 2 * ((10 : Int) * 10) ∧
    expBrierCat 10 [5, 3, 2] [4, 4, 2] - expBrierCat 10 [5, 3, 2] [5, 3, 2] =
      10 * sqDist [4, 4, 2] [5, 3, 2] ∧
    (∃ r, brierMean 10 [⟨7, true⟩, ⟨7, false⟩] = .ok r ∧ r.num = 58 ∧ r.den = 200) := by
  refine ⟨by decide, brierBinary_le 10 ⟨7, true⟩ (by decide) (by decide), rfl,
    by decide +kernel, by decide, brierCategorical_le 10 [5, 3, 2] 0 (by decide +kernel) (by decide),
    expBrierCat_diff 10 [5, 3, 2] [4, 4, 2] rfl (by decide),
    ⟨⟨58, 200, by decide⟩, rfl, rfl, rfl⟩⟩

/-! ### Ordered witnesses -/

/-- Witness: `intervalScore_eq_pinball` and `expPinball_quantile_le` hypotheses hold. -/
example :
    (2 * 1 < 10 ∧ 2 ≤ 6) ∧
    intervalScore 10 ⟨1, 2, 6, 9⟩ = 2 * (pinball 10 ⟨1, 2, 9⟩ + pinball 10 ⟨9, 6, 9⟩) ∧
    (9 ≤ 10 ∧ [1, 2, 3].length = [3, 3, 4].length ∧ (∀ q ∈ ([3, 3, 4] : List Int), 0 ≤ q) ∧
      sumInt [3, 3, 4] = (10 : Int) ∧ IsQuantile 9 [1, 2, 3] [3, 3, 4] 3) ∧
    expPinball 10 9 [1, 2, 3] [3, 3, 4] 3 ≤ expPinball 10 9 [1, 2, 3] [3, 3, 4] 2 := by
  refine ⟨by decide, intervalScore_eq_pinball 10 ⟨1, 2, 6, 9⟩ (by decide) (by decide),
    ⟨by decide, rfl, by decide +kernel, by decide, by decide⟩,
    expPinball_quantile_le 10 9 (by decide) [1, 2, 3] [3, 3, 4] rfl (by decide +kernel)
      (by decide) 3 (by decide) 2⟩

/-! ### LogScore witnesses -/

/-- Witness: `logCompare_trans`, `logCompare_of_separated`, and `log2Enclosure_sound` hypotheses hold. -/
example :
    logCompare [7, 1] [5, 4] = .lt ∧
    logCompare [5, 4] [3, 2] = .gt ∧
    logCompare [5, 8] [6, 4] = .gt ∧
    (∃ lo hi, log2Enclosure 3 4 3 = .ok (lo, hi) ∧
      Log2Lower 3 4 3 lo ∧ Log2Upper 3 4 3 hi ∧ lo ≤ hi ∧ hi - lo ≤ 2) := by
  have h1 : Log2Upper (natProd [6, 4]) 100 2 (-8) := by unfold Log2Upper natProd; decide
  have h2 : Log2Lower (natProd [5, 8]) 100 2 (-6) := by unfold Log2Lower natProd; decide
  have hs : log2Enclosure 3 4 3 = .ok (-4, -3) := rfl
  exact ⟨by decide, by decide,
    logCompare_of_separated [5, 8] [6, 4] (D := 100) (F := 2) (by decide) h1 h2 (by decide),
    ⟨-4, -3, hs, log2Enclosure_sound 3 4 3 (-4) (-3) hs⟩⟩

/-! ### Calibration witnesses -/

/-- Witness: `bin_unique`, `reliability_n_sum`, `calibrationError_zero_iff`, and `citl_gap_zero_iff` hypotheses hold. -/
example :
    GoodEdges 10 [0, 5, 10] ∧
    (∃ j, j < [0, 5, 10].length - 1 ∧ binOf [0, 5, 10] 7 = some j ∧ InBin [0, 5, 10] j 7) ∧
    reliability 10 witLim [0, 10] [⟨5, true⟩, ⟨5, false⟩] = .ok [⟨0, 10, 2, 1, 10⟩] ∧
    Perfect 10 [⟨0, 10, 2, 1, 10⟩] ∧
    (∃ m o g, citl 10 witLim [⟨5, true⟩, ⟨5, false⟩] = .ok (m, o, g) ∧ g.num = 0) := by
  have hg : GoodEdges 10 [0, 5, 10] :=
    ⟨0, [5, 10], rfl, rfl, by decide, by simp [IncFrom], by decide⟩
  obtain ⟨j, hj, hb, hin, _⟩ := bin_unique 10 [0, 5, 10] hg 7 (by decide) (by decide)
  have hrel : reliability 10 witLim [0, 10] [⟨5, true⟩, ⟨5, false⟩] = .ok [⟨0, 10, 2, 1, 10⟩] := rfl
  have hcal : calibrationError 10 witLim [0, 10] [⟨5, true⟩, ⟨5, false⟩] = .ok ⟨0, 20, by decide⟩ := rfl
  have hperf : Perfect 10 [⟨0, 10, 2, 1, 10⟩] :=
    (calibrationError_zero_iff 10 witLim [0, 10] [⟨5, true⟩, ⟨5, false⟩]
      [⟨0, 10, 2, 1, 10⟩] ⟨0, 20, by decide⟩ hrel hcal).1 rfl
  obtain ⟨m, o, g, hcitl, _, _, _, _, hgn, _⟩ :=
    citl_ok 10 witLim [⟨5, true⟩, ⟨5, false⟩] (by decide) (by decide) (by decide) (by decide +kernel)
  have hg0 : g.num = 0 := by rw [hgn]; decide
  exact ⟨hg, ⟨j, hj, hb, hin⟩, hrel, hperf, ⟨m, o, g, hcitl, hg0⟩⟩

/-! ### Compare witnesses -/

/-- Witness: `pairedDiffs_ok`, `bootstrapSums_ok`, `ci_wellFormed`, `verdict_nested`, and `verdict_better_iff` hypotheses hold. -/
example :
    pairedDiffs [3, 1, 4] [1, 2, 1] = .ok [2, -1, 3] ∧
    bootstrapSums witLim [2, -1, 3] 4 v12draws = .ok [6, -3, 9, 4] ∧
    (∃ L U : Ratio, ci [6, -3, 9, 4] 3 2 10 = .ok (L, U) ∧ L.le U) ∧
    Nested (⟨-4, 40, by decide⟩, ⟨-2, 40, by decide⟩) (⟨-5, 40, by decide⟩, ⟨-1, 40, by decide⟩) ∧
    verdict { witLim with minEvents := 30 } 40 (-12) (⟨-4, 40, by decide⟩, ⟨-2, 40, by decide⟩) = .better := by
  have hci : ci [6, -3, 9, 4] 3 2 10 = .ok (⟨-3, 3, by decide⟩, ⟨9, 3, by decide⟩) := ci_v12
  have hwf := ci_wellFormed [6, -3, 9, 4] 3 2 10 ⟨-3, 3, by decide⟩ ⟨9, 3, by decide⟩ hci
  exact ⟨rfl, bootstrap_v12, ⟨_, _, hci, hwf.2.2.2.2.2.1⟩, by unfold Nested; decide, rfl⟩

end

end VbmForecastProofs
