module

public import Lean
public import VbmScoreboard.Direction
public import VbmScoreboard.Core
public import VbmScoreboard.Journal
public import VbmScoreboardWire.Format
public import VbmScoreboardWire.Provider
import VbmScoreboardProofs.Direction
import VbmScoreboardProofs.Core
import VbmScoreboardProofs.Wire
import VbmScoreboardProofs.Journal
import VbmScoreboardProofs.Provider
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Init.Data.Nat.ToString

/-! # Non-vacuity witnesses for `VbmScoreboardProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Direction`, `Core`, `Wire`, `Journal`, and `Provider` are satisfiable. -/

namespace VbmScoreboardProofs

open VbmScoreboard
open VbmScoreboardWire

@[expose] public section

/-! ### Direction & Core witnesses -/

/-- Witness: `Direction.better_trans` and `Direction.better_opposite` hypotheses hold. -/
example :
    Direction.higher.better 5 4 = true ∧
    Direction.higher.better 4 3 = true ∧
    Direction.higher.better 5 3 = true ∧
    Direction.lower.better 5 3 = false := by
  refine ⟨by decide, by decide, Direction.better_trans .higher 5 4 3 (by decide) (by decide), by decide⟩

/-- Witness: `check_held_iff`, `check_unmeasured_fails`, `bank_never_worse`, `bank_then_check_passes`,
`reset_requires_reason`, `reset_only_loosens`, `reset_recorded`, and `progress_target_reached` hypotheses hold. -/
example :
    let b : Baseline := [⟨"a", .higher, 5⟩]
    let rsGood : List Reading := [⟨"a", 7⟩]
    let rsBad : List Reading := [⟨"a", 4⟩]
    (check b rsGood)[0]? = some .held ∧
    Verdict.unmeasured "a" ∈ check b [] ∧
    passes (check b []) = false ∧
    (bank [] b rsBad)[0]? = some ⟨"a", .higher, 5⟩ ∧
    passes (check (bank [] b rsGood) rsGood) = true ∧
    reset b "a" 3 "" "me" 1 = .error .emptyReason ∧
    reset b "a" 7 "why" "me" 1 = .error .notLooser ∧
    progress .higher 10 20 25 = 1000 := by
  refine ⟨by decide +kernel,
    (check_unmeasured_fails [⟨"a", .higher, 5⟩] [] ⟨"a", .higher, 5⟩ (by simp) rfl).1,
    (check_unmeasured_fails [⟨"a", .higher, 5⟩] [] ⟨"a", .higher, 5⟩ (by simp) rfl).2,
    bank_never_worse [] [⟨"a", .higher, 5⟩] [⟨"a", 4⟩] 0 ⟨"a", .higher, 5⟩ rfl 4 rfl (by decide),
    bank_then_check_passes [] [⟨"a", .higher, 5⟩] [⟨"a", 7⟩] (by decide +kernel),
    rfl, rfl, progress_target_reached .higher 10 20 25 (by decide) (by decide)⟩

/-! ### Journal witnesses -/

/-- Witness: `bankIfPassing_ok`, `bankIfPassing_error`, `bankIfPassing_unmeasured`, `addMetric_ok`,
`addMetric_refuses_present`, `startOf_unmentioned`, and `progressOf_le` hypotheses hold. -/
example :
    let b : Baseline := [⟨"a", .higher, 5⟩]
    bankIfPassing [] b [⟨"a", 7⟩] = .ok [⟨"a", .higher, 7⟩] ∧
    (∃ vs, bankIfPassing [] b [] = .error vs) ∧
    addMetric b "b" .lower 3 1 = .ok (b ++ [⟨"b", .lower, 3⟩], ⟨1, "b", none, some 3, .added⟩) ∧
    addMetric b "a" .lower 1 1 = .error .alreadyThere ∧
    startOf [] ⟨"a", .higher, 5⟩ = 5 ∧
    progressOf [⟨1, "a", none, some 10, .added⟩] [⟨"a", 20⟩] ⟨"a", .higher, 15⟩ = some 500 := by
  refine ⟨rfl, bankIfPassing_unmeasured [] _ _ ⟨"a", .higher, 5⟩ (by simp) rfl,
    rfl, addMetric_refuses_present _ "a" .lower 1 1 (by decide) (by decide),
    startOf_unmentioned [] _ (by simp), by decide +kernel⟩

/-! ### Wire & Provider witnesses -/

/-- Witness: `decode_encode_readings`, `decode_encode_baseline`, `decode_encode_history`,
`decodeReadings_refuses_duplicate`, `readProvider_ok`, `readProvider_failed`, and `readProvider_timedOut` hypotheses hold. -/
example :
    decodeReadingsWith (tableParse wTable) (encodeReadingsWith tableRender [wR1, wR2]) =
      .ok [wR1, wR2] ∧
    decodeBaselineWith (tableParse wTable) (encodeBaselineWith tableRender [wF1, wF2]) =
      .ok [wF2, wF1] ∧
    decodeHistoryWith (tableParse wTable) (encodeHistoryWith tableRender [wE1, wE2]) =
      .ok [wE1, wE2] ∧
    decodeReadingsWith (tableParse wTable)
      (encodeReadingsWith tableRender [wR1, { wR2 with metric := "cov" }]) =
      .error ⟨2, .duplicate "cov"⟩ ∧
    readProvider (.exited 0 "") = .ok [] ∧
    decodeReadings "" = .ok [] ∧
    readProvider (.exited 3 "") = .error (.failed 3) ∧
    readProvider (.timedOut 5) = .error (.timedOut 5) := by
  refine ⟨decode_encode_readings _ _ _ wReadingsOK (by decide), ?_,
    decode_encode_history _ _ _ wEntriesOK,
    decodeReadings_refuses_duplicate _ _ wR1 { wR2 with metric := "cov" } rfl
      ⟨rfl, by decide, rfl⟩ ⟨rfl, by decide, rfl⟩,
    rfl, readProvider_ok "" [] rfl, readProvider_failed 2 "", readProvider_timedOut 5⟩
  · have := decode_encode_baseline (tableParse wTable) tableRender [wF1, wF2] wFloorsOK (by decide)
    have h1 : ¬ (wF1.metric ≤ wF2.metric) := fun h =>
      (Std.not_le.mpr (String.toList_lt_toList_iff.mp (by decide))) h
    rw [this]
    simp [sortFloors, insertFloor, h1]

end

end VbmScoreboardProofs
