module

public import VbmAreas.Core
public import VbmAreas.Glob
public import VbmAreas.Area
public import VbmAreas.Decide
public import VbmAreas.Reuse
public import VbmAreas.Report
import VbmAreasProofs.Core
import VbmAreasProofs.Glob
import VbmAreasProofs.Area
import VbmAreasProofs.Decide
import VbmAreasProofs.Reuse
import VbmAreasProofs.Report

/-! # Non-vacuity witnesses for `VbmAreasProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Glob`, `Area`, `Decide`, `Reuse`, and `Report` are satisfiable. -/

namespace VbmAreas

@[expose] public section

private def sampleAreaA : Area :=
  { name := "alpha", paths := ["src/*"], exclude := ["src/gen/*"], steps := [{ run := "test-a" }] }

private def sampleAreaB : Area :=
  { name := "beta", paths := ["docs/*"], exclude := [], steps := [] }

private def sampleFile : AreasFile :=
  { version := 1, areas := [sampleAreaA, sampleAreaB] }

private def sampleValidAreas : Areas :=
  { file := sampleFile, ok := rfl }

private def sampleCfg : Config :=
  { areas := some sampleValidAreas, protectedGlobs := ["README.md"] }

/-! ### Glob & Area witnesses -/

/-- Witness: `under_irrefl`, `excluded_not_owned`, `valid_names_nodup`,
and `encloses_not_excluded` hypotheses hold on concrete globs and areas. -/
example :
    ("src" ≠ "") ∧
    Glob.under "src" "src" = false ∧
    ("src/gen/*" ∈ sampleAreaA.exclude ∧ Glob.matches "src/gen/*" "src/gen/x.lean" = true) ∧
    sampleAreaA.owns "src/gen/x.lean" = false ∧
    Areas.validate sampleFile = none ∧
    (sampleFile.areas.map Area.name).Nodup ∧
    sampleAreaA.encloses "src/main.lean" = true := by
  have hvalid : Areas.validate sampleFile = none := rfl
  refine ⟨by decide, under_irrefl "src" (by decide),
    ⟨by decide, by decide⟩,
    excluded_not_owned sampleAreaA "src/gen/x.lean" "src/gen/*" (by decide) (by decide),
    hvalid, valid_names_nodup sampleFile hvalid, by decide⟩

/-! ### Decide & Reuse witnesses -/

/-- Witness: `run_not_full`, `rc_runs_all`, and `mine_full_nothing`
hypotheses hold on concrete `Config` and `Change` values. -/
example :
    let cs : List Change := [{ status := .modified, path := "src/main.lean" }]
    let dec := sampleCfg.decide cs false
    let decFull := sampleCfg.decide cs true
    dec.full = false ∧
    dec.run = dec.touched ∧
    decFull.run = sampleCfg.names ∧
    decFull.skipped = [] ∧
    (Reuse.decide sampleCfg decFull dec []).reused = [] := by
  dsimp only
  let cs : List Change := [{ status := .modified, path := "src/main.lean" }]
  have hnf : (sampleCfg.decide cs false).full = false := rfl
  have hfull : (sampleCfg.decide cs true).full = true := rfl
  exact ⟨hnf, run_not_full sampleCfg cs false hnf,
    (rc_runs_all sampleCfg cs true rfl).1,
    (rc_runs_all sampleCfg cs true rfl).2,
    mine_full_nothing sampleCfg (sampleCfg.decide cs true) (sampleCfg.decide cs false) [] hfull⟩

/-! ### Report witnesses -/

/-- Witness: `strLt_asymm`, `unmapped_decide_full`, and `areasInOverlap_zero_iff`
hypotheses hold on concrete inputs. -/
example :
    strLt "alpha" "beta" = true ∧
    strLt "beta" "alpha" = false ∧
    ("other/file.txt", []) ∈ Report.unowned sampleCfg ["src/main.lean", "other/file.txt"] ∧
    (sampleCfg.decide [{ status := .modified, path := "other/file.txt" }] false).full = true ∧
    (Report.summary sampleCfg ["src/main.lean"]).areasInOverlap = 0 := by
  have hlt : strLt "alpha" "beta" = true := rfl
  have hunm : ("other/file.txt", []) ∈ Report.unowned sampleCfg ["src/main.lean", "other/file.txt"] := by
    rw [mem_unowned]
    refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  refine ⟨hlt, strLt_asymm hlt, hunm,
    unmapped_decide_full sampleCfg ["src/main.lean", "other/file.txt"] "other/file.txt" hunm,
    (areasInOverlap_zero_iff sampleCfg ["src/main.lean"]).mpr rfl⟩

end

end VbmAreas
