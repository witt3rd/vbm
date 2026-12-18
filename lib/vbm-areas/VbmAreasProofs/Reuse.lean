module

public import VbmAreas.Shared
import VbmAreasProofs.Decide
/-! # The reuse decision: proofs (S5) -/
namespace VbmAreas

@[expose] public section

variable (cfg : Config) (mine moved : Decision) (passed : List String)

theorem mem_reused (n : String) : n ∈ (Reuse.decide cfg mine moved passed).reused ↔
    n ∈ mine.run ∧ cfg.hasSteps n = true ∧ Reuse.stands mine moved passed n = true := by
  simp only [Reuse.decide, List.mem_filter, and_assoc]

theorem mem_rerun (n : String) : n ∈ (Reuse.decide cfg mine moved passed).rerun ↔
    n ∈ mine.run ∧ cfg.hasSteps n = true ∧ Reuse.stands mine moved passed n = false := by
  simp only [Reuse.decide, List.mem_filter, Bool.not_eq_true', and_assoc]

theorem stands_iff (n : String) : Reuse.stands mine moved passed n = true ↔
    mine.full = false ∧ moved.full = false ∧ n ∈ passed ∧ n ∉ moved.touched := by
  simp [Reuse.stands, Bool.and_eq_true, and_assoc]

/-- An area that `moved` touches is never reused: rules out a verdict kept over a path that changed under it. -/
theorem touched_not_reused (n : String) (h : n ∈ moved.touched) : n ∉ (Reuse.decide cfg mine moved passed).reused := by
  rw [mem_reused, stands_iff]; grind

/-- When `mine` is full nothing is reused: rules out reusing a verdict of a landing that ran everything for a reason. -/
theorem mine_full_nothing (h : mine.full = true) : (Reuse.decide cfg mine moved passed).reused = [] := by
  apply List.eq_nil_iff_forall_not_mem.2; intro n hn
  rw [mem_reused, stands_iff] at hn; simp [h] at hn

/-- When `moved` is full nothing of mine is reused and everything of mine that ran and has steps runs again: rules out reuse across an unmapped or gate-defining trunk change. -/
theorem moved_full_all_rerun (h : moved.full = true) :
    (Reuse.decide cfg mine moved passed).reused = [] ∧ ∀ n, n ∈ (Reuse.decide cfg mine moved passed).rerun ↔ n ∈ mine.run ∧ cfg.hasSteps n = true := by
  refine ⟨?_, fun n => ?_⟩
  · apply List.eq_nil_iff_forall_not_mem.2; intro n hn
    rw [mem_reused, stands_iff] at hn; simp [h] at hn
  · rw [mem_rerun]
    have : Reuse.stands mine moved passed n = false := by simp [Reuse.stands, h]
    simp [this]

/-- A stepless area (one with no steps, `inert` included) is neither reused nor re-run. -/
theorem stepless_neither (n : String) (h : cfg.hasSteps n = false) :
    n ∉ (Reuse.decide cfg mine moved passed).reused ∧ n ∉ (Reuse.decide cfg mine moved passed).rerun := by
  rw [mem_reused, mem_rerun]; simp [h]

/-- Reused and re-run are disjoint: rules out an area both kept and run again. -/
theorem disjoint (n : String) : n ∈ (Reuse.decide cfg mine moved passed).reused → n ∉ (Reuse.decide cfg mine moved passed).rerun := by
  rw [mem_reused, mem_rerun]; intro ⟨_, _, h⟩ ⟨_, _, h'⟩; rw [h] at h'; cases h'

/-- Together they are exactly the areas of mine that ran and have steps: no such area is dropped, none is invented. -/
theorem reused_or_rerun (n : String) : (n ∈ (Reuse.decide cfg mine moved passed).reused ∨ n ∈ (Reuse.decide cfg mine moved passed).rerun) ↔
    n ∈ mine.run ∧ cfg.hasSteps n = true := by
  rw [mem_reused, mem_rerun]
  cases Reuse.stands mine moved passed n <;> simp

/-- Only a passed area is reused; an area that did not pass runs again (fails toward running). -/
theorem reused_passed (n : String) (h : n ∈ (Reuse.decide cfg mine moved passed).reused) : n ∈ passed ∧ n ∈ mine.run ∧ cfg.hasSteps n = true := by
  rw [mem_reused, stands_iff] at h; grind

theorem unpassed_rerun (n : String) (hr : n ∈ mine.run) (hs : cfg.hasSteps n = true) (h : n ∉ passed) :
    n ∈ (Reuse.decide cfg mine moved passed).rerun := by
  rw [mem_rerun]
  have : Reuse.stands mine moved passed n = false := by
    cases e : Reuse.stands mine moved passed n
    · rfl
    · rw [stands_iff] at e; exact absurd e.2.2.1 h
  exact ⟨hr, hs, this⟩

/-- The areas with steps are the declared ones whose steps are not empty. -/
theorem hasSteps_iff (n : String) : cfg.hasSteps n = true ↔ ∃ a ∈ cfg.file.areas, a.name = n ∧ a.steps ≠ [] := by
  simp [Config.hasSteps, List.any_eq_true, Bool.and_eq_true]

/-! ## Soundness, under a stated model

A verdict is a function of the contents of the paths. The hypothesis `Reads`: the steps of an area read only the paths it owns, so its verdict is a function of the contents of those paths. -/

/-- The model of soundness: the verdict `v` of area `a` depends only on the contents of the paths `a` owns. -/
def Reads {α : Type} (a : Area) (v : (String → α) → Bool) : Prop :=
  ∀ w w' : String → α, (∀ p, a.owns p = true → w p = w' p) → v w = v w'

/-- Reuse is sound under `Reads`: if the contents on the new base differ from the old only at paths the trunk's changes `cs` name (rename ends included),
the area is in `reused`, it passed on the old base, and the verdicts of mine's areas read only owned paths, then it passes on the new base.
Rules out a reused verdict that depends on a path the trunk changed. -/
theorem reuse_sound {α : Type} (f : Areas) (hf : cfg.areas = some f) (cs : List Change) (rc : Bool) (mine : Decision) (passed : List String)
    (verdict : String → (String → α) → Bool) (hr : ∀ a ∈ f.file.areas, Reads a (verdict a.name))
    (w1 w2 : String → α) (hp : ∀ n, n ∈ passed → verdict n w1 = true)
    (hd : ∀ p, w1 p ≠ w2 p → ∃ ch ∈ cs, ∃ c ∈ ch.split, c.path = p)
    (a : Area) (ha : a ∈ f.file.areas) (hre : a.name ∈ (Reuse.decide cfg mine (cfg.decide cs rc) passed).reused) :
    verdict a.name w2 = true := by
  have hnt := touched_not_reused cfg mine (cfg.decide cs rc) passed a.name
  have hpass := (reused_passed cfg mine (cfg.decide cs rc) passed a.name hre).1
  have hsame : verdict a.name w1 = verdict a.name w2 := by
    apply hr a ha
    intro p hown
    by_cases hne : w1 p = w2 p
    · exact hne
    · obtain ⟨ch, hch, c, hc, hcp⟩ := hd p hne
      have := owned_touched_file cfg cs rc f hf ch hch c hc a ha (by rw [hcp]; exact hown)
      exact absurd this (fun ht => hnt ht hre)
  rw [← hsame]; exact hp _ hpass

/-! ## Worked cases -/

private def core : Area := ⟨"core", ["core/*.py"], [], [⟨"make test", none⟩]⟩
private def docs : Area := ⟨"docs", ["docs/*.md"], [], []⟩
private def lib : Area := ⟨"lib", ["lib/*"], [], [⟨"make lib", none⟩]⟩
private def cfg1 : Config := ⟨some ⟨⟨1, [core, docs, lib]⟩, by decide +kernel⟩, [], [], []⟩
private def mineD : Decision := cfg1.decide [⟨.modified, "core/a.py", none⟩, ⟨.modified, "docs/a.md", none⟩, ⟨.modified, "lib/x", none⟩] false
private def movedD (p : String) : Decision := cfg1.decide [⟨.modified, p, none⟩] false

-- non-vacuity: core and lib passed; the trunk touched lib only: core is reused, lib runs again, docs (no steps) is neither.
example : Reuse.decide cfg1 mineD (movedD "lib/y") ["core", "lib", "docs"] = ⟨["core"], ["lib"]⟩ := by decide +kernel
-- the trunk moved a path no area owns or encloses: everything runs again.
example : Reuse.decide cfg1 mineD (movedD "notes.txt") ["core", "lib"] = ⟨[], ["core", "lib"]⟩ := by decide +kernel
-- a full mine reuses nothing; a failed area runs again.
example : (Reuse.decide cfg1 (cfg1.decide [] true) (movedD "lib/y") ["core", "lib"]).reused = [] := by decide +kernel
example : Reuse.decide cfg1 mineD (movedD "docs/b.md") ["lib"] = ⟨["lib"], ["core"]⟩ := by decide +kernel
-- an area that no change owns is not in mine and so not in the outcome.
example : Reuse.decide cfg1 (cfg1.decide [⟨.modified, "lib/x", none⟩] false) (movedD "lib/y") ["lib"] = ⟨[], ["lib"]⟩ := by decide +kernel

-- non-vacuity of `reuse_sound`: the verdict of `core` reads only `core/a.py`, an owned path, so `Reads` holds; the area is reused; the hypotheses are met.
private def vCore (w : String → Nat) : Bool := w "core/a.py" == 1
example : Reads core vCore := by
  intro w w' h
  have : w "core/a.py" = w' "core/a.py" := h _ (by decide +kernel)
  simp [vCore, this]
example : "core" ∈ (Reuse.decide cfg1 mineD (movedD "lib/y") ["core", "lib"]).reused := by decide +kernel
example : ∀ p, (fun _ => (0 : Nat)) p ≠ (fun q => if q = "lib/y" then 1 else 0) p → ∃ ch ∈ [Change.mk .modified "lib/y" none], ∃ c ∈ ch.split, c.path = p := by
  intro p h
  have hp : p = "lib/y" := by
    by_cases hne : p = "lib/y"
    · exact hne
    · exfalso; apply h; simp [hne]
  exact ⟨⟨.modified, "lib/y", none⟩, by simp, ⟨.modified, "lib/y", none⟩, by simp [Change.split], hp.symm⟩

theorem judge_moved (h : moved.gateDefining ≠ []) :
    (Reuse.assess cfg mine moved passed).reused = [] ∧
    ∀ n, n ∈ (Reuse.assess cfg mine moved passed).rerun ↔ n ∈ mine.run ∧ cfg.hasSteps n = true := by
  simp only [Reuse.assess, ite_eq_right h]
  refine ⟨?_, fun n => ?_⟩
  · apply List.eq_nil_iff_forall_not_mem.2
    intro n hn
    rw [mem_reused, stands_iff] at hn
    simp at hn
  · simp [mem_rerun, Reuse.stands]

theorem judge_stable (h : moved.gateDefining = []) :
    Reuse.assess cfg mine moved passed = Reuse.decide cfg mine moved passed := by
  simp [Reuse.assess, h]

private def canary : Decision := { movedD "lib/y" with gateDefining := [".land/areas.json"] }
example : canary.full = false ∧ canary.gateDefining ≠ [] ∧
    Reuse.decide cfg1 mineD canary ["core", "lib"] = ⟨["core"], ["lib"]⟩ ∧
    Reuse.assess cfg1 mineD canary ["core", "lib"] = ⟨[], ["core", "lib"]⟩ := by decide +kernel
example : (movedD "lib/y").gateDefining = [] ∧
    Reuse.assess cfg1 mineD (movedD "lib/y") ["core", "lib"] = ⟨["core"], ["lib"]⟩ := by decide +kernel

theorem agrees_iff (plan report : Reuse) : plan.agrees report = true ↔
    ∀ n, (n ∈ report.reused ↔ n ∈ plan.reused) ∧ (n ∈ report.rerun ↔ n ∈ plan.rerun) := by
  rw [Reuse.agrees, decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d⟩ n
    exact ⟨⟨fun h => b h, fun h => a h⟩, ⟨fun h => d h, fun h => c h⟩⟩
  · intro h
    exact ⟨fun {_} => (h _).1.mpr, fun {_} => (h _).1.mp,
           fun {_} => (h _).2.mpr, fun {_} => (h _).2.mp⟩

theorem reported_partition (report : Reuse)
    (ok : (Reuse.assess cfg mine moved passed).agrees report = true) (n : String) :
    ((n ∈ report.reused ∨ n ∈ report.rerun) ↔ n ∈ mine.run ∧ cfg.hasSteps n = true) ∧
    (n ∈ report.reused → n ∉ report.rerun) := by
  obtain ⟨a,b⟩ := (agrees_iff _ _).mp ok n
  rw [a,b,Reuse.assess]
  exact ⟨reused_or_rerun _ _ _ _ _, disjoint _ _ _ _ _⟩

theorem reported_judge_move (report : Reuse) (gate : moved.gateDefining ≠ [])
    (ok : (Reuse.assess cfg mine moved passed).agrees report = true) : report.reused = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro n
  rw [((agrees_iff _ _).mp ok n).1, (judge_moved cfg mine moved passed gate).1]
  simp

example : (Reuse.assess cfg1 mineD (movedD "lib/y") ["core", "lib"]).agrees ⟨["core"], ["lib"]⟩ = true ∧
    (Reuse.assess cfg1 mineD (movedD "lib/y") ["core", "lib"]).agrees ⟨["lib"], ["core"]⟩ = false ∧
    canary.gateDefining ≠ [] ∧
    (Reuse.assess cfg1 mineD canary ["core", "lib"]).agrees ⟨[], ["lib", "core"]⟩ = true := by decide +kernel

theorem freshPass_iff (r : StepReceipt) (e : StepIdentity) :
    r.freshPass e = true ↔ r.outcome = .passed ∧ r.identity.candidate = e.candidate ∧
    r.identity.judge = e.judge ∧ r.identity.area = e.area ∧ r.identity.step = e.step ∧
    r.identity.dependencies = e.dependencies ∧ r.identity.attempt = e.attempt := by
  rcases r with ⟨⟨_, _, _, _, _, _⟩, _⟩
  cases e
  simp [StepReceipt.freshPass]

theorem stale_attempt_rejected (r : StepReceipt) (e : StepIdentity)
    (old : r.identity.attempt ≠ e.attempt) : r.freshPass e = false := by
  have ne : r.identity ≠ e := fun h => old (congrArg StepIdentity.attempt h)
  simp [StepReceipt.freshPass, ne]

private def requiredStep : StepIdentity := ⟨"c", "j", "core", ⟨"build", none⟩, "deps", "second"⟩
private def earlier : StepReceipt := ⟨{ requiredStep with attempt := "first" }, .passed⟩
example : earlier.identity.attempt ≠ requiredStep.attempt ∧ earlier.freshPass requiredStep = false ∧
    StepReceipt.freshPass ⟨requiredStep, .unavailable⟩ requiredStep = false ∧
    StepReceipt.freshPass ⟨requiredStep, .failed⟩ requiredStep = false ∧
    StepReceipt.freshPass ⟨requiredStep, .passed⟩ requiredStep = true := by decide +kernel

theorem covers_iff (required : List StepIdentity) (evidence : List StepReceipt) :
    StepReceipt.covers required evidence = true ↔ ∀ e ∈ required,
      (∃ r ∈ evidence, r.outcome = .passed ∧ r.identity = e) ∧
      (∀ r ∈ evidence, r.identity = e → r.outcome = .passed) := by
  simp only [StepReceipt.covers, StepReceipt.freshPass, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]

theorem empty_evidence (required : List StepIdentity) :
    StepReceipt.covers required [] = true ↔ required = [] := by
  cases required <;> simp [StepReceipt.covers]

theorem duplicate_evidence (required : List StepIdentity) (rs : List StepReceipt) :
    StepReceipt.covers required (rs ++ rs) = StepReceipt.covers required rs := by
  simp [StepReceipt.covers, List.any_append, List.all_append]

private def success : StepReceipt := ⟨requiredStep, .passed⟩
example : StepReceipt.covers [requiredStep] [earlier, success] = true ∧
    StepReceipt.covers [requiredStep, earlier.identity] [success, success] = false ∧
    StepReceipt.covers [requiredStep] [success, ⟨requiredStep, .failed⟩] = false ∧
    StepReceipt.covers [requiredStep] [⟨requiredStep, .unavailable⟩, success] = false := by decide +kernel

theorem supports_iff (b : Baseline) (plan : Reuse) (e : StepIdentity) (rs : List StepReceipt) :
    b.supports plan e rs = true ↔ (b.attempt ≠ e.attempt ∧ e.area ∈ plan.reused) ∧
      StepReceipt.covers [b.source e] rs = true := by
  simp only [Baseline.supports, Bool.and_eq_true, decide_eq_true_eq]

/-- The verdict depends only on judge, area, step and its complete input snapshot. -/
theorem prior_sound (b : Baseline) (plan : Reuse) (e : StepIdentity) (rs : List StepReceipt)
    (verdict : String → String → Step → String → Prop)
    (truth : ∀ r ∈ rs, r.outcome = .passed →
      verdict r.identity.judge r.identity.area r.identity.step r.identity.dependencies)
    (ok : b.supports plan e rs = true) :
    verdict e.judge e.area e.step e.dependencies := by
  have covered := (supports_iff b plan e rs).mp ok |>.2
  obtain ⟨r, hr, hp, hi⟩ := ((covers_iff _ _).mp covered (b.source e) (by simp)).1
  have h := truth r hr hp
  rw [hi] at h
  exact h

theorem no_prior_after_gate (b : Baseline) (e : StepIdentity) (rs : List StepReceipt)
    (gate : moved.gateDefining ≠ []) :
    b.supports (Reuse.assess cfg mine moved passed) e rs = false := by
  simp [Baseline.supports, (judge_moved cfg mine moved passed gate).1]

private def baseRun : Baseline := ⟨"old", "first"⟩
private def original : StepReceipt := ⟨baseRun.source requiredStep, .passed⟩
private def mixed := Reuse.assess cfg1 mineD (movedD "lib/y") ["core", "lib"]
example : baseRun.supports mixed requiredStep [original] = true ∧
    baseRun.supports mixed requiredStep [success] = false ∧
    baseRun.supports mixed requiredStep [earlier] = false ∧
    baseRun.supports mixed { requiredStep with dependencies := "changed" } [original] = false ∧
    baseRun.supports mixed requiredStep [original, { original with outcome := .failed }] = false ∧
    canary.gateDefining ≠ [] := by decide +kernel

example : (∀ r ∈ [original], r.outcome = .passed → r.identity.step = ⟨"build", none⟩) ∧
    baseRun.supports mixed requiredStep [original] = true := by
  constructor
  · intro r hr _; simp only [List.mem_singleton] at hr; subst r; rfl
  · decide +kernel

theorem eligible_iff (x : Execution) (report : Reuse) (b : Baseline) (rs : List StepReceipt) :
    x.eligible cfg mine moved passed report b rs = true ↔
    let plan := Reuse.assess cfg mine moved passed
    plan.agrees report = true ∧ ∀ a ∈ cfg.file.areas, a.name ∈ mine.run → ∀ s ∈ a.steps,
      let e := x.expected a.name s
      (a.name ∈ plan.rerun ∧ StepReceipt.covers [e] rs = true) ∨
      ((b.attempt ≠ e.attempt ∧ e.area ∈ plan.reused) ∧ StepReceipt.covers [b.source e] rs = true) := by
  simp [Execution.eligible, supports_iff]
  grind

private def ctx : Execution := ⟨"c", "j", "second", fun _ _ => "deps"⟩
private def runLib := ctx.expected "lib" ⟨"make lib", none⟩
private def priorCore := baseRun.source (ctx.expected "core" ⟨"make test", none⟩)
private def accepts := ctx.eligible cfg1 mineD (movedD "lib/y") ["core", "lib"] mixed baseRun
example : accepts [⟨priorCore, .passed⟩, ⟨runLib, .passed⟩] = true ∧
    accepts [⟨priorCore, .passed⟩] = false ∧ accepts [⟨runLib, .passed⟩] = false ∧
    accepts [⟨priorCore, .passed⟩, ⟨{runLib with step := ⟨"make lib", some "other"⟩}, .passed⟩] = false := by decide +kernel

theorem shared_iff (rs : List Observation) (e : StepIdentity) :
    Observation.covers rs e = true ↔ (∃ r ∈ rs, r.key = e.invocation) ∧
      ∀ r ∈ rs, r.key = e.invocation → r.outcome = .passed := by
  simp only [Observation.covers, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]

theorem sharing_exact (a b : StepIdentity) :
    (∀ rs, Observation.covers rs a = Observation.covers rs b) ↔ a.invocation = b.invocation := by
  constructor
  · intro h
    have one := h [⟨a.invocation, .passed⟩]
    simpa [Observation.covers] using one
  · intro h rs
    simp only [Observation.covers, h]

private def physical : Observation := ⟨requiredStep.invocation, .passed⟩
example : Observation.covers [physical] requiredStep = true ∧
    Observation.covers [physical] {requiredStep with area := "other"} = true ∧
    Observation.covers [physical] {requiredStep with area := "other", dependencies := "different"} = false ∧
    Observation.covers [physical, {physical with outcome := .failed}] requiredStep = false := by decide +kernel

theorem issue_exact (k : Invocation) (t : Termination) :
    (k.issue t).key = k ∧ ((k.issue t).outcome = .passed ↔ t = .exited 0) ∧
    ((k.issue t).outcome = .failed ↔ ∃ n, t = .exited (n+1)) := by
  cases t with
  | exited n => cases n <;> simp [Invocation.issue]
  | _ => simp [Invocation.issue]

theorem attribution_exact (rs : List Observation) (e : StepIdentity) :
    StepReceipt.covers [e] (Observation.attributeTo rs e) = Observation.covers rs e := by
  apply Bool.eq_iff_iff.mpr
  rw [covers_iff, shared_iff]
  simp [Observation.attributeTo, List.mem_filterMap]
  grind

example : let k := requiredStep.invocation
    (k.issue (.exited 124)).outcome = .failed ∧ (k.issue .timedOut).outcome = .unavailable ∧
    StepReceipt.covers [requiredStep] (Observation.attributeTo
      [k.issue (.exited 0), k.issue .unknown] requiredStep) = false := by decide +kernel

end

end VbmAreas
