module

public import VbmDecision
import VbmDecisionProofs.Audit
import VbmDecisionProofs.Battery
import VbmDecisionProofs.Check
import VbmDecisionProofs.Decode
import VbmDecisionProofs.Limits
import VbmDecisionProofs.Message
import VbmDecisionProofs.Prob
import VbmDecisionProofs.Refusal
import VbmDecisionProofs.Truth

/-! # Non-vacuity witnesses for `VbmDecisionProofs`

Concrete examples showing that the hypotheses of the conditional theorems in `VbmDecisionProofs`
(including `Audit`, `Battery`, `Decode`, `Message`, `Truth`, `Check`, and `Prob`) are satisfiable. -/

namespace VbmDecisionProofs

open VbmDecision

@[expose] public section

private def wp (n : Nat) (h : n ≤ 1000000 := by decide) : Prob := ⟨n, h⟩

/-! ### Audit (`audit_roundtrip`, `audit_faithful`, `audit_total_on_refusal`) -/

private def wqNoul : Question := .noul "Is the invoice overdue?" none
private def wqBox : Question := .box "Where is the total?"
private def wBnd : Binding := ⟨"acme/alpha-2026", none, .noul (wp 200000) (wp 900000)⟩
private def wReq : Request :=
  ⟨"acme/alpha-2026", .arr [.str "The invoice is overdue."], [("overdue", wqNoul), ("area", wqBox)]⟩
private def wResp : Response :=
  ⟨"r1", "alpha-2026-11-01", "acme-cloud",
    [("overdue", .noul (wp 973100)),
     ("area", .box ⟨wp 600000, wp 200000, wp 100000, wp 900000⟩ (wp 800000))],
    ⟨12, 3, ⟨false, 4, -4⟩⟩⟩

/-- Witness: `audit_roundtrip` (`r.Valid`) and `audit_faithful` / `audit_total_on_refusal` hypotheses hold. -/
example :
    let recOk : AuditRecord :=
      ⟨1, 1000, "acme/alpha-2026", "alpha-2026-11-01", "acme-cloud", "r1",
        "overdue", wqNoul, .noul (wp 973100), wBnd, .decided .yes⟩
    recOk.Valid ∧
    AuditRecord.ofJ recOk.toJ = .ok recOk ∧
    wReq.questions.lookup "area" = some wqBox ∧
    wResp.answers.lookup "area" = some (.box ⟨wp 600000, wp 200000, wp 100000, wp 900000⟩ (wp 800000)) ∧
    decide ⟨"acme/alpha-2026", none, .box (wp 500000)⟩ ⟨wReq.model, wResp.model⟩ wqBox
      (.box ⟨wp 600000, wp 200000, wp 100000, wp 900000⟩ (wp 800000)) = .refused ⟨.boxInverted, "box"⟩ := by
  dsimp only
  refine ⟨⟨trivial, .inl trivial⟩, rfl, rfl, rfl, rfl⟩

/-! ### Battery (`battery_score_range`, `battery_score_monotone`, `battery_fail_closed`, `table_gapless_total`) -/

private inductive WOut where
  | reject | review | approve
  deriving DecidableEq, Repr

private def wItA : Item WOut := ⟨"a", 2, .decidable, none⟩
private def wItB : Item WOut := ⟨"b", 1, .judgmental, none⟩
private def wBat : Battery WOut := ⟨[wItA, wItB]⟩
private def wTable : Table WOut :=
  ⟨[⟨.reject, 0, 3 / 10⟩, ⟨.review, 3 / 10, 7 / 10⟩, ⟨.approve, 7 / 10, 1⟩]⟩
private def wAns : Answers := [("a", .code true), ("b", .answer (.noul (wp 800000)))]

/-- Witness: `battery_score_monotone`, `battery_fail_closed`, and `table_gapless_total` hypotheses hold. -/
example :
    wBat.Valid ∧
    wTable.Valid ∧
    wTable.Gapless ∧
    (0 : Rat) ≤ 7 / 20 ∧ (7 / 20 : Rat) ≤ 1 ∧
    Battery.score [(2, wp 1000000), (1, wp 800000)] = .ok (14 / 15) ∧
    Battery.score [(2, wp 1000000), (1, wp 900000)] = .ok (29 / 30) ∧
    (evaluate wBat wTable wAns).map (·.verdict) = .ok (.decided .approve) := by
  decide +kernel

/-! ### Decode & Message (`Question.decodeAt_extra`, `Answer.decodeAt_extra`, `request_roundtrip`, `response_roundtrip`) -/

/-- Witness: `request_roundtrip` (`r.Valid`) and `response_roundtrip` (`r.Valid qs`) hold on concrete values. -/
example :
    let req : Request :=
      ⟨"acme/alpha-2026", .arr [.str "The invoice is overdue."], [("overdue", wqNoul)]⟩
    let resp : Response :=
      ⟨"r1", "alpha-2026-11-01", "acme-cloud", [("overdue", .noul (wp 973100))], ⟨12, 3, ⟨false, 4, -4⟩⟩⟩
    req.Valid ∧
    resp.Valid req.questions ∧
    (Request.encode req).bind Request.decode = .ok req ∧
    Response.decode req.questions (Response.encode resp) = .ok resp := by
  refine ⟨by decide +kernel, ?_, rfl, rfl⟩
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro na hna
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hna
  rcases hna with rfl
  simp [AnswerFits, wqNoul, WellFormed]

/-- Witness: `Question.decodeAt_unknownField` and `Question.decode_nestingTooDeep` hypotheses hold. -/
example :
    let kvs : List (String × J) := [("type", .str "noul"), ("instructions", .str "t"), ("extra", .null)]
    (kvs.map (·.1)).Nodup ∧
    "extra" ∉ qKeys .noul ∧
    Question.decodeAt "q" (.obj kvs) = .error ⟨.unknownField, "q.extra"⟩ ∧
    maxNestingDepth < J.depth (.arr [.str "a"]) + 32 := by
  dsimp only
  exact ⟨by decide, by decide, rfl, by decide⟩

end

end VbmDecisionProofs
