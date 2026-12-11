module

public import VbmContext.State
public import VbmContext.Prompt
public import VbmContext.Tail
public import VbmContext.Request
public import VbmContext.Excerpt
public import VbmContext.Elide
import VbmContextProofs.State
import VbmContextProofs.Prompt
import VbmContextProofs.Tail
import VbmContextProofs.Request
import VbmContextProofs.Excerpt
import VbmContextProofs.Elide

/-! # Non-vacuity witnesses for `VbmContextProofs`

Concrete examples showing the hypotheses of the conditional theorems are satisfiable:
* `State.KeysDistinct`, `compact_cited`, `apply_keysDistinct`
* `PrimaryPrompt.render` injectivity and `context` prefix stability
* `renderTail` boundedness, oversize dropping, and `Tail.marker`
* `request` / `historyOf` tail exclusion
* `excerpt` fit vs cut with non-empty head and tail
* `elideOld_decomp`, `elideOld_recent`, `ctx_elide_epoch_same`, `ctx_elide_idem`
-/

namespace VbmContext

@[expose] public section

/-! ### State witnesses -/

example :
    let f1 : Fact := { key := "k1", text := "v1", src := 0, pinned := false }
    let f2 : Fact := { key := "k2", text := "v2", src := 1, pinned := false }
    let o : Obligation := { id := 1, text := "check", met := false, cites := ["k1"] }
    let s : State := { goal := "g", obligations := [o], plan := ["p1", "p2"], facts := [f1, f2], open_ := [], work := [] }
    s.KeysDistinct ∧ f1 ∈ (compact 1 s).facts ∧ f2 ∈ (compact 1 s).facts := by
  dsimp only
  refine ⟨by simp [State.KeysDistinct], ?_, ?_⟩
  · exact compact_cited 1 _ { id := 1, text := "check", met := false, cites := ["k1"] }
      (by simp) rfl "k1" (by simp) _ (by simp) rfl
  · simp [compact, capFacts, protectedBy]

example :
    let s : State := { goal := "g", obligations := [], plan := [], facts := [], open_ := [], work := [] }
    let f : Fact := { key := "k", text := "v", src := 0, pinned := true }
    (s.apply (.addFact f)).KeysDistinct := by
  apply apply_keysDistinct
  simp [State.KeysDistinct]

/-! ### Prompt & Request witnesses -/

example :
    let p : PrimaryPrompt :=
      { version := 1, role := "worker", identity := "id", contract := "c", dispositions := "d", variant := "v" }
    (context p ["ws"] ["rest"]).take 6 = p.render :=
  context_take _ ["ws"] ["rest"]

example :
    let h0 : List String := ["init"]
    let cs : List Call := [{ reply := "r1", obs := "o1", tail := ["ephemeral"] }]
    "ephemeral" ∉ historyOf h0 cs := by
  apply tail_not_retained
  · simp
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    simp

/-! ### Tail witnesses -/

private inductive SlotName | mem | clock deriving DecidableEq

private def slotNameStr : SlotName → String
  | .mem => "mem"
  | .clock => "clock"

private def sampleSpec : EphemeralSpec SlotName :=
  { slots := [{ name := .mem, cap := 4 }, { name := .clock, cap := 10 }], totalCap := 12 }

example :
    let render : SlotName → Nat → Option String
      | .mem, _ => some "12345"
      | .clock, _ => some "42"
    let t := renderTail render id sampleSpec 42
    SlotName.mem ∈ t.dropped ∧ SlotName.clock ∈ t.shown ∧ t.dropped = [.mem] := by
  dsimp only
  have h12345 : ("12345" : String).utf8ByteSize = 5 := by decide
  have h42 : ("42" : String).utf8ByteSize = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply tail_oversize_named _ id 42 sampleSpec { name := .mem, cap := 4 } (by simp [sampleSpec]) "12345" rfl
    simp [h12345]
  · simp [renderTail, sampleSpec, tailGo, h12345, h42]
  · simp [renderTail, sampleSpec, tailGo, h12345, h42]

/-! ### Excerpt witnesses -/

example :
    fits 10 "hello" = true ∧ excerpt "cat" 10 0 "hello" = "hello" := by
  decide

example :
    let out := "abcdefghij"
    fits 8 out = false ∧ (excerptCut 8 out.toList).1 ≠ [] ∧ (excerptCut 8 out.toList).2.2 ≠ [] := by
  dsimp only
  refine ⟨by decide, ?_⟩
  exact excerpt_ends_nonempty 8 "abcdefghij" (by decide) (by decide)

/-! ### Elide witnesses -/

example :
    let b0 : Block := { role := .user, kind := "task", handle := 0, size := 10 }
    let b1 : Block := { role := .user, kind := "cat", handle := 1, size := 200, elided := true }
    let a1 : Block := { role := .assistant, kind := "a", handle := 2, size := 10 }
    let a2 : Block := { role := .assistant, kind := "a", handle := 3, size := 10 }
    let a3 : Block := { role := .assistant, kind := "a", handle := 4, size := 10 }
    let a4 : Block := { role := .assistant, kind := "a", handle := 5, size := 10 }
    let a5 : Block := { role := .assistant, kind := "a", handle := 6, size := 10 }
    let c : Ctx := { blocks := [b0, b1, a1, a2, a3, a4, a5], epoch := 0 }
    keepTurns < assistants (c.blocks.map Block.role) ∧
      (∃ b old rec, c.blocks = b :: (old ++ rec) ∧ elideOld keepTurns c.blocks = b :: (old.map Block.shrink ++ rec) ∧ rec ≠ [] ∧ assistants (rec.map Block.role) = keepTurns) ∧
      c.elide.elide = c.elide := by
  dsimp only
  have hkt : keepTurns < assistants ([Role.user, Role.user, Role.assistant, Role.assistant, Role.assistant, Role.assistant, Role.assistant]) := by
    decide
  refine ⟨hkt, elideOld_decomp keepTurns_pos hkt, ctx_elide_idem _⟩

example :
    let b : Block := { role := .user, kind := "cat", handle := 1, size := 200, elided := true }
    b.shrink = b ∧ b.bulky = false := by
  dsimp only
  exact ⟨shrink_elided rfl, by simp [Block.bulky]⟩

end

end VbmContext
