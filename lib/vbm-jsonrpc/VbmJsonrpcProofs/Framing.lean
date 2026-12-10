module

public import VbmJsonrpc.Framing
/-! # `VbmJsonrpcProofs.Framing`: newline-delimited framing properties -/
namespace VbmJsonrpcProofs

open VbmJsonrpc

@[expose] public section

theorem stripTrailingCr_append_cr (bs : List UInt8) :
    stripTrailingCr (bs ++ [0x0D]) = bs := by
  simp [stripTrailingCr, List.reverse_append]

theorem stripTrailingCr_no_cr (bs : List UInt8) (h : ∀ rest, bs ≠ rest ++ [0x0D]) :
    stripTrailingCr bs = bs := by
  unfold stripTrailingCr
  split
  · next rest heq =>
    exfalso
    apply h rest.reverse
    have := congrArg List.reverse heq
    simpa [List.reverse_reverse] using this
  · rfl

theorem splitLinesGo_no_lf (acc : List UInt8) (lines : List (List UInt8)) (bs : List UInt8)
    (hnolf : ∀ b ∈ bs, b ≠ 0x0A) :
    splitLinesGo acc lines bs =
      if (bs.reverse ++ acc).isEmpty then .ok lines.reverse else .error (.parseError .syntax) := by
  induction bs generalizing acc with
  | nil => simp [splitLinesGo]
  | cons b rest ih =>
    have hb : b ≠ 0x0A := hnolf b (by simp)
    have hbeq : (b == 0x0A) = false := beq_false_of_ne hb
    have hrest : ∀ x ∈ rest, x ≠ 0x0A := fun x hx => hnolf x (by simp [hx])
    simp only [splitLinesGo, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih (b :: acc) hrest]
    simp [List.reverse_cons, List.append_assoc]

theorem splitLines_empty : splitLines ByteArray.empty = .ok [] := by
  simp [splitLines, ByteArray.toList, ByteArray.toList.loop, splitLinesGo, Except.map]

theorem splitLines_torn_refused (bs : ByteArray) (hne : bs.toList ≠ [])
    (hnolf : ∀ b ∈ bs.toList, b ≠ 0x0A) :
    splitLines bs = .error (.parseError .syntax) := by
  unfold splitLines
  rw [splitLinesGo_no_lf [] [] bs.toList hnolf]
  simp [List.isEmpty_iff, hne, Except.map]

theorem splitLinesGo_single_line (acc : List UInt8) (lines : List (List UInt8))
    (line rest : List UInt8) (hnolf : ∀ b ∈ line, b ≠ 0x0A) :
    splitLinesGo acc lines (line ++ [0x0A] ++ rest) =
      let trimmed := stripTrailingCr (acc.reverse ++ line)
      let lines' := if trimmed.isEmpty then lines else trimmed :: lines
      splitLinesGo [] lines' rest := by
  induction line generalizing acc with
  | nil =>
    simp [splitLinesGo]
  | cons b bs ih =>
    have hb : b ≠ 0x0A := hnolf b (by simp)
    have hbeq : (b == 0x0A) = false := beq_false_of_ne hb
    have hbs : ∀ x ∈ bs, x ≠ 0x0A := fun x hx => hnolf x (by simp [hx])
    simp only [List.cons_append, splitLinesGo, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih (b :: acc) hbs]
    simp [List.reverse_cons, List.append_assoc]

theorem splitLines_single_line_list (line : List UInt8)
    (hne : ¬ (stripTrailingCr line).isEmpty)
    (hnolf : ∀ b ∈ line, b ≠ 0x0A) :
    (splitLinesGo [] [] (line ++ [0x0A])).map (fun ls => ls.map fun l => (⟨l.toArray⟩ : ByteArray)) =
      .ok [⟨(stripTrailingCr line).toArray⟩] := by
  have hgo := splitLinesGo_single_line [] [] line [] hnolf
  simp only [List.append_nil] at hgo
  rw [hgo]
  simp [hne, splitLinesGo, Except.map]

theorem splitLinesGo_blank_skipped (rest : List UInt8) :
    splitLinesGo [] [] (0x0A :: rest) = splitLinesGo [] [] rest := by
  simp [splitLinesGo, stripTrailingCr]

theorem splitLinesGo_crlf_blank_skipped (rest : List UInt8) :
    splitLinesGo [] [] (0x0D :: 0x0A :: rest) = splitLinesGo [] [] rest := by
  simp [splitLinesGo, stripTrailingCr]

theorem framePayload_data (p : Payload) :
    (framePayload p).data = (encodeBytes p).data.push 0x0A := by
  rfl

-- Non-vacuity witnesses
example : stripTrailingCr [0x61, 0x0D] = [0x61] := by decide
example : splitLinesGo [] [] [0x7b, 0x7d, 0x0a] = .ok [[0x7b, 0x7d]] := by rfl
example : splitLinesGo [] [] [0x7b, 0x7d, 0x0d, 0x0a] = .ok [[0x7b, 0x7d]] := by rfl
example : splitLinesGo [] [] [0x7b, 0x7d] = .error (.parseError .syntax) := by rfl
example : splitLinesGo [] [] [0x0d, 0x0a, 0x0a] = .ok [] := by rfl

end

end VbmJsonrpcProofs
