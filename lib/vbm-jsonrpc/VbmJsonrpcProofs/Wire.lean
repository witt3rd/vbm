module

public import VbmJsonrpc.Wire
/-! # `VbmJsonrpcProofs.Wire`: `intToNumber` / `numberToInt?` inverse -/
namespace VbmJsonrpcProofs

open VbmJsonrpc

@[expose] public section

def intPartVal : LeanJson.IntPart → Nat
  | .zero => 0
  | .nz lead rest => rest.foldl (fun acc d => acc * 10 + d.val) (lead.val + 1)

private theorem foldl_digits_eq (ds : List LeanJson.Digit) (init : Nat) :
    ds.foldl (fun acc d => acc * 10 + d.val) init =
    init * 10 ^ ds.length + ds.foldl (fun acc d => acc * 10 + d.val) 0 := by
  induction ds generalizing init with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (init * 10 + d.val), ih d.val, Nat.pow_succ', Nat.add_mul, ← Nat.mul_assoc, Nat.add_assoc]

private theorem natToDigits_head_pos (n fuel : Nat) (acc : List LeanJson.Digit)
    (hfuel : n < fuel) (hn : n > 0) :
    ∃ d rest, natToDigits n fuel acc = d :: rest ∧ d.val > 0 := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ f ih =>
    simp only [natToDigits]
    split
    · refine ⟨⟨n % 10, Nat.mod_lt _ (by decide)⟩, acc, rfl, ?_⟩
      simp; omega
    · apply ih <;> omega

private theorem natToDigits_foldl (n fuel : Nat) (acc : List LeanJson.Digit)
    (hfuel : n < fuel) (hn : n > 0) :
    (natToDigits n fuel acc).foldl (fun a d => a * 10 + d.val) 0 =
    n * 10 ^ acc.length + acc.foldl (fun a d => a * 10 + d.val) 0 := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ f ih =>
    simp only [natToDigits]
    split
    · simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
      rw [foldl_digits_eq]
      simp [Nat.mod_eq_of_lt ‹_›]
    · rw [ih (n / 10) _ (by omega) (by omega)]
      simp only [List.length_cons, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
      rw [foldl_digits_eq, Nat.pow_succ']
      have hdiv : (n / 10) * 10 + n % 10 = n := by omega
      calc
        n / 10 * (10 * 10 ^ acc.length) + ((n % 10) * 10 ^ acc.length + acc.foldl (fun a d => a * 10 + d.val) 0)
        _ = (n / 10 * 10 + n % 10) * 10 ^ acc.length + acc.foldl (fun a d => a * 10 + d.val) 0 := by
          rw [Nat.add_mul, ← Nat.mul_assoc, Nat.add_assoc]
        _ = n * 10 ^ acc.length + acc.foldl (fun a d => a * 10 + d.val) 0 := by rw [hdiv]

theorem intPartVal_natToIntPart (n : Nat) :
    intPartVal (natToIntPart n) = n := by
  unfold natToIntPart
  by_cases hn0 : n = 0
  · subst hn0; simp [intPartVal]
  · have hpos : n > 0 := Nat.pos_of_ne_zero hn0
    have hne : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d, rest, hdigits, hdpos⟩ := natToDigits_head_pos n (n + 1) [] (by omega) hpos
    rw [hdigits]
    have hdne : ¬ (d.val = 0) := by omega
    simp only [hdne, ↓reduceDIte, intPartVal]
    have hfold := natToDigits_foldl n (n + 1) [] (by omega) hpos
    rw [hdigits] at hfold
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, List.foldl_nil, Nat.add_zero,
      List.foldl_cons, Nat.zero_mul, Nat.zero_add] at hfold
    have hsub : (d.val - 1) + 1 = d.val := by omega
    rw [hsub]
    exact hfold

theorem numberToInt?_intToNumber (i : Int) :
    numberToInt? (intToNumber i) = some i := by
  unfold intToNumber
  by_cases hi0 : i = 0
  · subst hi0; simp [numberToInt?]
  · have hbeq : (i == 0) = false := beq_false_of_ne hi0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hneg
      simp only [numberToInt?, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hval := intPartVal_natToIntPart i.natAbs
      change some (-((intPartVal (natToIntPart i.natAbs) : Nat) : Int)) = some i
      rw [hval]
      congr 1
      omega
    · rename_i hnotneg
      simp only [numberToInt?, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hval := intPartVal_natToIntPart i.natAbs
      change some ((intPartVal (natToIntPart i.natAbs) : Nat) : Int) = some i
      rw [hval]
      congr 1
      omega

end

end VbmJsonrpcProofs
