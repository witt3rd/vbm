module

public import VbmRng.Core
public import VbmRng.Refusal
public import VbmRng.Mix
public import VbmRng.Stream
public import VbmRng.Split
public import VbmRng.Fraction
public import VbmRng.Below
public import VbmRng.Shuffle
public import VbmRng.Bernoulli
import VbmRngProofs.Core
import VbmRngProofs.Refusal
import VbmRngProofs.Mix
import VbmRngProofs.Stream
import VbmRngProofs.Split
import VbmRngProofs.Fraction
import VbmRngProofs.Below
import VbmRngProofs.Shuffle
import VbmRngProofs.Bernoulli

/-! # Non-vacuity witnesses for `VbmRngProofs`

Concrete examples showing that the hypotheses of the conditional theorems across `VbmRngProofs`
(`Core`, `Refusal`, `Mix`, `Stream`, `Split`, `Fraction`, `Below`, `Shuffle`, and `Bernoulli`)
are satisfiable. -/

namespace VbmRngProofs

open VbmRng

@[expose] public section

/-! ### `Core`, `Refusal`, and `Mix` -/

/-- Witness: `libraryName_nonempty`, `refusal_ne_ok`, `invXorShift_xorshift`, and `mix_injective` hypotheses hold. -/
example :
    libraryName ≠ "" ∧
    (Except.error Refusal.boundZero : DrawWith Nat Nat) ≠ Except.ok (1, 2) ∧
    (1 ≤ 30 ∧ 30 ≤ 63) ∧
    invXorShift 30 ((0x0123456789ABCDEF : UInt64) ^^^ ((0x0123456789ABCDEF : UInt64) >>> 30)) =
      0x0123456789ABCDEF ∧
    mix 1 ≠ mix 2 := by
  refine ⟨libraryName_nonempty, refusal_ne_ok _ _, ⟨by decide, by decide⟩, ?_, by decide +kernel⟩
  exact invXorShift_xorshift 30 (by decide) (by decide) 0x0123456789ABCDEF

/-! ### `Stream` and `Split` (`at_ne`, `at_surjective`, `childKey_ne`, `split_key_eq`, `split_key_ne`) -/

/-- Witness: `Stream.at_ne`, `Stream.at_surjective`, `childKey_ne`, and `Stream.split_key_eq` hypotheses hold. -/
example :
    (0 : UInt64) ≠ 1 ∧
    (Stream.ofSeed 1).«at» 0 ≠ (Stream.ofSeed 1).«at» 1 ∧
    (∃ i, (Stream.ofKey 1).«at» i = 0x5692161D100B05E5) ∧
    (Stream.ofSeed 1).key = ((Stream.ofSeed 1).advance 7).key ∧
    (Stream.ofSeed 1).split 0 = ((Stream.ofSeed 1).advance 7).split 0 ∧
    ((Stream.ofSeed 1).split 0).key ≠ ((Stream.ofSeed 1).split 1).key := by
  refine ⟨by decide +kernel, Stream.at_ne _ (by decide +kernel), Stream.at_surjective _ _, rfl,
    Stream.split_key_eq 0 rfl, Stream.split_key_ne _ (by decide +kernel)⟩

/-! ### `Below` (`uniformBelow_lt`, `uniformBelowWith_advance`, `accepted_gt_half`, `uniformBelow_exact`) -/

/-- Witness: `uniformBelow` success, advance, accepted fraction, and exactness hypotheses hold. -/
example :
    uniformBelow 10 (Stream.ofSeed 1) = .ok (0, (Stream.ofSeed 1).advance 1) ∧
    (0 < 10 ∧ 10 ≤ 2 ^ 64) ∧
    2 ^ 63 < 2 ^ 64 - threshold 10 ∧
    uniformBelowWith 64 10 (Stream.ofSeed 1) ≠ .error .fuelExhausted ∧
    (List.range (2 ^ 64)).countP (fun w => decide (threshold 10 ≤ w ∧ w % 10 = 3)) =
      (2 ^ 64 - threshold 10) / 10 := by
  refine ⟨rfl, (uniformBelow_lt draw_ten).2, accepted_gt_half (by decide) (by decide),
    uniformBelowWith_ne_fuelExhausted (by decide) _, uniformBelow_exact (by decide) 3 (by decide)⟩

/-! ### `Fraction` (`uniformFraction_lt`, `uniformFraction_advance`, `uniformFraction_exact`) -/

/-- Witness: `uniformFraction` success, range, consumption, and exactness hypotheses hold. -/
example :
    uniformFraction 8 (Stream.ofSeed 1) =
      .ok ({ num := 21, bits := 8 }, (Stream.ofSeed 1).advance 1) ∧
    (21 < 2 ^ 8 ∧ 1 ≤ 8 ∧ 8 ≤ 64) ∧
    (List.range (2 ^ 64)).countP (fun w => decide (w / 2 ^ (64 - 8) = 21)) = 2 ^ (64 - 8) ∧
    uniformFraction 0 (Stream.ofSeed 1) = .error .fractionBitsOutOfRange := by
  have hlt := uniformFraction_lt fraction_eight
  exact ⟨rfl, ⟨hlt.1, hlt.2.2⟩, uniformFraction_exact (by decide) 21 (by decide), uniformFraction_zero _⟩

/-! ### `Shuffle` (`shuffle_perm`, `shuffleWith_length`, `shuffle_advance`, `shuffleWith_refuses`, `shuffleWith_error`) -/

/-- Witness: `shuffle` permutation, length, consumption, and refusal hypotheses hold. -/
example :
    List.Perm [2, 1, 4, 3, 7, 5, 8, 9, 6, 0] (List.range 10) ∧
    [2, 1, 4, 3, 7, 5, 8, 9, 6, 0].length = (List.range 10).length ∧
    (∃ k, (List.range 10).length - 1 ≤ k ∧ k ≤ rejectionFuel * ((List.range 10).length - 1) ∧
      (Stream.ofSeed 1).advance 9 = (Stream.ofSeed 1).advance k.toUInt64) ∧
    shuffleWith 0 [1, 2] (Stream.ofSeed 1) = .error .fuelExhausted ∧
    (∃ i st'', i + 2 ≤ [1, 2].length ∧ uniformBelowWith 0 (i + 2) st'' = .error .fuelExhausted) := by
  refine ⟨shuffle_perm shuffle_ten, shuffleWith_length shuffle_ten, shuffle_advance shuffle_ten,
    shuffleWith_refuses (by decide) (uniformBelowWith_zero_fuel (by decide) (by decide) _),
    shuffleWith_error (show shuffleWith 0 [1, 2] (Stream.ofSeed 1) = .error .fuelExhausted by rfl)⟩

/-! ### `Bernoulli` (`bernoulli_zero_ok`, `bernoulli_full_ok`, `bernoulli_exact`, `bernoulli_advance`) -/

/-- Witness: `bernoulli` certain cases, exactness, refusal, and advance hypotheses hold. -/
example :
    (∃ st', bernoulli 0 1 (Stream.ofSeed 1) = .ok (false, st')) ∧
    (∃ st', bernoulli ((1 : Nat) : Int) 1 (Stream.ofSeed 1) = .ok (true, st')) ∧
    (List.range (2 ^ 64)).countP (fun w => decide (threshold 3 ≤ w ∧ (w % 3 : Nat) < (1 : Int).toNat)) =
      (1 : Int).toNat * ((2 ^ 64 - threshold 3) / 3) ∧
    bernoulli (-1) 3 (Stream.ofSeed 1) = .error .probabilityOutOfRange ∧
    (∃ k, 1 ≤ k ∧ k ≤ rejectionFuel ∧ (Stream.ofSeed 1).advance 1 = (Stream.ofSeed 1).advance k.toUInt64) := by
  refine ⟨bernoulli_zero_ok (by decide) (by decide) (by decide) _,
    bernoulli_full_ok (by decide) (by decide) (by decide) _,
    (bernoulli_exact (num := 1) (den := 3) (by decide) (by decide) (by decide)).1,
    bernoulli_neg (by decide) (by decide) _,
    bernoulli_advance (show bernoulli 0 1 (Stream.ofSeed 1) = .ok (false, (Stream.ofSeed 1).advance 1) by rfl)⟩

end

end VbmRngProofs
