import OMAStatements.S_oeis_a055040_c2
import Mathlib

/-!
Refutation of the corrected (3×) g.f. reading of A055040 at the coefficient of x^61.

The statement (statements/oeis-a055040-c2.lean, correction edition of oeis-a055040) is
  A * (X^11 - X^10 - X + 1) = 3 * X(X+2)(X^2+X+1)(X^7+X^3+1)
with A = Sum_{n≥1} a(n) x^n, a(n) = Nat.nth IsTerm (n-1), IsTerm m := ∃ i j, m = 3^(2i+1)*(3j+2).

Taking the coefficient of x^61 on both sides: on the left
  coeff 61 (A * (X^11 - X^10 - X + 1)) = a 50 - a 51 - a 60 + a 61,
and on the right the polynomial 3 * X(X+2)(X^2+X+1)(X^7+X^3+1) has degree 11, so its
coefficient at x^61 is 0. The four sequence values are proved exactly via Nat.nth:
  a 50 = 402, a 51 = 411, a 60 = 483, a 61 = 486 = 3^5 * 2,
each by Nat.nth_count from an explicit IsTerm witness plus a kernel-checked count of the
smaller terms (Nat.count IsTerm v = k, decided by `decide` on a bounded, proved-correct
decidable instance; no native_decide, no axioms beyond the standard three). Then
  a 50 - a 51 - a 60 + a 61 = 402 - 411 - 483 + 486 = -6 ≠ 0,
contradicting the statement.

Prior art: the n = 61 failure of the 3× reading (a(61) = 486 vs coefficient 492) was made
public in the body of merged PR #10778 and is recorded in content/open_review.json under
flagged.oeis-a055040; the literal reading was refuted at x^1 by merged PRs #14184/#238342.
This file formalizes that already-public counterexample in Lean; it is not a new
counterexample. Exact arithmetic cross-checked in Python (worker-a055040-batch/
verify_a055040.py): mismatch list of the 3× reading through n = 61 is exactly [61].
-/

namespace R055040c2

open OMA.S_oeis_a055040_c2 PowerSeries Set

/-! ### A decidable instance for `IsTerm` with tight, proved bounds -/

/-- `IsTerm m` is decidable by checking the finitely many `i` with `3^(2i+1) ≤ m`
(`i ≤ Nat.log 3 m`) and testing `3^(2i+1) ∣ m` with quotient `≡ 2 mod 3`. -/
instance decidableIsTerm (m : ℕ) : Decidable (IsTerm m) :=
  decidable_of_iff
    (∃ i ∈ Finset.range (Nat.log 3 m + 1), 3 ^ (2 * i + 1) ∣ m ∧ (m / 3 ^ (2 * i + 1)) % 3 = 2)
    (by
      constructor
      · -- bounded ∃ → IsTerm m
        rintro ⟨i, _, hdvd, hmod⟩
        have hpos : 0 < 3 ^ (2 * i + 1) := pow_pos (by norm_num) _
        rcases hdvd with ⟨t, ht⟩
        have ht_div : m / 3 ^ (2 * i + 1) = t := by
          rw [ht, Nat.mul_div_cancel_left _ hpos]
        rw [ht_div] at hmod
        refine ⟨i, (t - 2) / 3, ?_⟩
        rw [ht]
        congr 1
        omega
      · -- IsTerm m → bounded ∃
        rintro ⟨i, j, h⟩
        have hpos : 0 < 3 ^ (2 * i + 1) := pow_pos (by norm_num) _
        have hle : 3 ^ (2 * i + 1) ≤ m := by
          rw [h]
          exact Nat.le_mul_of_pos_right _ (by omega : 0 < 3 * j + 2)
        have hlog : 2 * i + 1 ≤ Nat.log 3 m :=
          Nat.le_log_of_pow_le (by norm_num : 1 < 3) hle
        have hi : i < Nat.log 3 m + 1 := by omega
        refine ⟨i, Finset.mem_range.mpr hi, ?_, ?_⟩
        · refine ⟨3 * j + 2, ?_⟩
          rw [h]
        · rw [h, Nat.mul_div_cancel_left _ hpos]
          omega)

/-! ### Exact counts of smaller terms (kernel-checked `decide`) -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem count_facts :
    Nat.count IsTerm 402 = 49 ∧ Nat.count IsTerm 411 = 50 ∧
    Nat.count IsTerm 483 = 59 ∧ Nat.count IsTerm 486 = 60 := by
  decide

/-! ### The four sequence values via `Nat.nth_count` -/

theorem isTerm_402 : IsTerm 402 := ⟨0, 44, by norm_num⟩
theorem isTerm_411 : IsTerm 411 := ⟨0, 45, by norm_num⟩
theorem isTerm_483 : IsTerm 483 := ⟨0, 53, by norm_num⟩
theorem isTerm_486 : IsTerm 486 := ⟨2, 0, by norm_num⟩

theorem nth_49 : Nat.nth IsTerm 49 = 402 := by
  have h := Nat.nth_count (p := IsTerm) isTerm_402
  rw [(count_facts.1)] at h
  exact h

theorem nth_50 : Nat.nth IsTerm 50 = 411 := by
  have h := Nat.nth_count (p := IsTerm) isTerm_411
  rw [(count_facts.2.1)] at h
  exact h

theorem nth_59 : Nat.nth IsTerm 59 = 483 := by
  have h := Nat.nth_count (p := IsTerm) isTerm_483
  rw [(count_facts.2.2.1)] at h
  exact h

theorem nth_60 : Nat.nth IsTerm 60 = 486 := by
  have h := Nat.nth_count (p := IsTerm) isTerm_486
  rw [(count_facts.2.2.2)] at h
  exact h

theorem a50 : a 50 = 402 := by
  simp [a, nth_49]

theorem a51 : a 51 = 411 := by
  simp [a, nth_50]

theorem a60 : a 60 = 483 := by
  simp [a, nth_59]

theorem a61 : a 61 = 486 := by
  simp [a, nth_60]

/-! ### The coefficient of x^61 on both sides -/

theorem coeff61_lhs : coeff 61 (A * ((X : ℤ⟦X⟧) ^ 11 - X ^ 10 - X + 1)) =
    (a 50 : ℤ) - (a 51 : ℤ) - (a 60 : ℤ) + (a 61 : ℤ) := by
  rw [show A * ((X : ℤ⟦X⟧) ^ 11 - X ^ 10 - X + 1) = A * X ^ 11 - A * X ^ 10 - A * X ^ 1 + A by ring]
  simp only [map_add, map_sub, coeff_mul_X_pow']
  rw [if_pos (by norm_num : 11 ≤ 61), if_pos (by norm_num : 10 ≤ 61), if_pos (by norm_num : 1 ≤ 61)]
  simp only [A, coeff_mk]
  norm_num

theorem coeff61_rhs : coeff 61 ((3 : ℤ⟦X⟧) * (X * (X + 2) * (X ^ 2 + X + 1) * (X ^ 7 + X ^ 3 + 1))) = 0 := by
  have hR : (3 : ℤ⟦X⟧) * (X * (X + 2) * (X ^ 2 + X + 1) * (X ^ 7 + X ^ 3 + 1)) =
      3 * X ^ 11 + 9 * X ^ 10 + 9 * X ^ 9 + 6 * X ^ 8 + 3 * X ^ 7 + 9 * X ^ 6 + 9 * X ^ 5 +
      9 * X ^ 4 + 9 * X ^ 3 + 9 * X ^ 2 + 6 * X ^ 1 := by
    ring
  rw [hR]
  simp only [map_add, coeff_mul_X_pow']
  have h3 : (3 : ℤ⟦X⟧) = C (3 : ℤ) := by norm_num
  have h9 : (9 : ℤ⟦X⟧) = C (9 : ℤ) := by norm_num
  have h6 : (6 : ℤ⟦X⟧) = C (6 : ℤ) := by norm_num
  rw [h3, h9, h6]
  simp only [coeff_C]
  norm_num

end R055040c2

open OMA.S_oeis_a055040_c2 R055040c2 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055040_c2.main) := by
  intro h
  have z := congrArg (fun p : ℤ⟦X⟧ => coeff 61 p) h
  rw [coeff61_lhs, coeff61_rhs] at z
  rw [a50, a51, a60, a61] at z
  norm_num at z
