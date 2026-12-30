import OMAStatements.S_oeis_a110081
import Mathlib

/-!
# Reduction R2 for OEIS A110081: mod-6 obstruction and finite-expansion density zero

Splits the density-zero conjecture for OEIS A110081 into:
- `H1`: every term `k` satisfies `k % 6 = 1` and represents every integer as a finite
  base-3 sum with digits in `{0, 1, -k}`.
- `H2`: the set of positive integers `k` with `k % 6 = 1` whose digit set `{0, 1, -k}`
  represents every integer as a finite base-3 sum has natural density zero.
-/

namespace OMA.R_oeis_a110081_R2

open Classical

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a110081.IsTerm k →
    k % 6 = 1 ∧
    ∀ c : ℤ, ∃ ds : List ℤ,
      (∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k : ℤ)) ∧
      ds.foldr (fun d acc => d + 3 * acc) 0 = c

def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (((Finset.Icc 1 n).filter (fun k : ℕ =>
        1 ≤ k ∧ k % 6 = 1 ∧
        ∀ c : ℤ, ∃ ds : List ℤ,
          (∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k : ℤ)) ∧
          ds.foldr (fun d acc => d + 3 * acc) 0 = c)).card : ℝ) / n)
    Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110081.main := by
  intro h1 h2
  refine squeeze_zero ?_ ?_ h2
  · intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro n
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, hk.1.1, h1 k hk.1.1 hk.2⟩)

end OMA.R_oeis_a110081_R2
