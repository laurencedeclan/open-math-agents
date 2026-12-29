-- corrects: oeis-a055040
import Mathlib

/-!
# A055040 (correction edition c2): the 3× repaired generating function

Source: https://oeis.org/A055040
Corrects: oeis-a055040 (the literal transcription of the printed g.f. line).

WHY THIS EDITION. The OEIS formula line reads
G.f.: [x(x+2)(x^2+x+1)(x^7+x^3+1)]/(x^11-x^10-x+1) (conjectured),
but its expansion starts 2, 5, 8, 11, ... = A055048 = A055040/3, so the printed line is
missing a factor 3. The literal reading was already refuted at the coefficient of x^1
(a(1) = 6, not 2) by the merged disproofs of oeis-a055040 (PR #14184, refactor PR #238342;
another literal x^1 disproof is open as PR #16947). This edition states the obvious repair,
the printed right-hand side multiplied by 3, as its own problem so that it can be refuted
on its own terms.

THE REPAIRED CLAIM IS ALSO FALSE, first at n = 61: a(61) = 486 = 3^5 * 2, while the
repaired g.f. gives coefficient 492 (printed coefficient 164, times 3). The exact mismatch
list of the 3× reading through n = 61 is [61] alone; through n = 300 it is [61..300].
This n = 61 failure is not new mathematics: it was made public in the body of merged
PR #10778 (which added the parent statement) and is recorded in
content/open_review.json under flagged.oeis-a055040. What is new here is only the Lean
formalization: this corrected statement plus its disproof at the coefficient of x^61
(proofs/oeis-a055040-c2.lean), which proves a(61) = 486 via Nat.nth (exactly 60 smaller
terms of the form 3^(2i+1)*(3j+2) lie below 486) and derives the contradiction between the
two sides' x^61 coefficients (−6 on the left, 0 on the right; the repaired g.f. would
predict 492 = a(60)+a(51)−a(50) there).
Prior art for the counterexample: PR #10778 body and the flagged review entry cited above.

Conventions (identical to the parent edition):
* `IsTerm m` means `m = 3^(2i+1) * (3j+2)` for some `i, j ≥ 0`, as in the OEIS name.
* Offset 1: `a n = Nat.nth IsTerm (n - 1)` is the `n`-th term in increasing order, for `n ≥ 1`.
* The g.f. is `A = Sum_{n ≥ 1} a(n) x^n` in `PowerSeries ℤ` (coefficient `0` at `x^0`), and the
  conjecture is stated with the denominator cleared:
  `A * (x^11 - x^10 - x + 1) = 3 * x (x + 2) (x^2 + x + 1) (x^7 + x^3 + 1)`.
  The denominator has constant term `1`, so it is a unit and this is equivalent to the quotient form.
-/

namespace OMA.S_oeis_a055040_c2

/-- `m` is of the form `3^(2i+1) * (3j+2)`. -/
def IsTerm (m : ℕ) : Prop := ∃ i j : ℕ, m = 3 ^ (2 * i + 1) * (3 * j + 2)

/-- The `n`-th term of A055040 (offset 1): the `n`-th number of the form `3^(2i+1)*(3j+2)`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- The ordinary generating function `Sum_{n ≥ 1} a(n) x^n`. -/
noncomputable def A : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℤ)

/-- The repaired (3×) conjectured g.f., denominator cleared:
`A * (x^11 - x^10 - x + 1) = 3 * x(x+2)(x^2+x+1)(x^7+x^3+1)`.
It is false: at the coefficient of `x^61` the left side is
`a 50 - a 51 - a 60 + a 61 = 402 - 411 - 483 + 486 = -6`, while the right side has
coefficient `0` (its degree is 11). -/
theorem main :
    A * ((PowerSeries.X : PowerSeries ℤ) ^ 11 - PowerSeries.X ^ 10 - PowerSeries.X + 1) =
      3 * (PowerSeries.X * (PowerSeries.X + 2) * (PowerSeries.X ^ 2 + PowerSeries.X + 1) *
        (PowerSeries.X ^ 7 + PowerSeries.X ^ 3 + 1)) := by
  sorry

end OMA.S_oeis_a055040_c2
