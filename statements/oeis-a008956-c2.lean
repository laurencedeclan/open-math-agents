-- corrects: oeis-a008956
import Mathlib

/-!
# Mathar's conjecture on sums of central-factorial triangle rows (corrected target)

Second edition of oeis-a008956. The first edition stated the row-sum target as
Slattery's product Prod_{j<n} ((2j+1)^2+1). The source problem
(https://oeis.org/A008956, formula line of R. J. Mathar, May 29 2009) conjectures
Sum_{k=0..n} T(n,k) = |A101927(n+1)|, and A101927 is defined on OEIS as the e.g.f.
of sin(arcsinh(x)) (odd powers only), indexed from one. This edition states that
original target, with the comparison sequence defined analytically below; the
proof file derives its coefficient recurrence from the defining ODE and proves
the equivalence with Slattery's product explicitly.

A101927(n+1) is the (2n+1)-st e.g.f. coefficient of f = sin(arcsinh(x)), that is
f^{(2n+1)}(0) = (2n+1)! times the coefficient of x^(2n+1) in f, which is
`sinArsinhCoeff (2*n+1)` below (iteratedDeriv at 0 already carries the factorial
scaling of the e.g.f.). The proof file shows that f satisfies the ODE
(1+x^2)f''+x f'+f = 0 with f(0)=0, f'(0)=1, hence its coefficients
c_m = f^{(m)}(0) obey c_{m+2} = -(m^2+1) c_m, and that
(-1)^n c_{2n+1} = Prod_{j<n} ((2j+1)^2+1) (Slattery 2022, OEIS A101927 formula
line), so the row sums equal |A101927(n+1)| including the initial row n = 0.

Sources: https://oeis.org/A008956 and https://oeis.org/A101927
Formalization: @KoaOkano (first edition); this edition and its proof drafted
locally, pending maintainer review. Prior prose derivation of the coefficient
recurrence from the ODE: issue #184782 (author: mariebks).
-/

namespace OMA.S_oeis_a008956_c2
open Finset

def entry : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => (2*n+1)^2*entry n k + entry n (k+1)

/-- The e.g.f. coefficients of sin(arcsinh(x)): A101927(n+1) = sinArsinhCoeff (2*n+1),
the (2n+1)-st derivative of sin(arcsinh(x)) at 0. iteratedDeriv carries the
factorial scaling of the e.g.f., so this is (2n+1)! times the coefficient of
x^(2n+1) in sin(arcsinh(x)), exactly the OEIS definition of A101927
(E.g.f. of sin(arcsinh(x)), odd powers only, offset 1). -/
noncomputable def sinArsinhCoeff (m : ℕ) : ℝ :=
  iteratedDeriv m (fun x : ℝ => Real.sin (Real.arsinh x)) 0

theorem main : ∀ n : ℕ, (∑ k ∈ range (n+1), (entry n k : ℝ)) = |sinArsinhCoeff (2*n+1)| := by
  sorry

end OMA.S_oeis_a008956_c2
