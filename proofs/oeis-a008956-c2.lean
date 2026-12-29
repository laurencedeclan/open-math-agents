import OMAStatements.S_oeis_a008956_c2

-- Problem oeis-a008956-c2 (second edition of oeis-a008956): the row sums of the
-- triangle `entry` equal |A101927(n+1)|, where A101927(n+1) is the (2n+1)-st e.g.f.
-- coefficient of sin(arcsinh(x)) (Mathar's original conjecture on
-- https://oeis.org/A008956; A101927 is the e.g.f. of sin(arcsinh(x)), odd powers
-- only, offset 1).
-- Upstream: statements/oeis-a008956-c2.lean (declaration OMA.S_oeis_a008956_c2.main)
--
-- Prior art and credit:
-- - `h_rowSum` adapts the proof merged on main for the first edition's product
--   target (PR #25428, credited to @cclyles; shorter replacement PR #85813 by
--   @adamwoodland-personal): summing the entry recurrence over k gives
--   S(n+1) = ((2n+1)^2+1) * S(n).
-- - The ODE (1+x^2)f''+x f'+f = 0 of f = sin(arcsinh(x)) and the coefficient
--   recurrence c_{m+2} = -(m^2+1) c_m follow the prose derivation of issue #184782
--   (author: mariebks). This file formalizes that derivation (chain rule for the
--   ODE, Leibniz rule on the ODE for the recurrence); it is a formalization of
--   prior prose, not a novel proof. The product form
--   (-1)^n c_{2n+1} = Prod_{j<n} ((2j+1)^2+1) is Slattery 2022 (OEIS A101927).

open Finset OMA.S_oeis_a008956_c2

noncomputable section

/-! ## The analytic function and its first two derivatives -/

def f : ℝ → ℝ := fun x => Real.sin (Real.arsinh x)
def s : ℝ → ℝ := fun x => Real.sqrt (1 + x ^ 2)
def f1 : ℝ → ℝ := fun x => Real.cos (Real.arsinh x) * (s x)⁻¹
def f2 : ℝ → ℝ := fun x => -(Real.sin (Real.arsinh x)) * (s x)⁻¹ ^ 2 - x * Real.cos (Real.arsinh x) * (s x)⁻¹ ^ 3
def g1 : ℝ → ℝ := fun x => (1 + x ^ 2) * f2 x
def g2 : ℝ → ℝ := fun x => x * f1 x
def g12 : ℝ → ℝ := g1 + g2
def g123 : ℝ → ℝ := g12 + f

lemma hs_pos (x : ℝ) : 0 < s x := by
  dsimp [s]
  positivity

lemma hs_sq (x : ℝ) : (s x) ^ 2 = 1 + x ^ 2 := by
  dsimp [s]
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]

lemma h_deriv_s (x : ℝ) : HasDerivAt s (x / s x) x := by
  unfold s
  have h_inner : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
    have hfun : ((fun _ : ℝ => (1 : ℝ)) + (fun x => x ^ 2)) = (fun x => 1 + x ^ 2) := by
      ext y; simp
    have hder : (0 : ℝ) + ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by
      norm_num
    rw [hfun, hder] at h
    exact h
  have h := h_inner.sqrt (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  convert h using 1
  field_simp [ne_of_gt (hs_pos x)]

lemma h_deriv_f (x : ℝ) : HasDerivAt f (f1 x) x := by
  dsimp [f, f1, s]
  exact (Real.hasDerivAt_arsinh x).sin

lemma h_deriv_f1 (x : ℝ) : HasDerivAt f1 (f2 x) x := by
  unfold f1
  have h_cos : HasDerivAt (fun x : ℝ => Real.cos (Real.arsinh x)) (-Real.sin (Real.arsinh x) * (s x)⁻¹) x := by
    simpa [s] using (Real.hasDerivAt_arsinh x).cos
  have h_inv : HasDerivAt (fun x : ℝ => (s x)⁻¹) (-(x / s x) / (s x) ^ 2) x :=
    (h_deriv_s x).inv (ne_of_gt (hs_pos x))
  have h_mul := h_cos.mul h_inv
  have hfun : ((fun x : ℝ => Real.cos (Real.arsinh x)) * (fun x => (s x)⁻¹)) = (fun x => Real.cos (Real.arsinh x) * (s x)⁻¹) := by
    ext y; simp
  have hder : -Real.sin (Real.arsinh x) * (s x)⁻¹ * (s x)⁻¹ + Real.cos (Real.arsinh x) * (-(x / s x) / (s x) ^ 2) = f2 x := by
    simp [f2]
    field_simp [ne_of_gt (hs_pos x)] <;> ring
  rw [hfun, hder] at h_mul
  exact h_mul

/-! ## The ODE (1+x^2)f''+x f'+f = 0 -/

lemma h_ode (x : ℝ) : (1 + x ^ 2) * f2 x + x * f1 x + f x = 0 := by
  dsimp [f, f1, f2]
  have hs0 : s x ≠ 0 := ne_of_gt (hs_pos x)
  have hinv2 : (s x)⁻¹ ^ 2 = (1 + x ^ 2)⁻¹ := by
    rw [inv_pow, hs_sq x]
  have hinv3 : (s x)⁻¹ ^ 3 = (s x)⁻¹ * (1 + x ^ 2)⁻¹ := by
    rw [pow_succ, hinv2]
    ring
  rw [hinv2, hinv3]
  field_simp [hs0, show (1 + x ^ 2 : ℝ) ≠ 0 by positivity]
  ring

/-! ## iteratedDeriv machinery -/

lemma h_it1 : iteratedDeriv 1 f = f1 := by
  rw [iteratedDeriv_succ', iteratedDeriv_zero]
  funext x
  exact (h_deriv_f x).deriv

lemma h_it2 : iteratedDeriv 2 f = f2 := by
  rw [show (2 : ℕ) = 1 + 1 by omega, iteratedDeriv_succ, h_it1]
  funext x
  exact (h_deriv_f1 x).deriv

lemma h_it_add (k j : ℕ) (g : ℝ → ℝ) : iteratedDeriv k (iteratedDeriv j g) = iteratedDeriv (k + j) g := by
  induction k generalizing j with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ', ← iteratedDeriv_succ, ih]
    congr 1
    omega

def coef (m : ℕ) : ℝ := iteratedDeriv m f 0

lemma h_c0 : coef 0 = 0 := by
  dsimp [coef]
  rw [iteratedDeriv_zero]
  simp [f, Real.arsinh_zero]

lemma h_c1 : coef 1 = 1 := by
  dsimp [coef]
  rw [h_it1]
  simp [f1, s]

lemma h_B1 (j : ℕ) : iteratedDeriv j f1 0 = coef (j + 1) := by
  rw [← h_it1, h_it_add]
  rfl

lemma h_B2 (j : ℕ) : iteratedDeriv j f2 0 = coef (j + 2) := by
  rw [← h_it2, h_it_add]
  rfl

/-! ## Smoothness of the factors at 0 (for iteratedDeriv_add / iteratedDeriv_mul) -/

lemma h_cd_poly (m : ℕ) : ContDiffAt ℝ m (fun x : ℝ => 1 + x ^ 2) 0 :=
  (contDiff_const.add (contDiff_id.pow 2)).contDiffAt

lemma h_cd_id (m : ℕ) : ContDiffAt ℝ m (fun x : ℝ => x) 0 :=
  contDiff_id.contDiffAt

lemma h_cd_f (m : ℕ) : ContDiffAt ℝ m f 0 := by
  unfold f
  exact (Real.contDiff_arsinh.sin (n := m)).contDiffAt

lemma h_cd_s (m : ℕ) : ContDiffAt ℝ m s 0 := by
  have h_sqrt : ContDiffAt ℝ m Real.sqrt ((fun x : ℝ => 1 + x ^ 2) 0) :=
    Real.contDiffAt_sqrt (by norm_num : (fun x : ℝ => 1 + x ^ 2) 0 ≠ 0)
  exact h_sqrt.comp (0 : ℝ) (h_cd_poly m)

lemma h_cd_sin (m : ℕ) : ContDiffAt ℝ m (fun x : ℝ => Real.sin (Real.arsinh x)) 0 :=
  (Real.contDiff_arsinh.sin (n := m)).contDiffAt

lemma h_cd_cos (m : ℕ) : ContDiffAt ℝ m (fun x : ℝ => Real.cos (Real.arsinh x)) 0 :=
  (Real.contDiff_arsinh.cos (n := m)).contDiffAt

lemma h_cd_f1 (m : ℕ) : ContDiffAt ℝ m f1 0 := by
  unfold f1
  exact (h_cd_cos m).mul ((h_cd_s m).inv (by dsimp [s]; norm_num : s 0 ≠ 0))

lemma h_cd_f2 (m : ℕ) : ContDiffAt ℝ m f2 0 := by
  unfold f2
  have hsinv : ContDiffAt ℝ m (fun x : ℝ => (s x)⁻¹) 0 :=
    (h_cd_s m).inv (by dsimp [s]; norm_num : s 0 ≠ 0)
  have hterm1 : ContDiffAt ℝ m (fun x : ℝ => -(Real.sin (Real.arsinh x)) * (s x)⁻¹ ^ 2) 0 :=
    (h_cd_sin m).neg.mul (hsinv.pow 2)
  have hterm2 : ContDiffAt ℝ m (fun x : ℝ => x * Real.cos (Real.arsinh x) * (s x)⁻¹ ^ 3) 0 :=
    ((h_cd_id m).mul (h_cd_cos m)).mul (hsinv.pow 3)
  exact hterm1.sub hterm2

lemma h_cd_g1 (m : ℕ) : ContDiffAt ℝ m g1 0 :=
  (h_cd_poly m).mul (h_cd_f2 m)

lemma h_cd_g2 (m : ℕ) : ContDiffAt ℝ m g2 0 :=
  (h_cd_id m).mul (h_cd_f1 m)

lemma h_cd_g12 (m : ℕ) : ContDiffAt ℝ m g12 0 :=
  (h_cd_g1 m).add (h_cd_g2 m)

lemma h_cd_g123 (m : ℕ) : ContDiffAt ℝ m g123 0 :=
  (h_cd_g12 m).add (h_cd_f m)

/-! ## The ODE as a function identity, and its m-th derivative at 0 -/

lemma h_it_ode (m : ℕ) : iteratedDeriv m g123 0 = 0 := by
  have hfun : g123 = (fun _ => (0 : ℝ)) := by
    funext x
    exact h_ode x
  rw [hfun]
  simp

lemma h_it_g123 (m : ℕ) : iteratedDeriv m g123 0 = iteratedDeriv m g12 0 + iteratedDeriv m f 0 := by
  rw [show g123 = g12 + f from rfl]
  rw [iteratedDeriv_add (h_cd_g12 m) (h_cd_f m)]

lemma h_it_g12 (m : ℕ) : iteratedDeriv m g12 0 = iteratedDeriv m g1 0 + iteratedDeriv m g2 0 := by
  rw [show g12 = g1 + g2 from rfl]
  rw [iteratedDeriv_add (h_cd_g1 m) (h_cd_g2 m)]

/-! ## Values of iteratedDeriv of the polynomial factors at 0 -/

lemma hd_poly1 : deriv (fun x : ℝ => 1 + x ^ 2) = fun x => 2 * x := by
  funext x
  have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).deriv
  have hfun : ((fun _ : ℝ => (1 : ℝ)) + (fun x => x ^ 2)) = (fun x => 1 + x ^ 2) := by
    ext y; simp
  have hder : (0 : ℝ) + ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by
    norm_num
  rw [hfun, hder] at h
  exact h

lemma hd_poly2 : deriv (fun x : ℝ => 2 * x) = fun _ => (2 : ℝ) := by
  funext x
  simpa using (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id x)).deriv

lemma hp_val (i : ℕ) : iteratedDeriv i (fun x : ℝ => 1 + x ^ 2) 0 = if i = 0 then (1 : ℝ) else if i = 2 then 2 else 0 := by
  rcases i with _ | _ | _ | i
  · simp [iteratedDeriv_zero]
  · rw [iteratedDeriv_succ', iteratedDeriv_zero, hd_poly1]
    simp
  · rw [show (2 : ℕ) = 1 + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero, hd_poly1, hd_poly2]
    simp
  · rw [← h_it_add i 3 (fun x : ℝ => 1 + x ^ 2)]
    have h2 : iteratedDeriv 2 (fun x : ℝ => 1 + x ^ 2) = fun _ => (2 : ℝ) := by
      rw [show (2 : ℕ) = 1 + 1 by omega, iteratedDeriv_succ, iteratedDeriv_succ', iteratedDeriv_zero, hd_poly1, hd_poly2]
    have h3 : iteratedDeriv 3 (fun x : ℝ => 1 + x ^ 2) = fun _ => (0 : ℝ) := by
      rw [show (3 : ℕ) = 2 + 1 by omega, iteratedDeriv_succ, h2]
      funext x
      simp
    rw [h3]
    simp

/-! ## Collapsing the Leibniz sums -/

lemma h_collapse_poly (m : ℕ) (B : ℕ → ℝ) :
    (∑ i ∈ range (m + 1), (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ => 1 + x ^ 2) 0 * B (m - i)) =
    B m + (if 2 ≤ m then (m.choose 2 : ℝ) * 2 * B (m - 2) else 0) := by
  classical
  simp_rw [hp_val]
  by_cases h2 : 2 ≤ m
  · have hsub : ({0, 2} : Finset ℕ) ⊆ range (m + 1) := by
      intro i hi
      simp [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with (rfl | rfl)
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub (by
      intro i hi hnot
      have hi0 : i ≠ 0 := by
        intro h; apply hnot; simp [h]
      have hi2 : i ≠ 2 := by
        intro h; apply hnot; simp [h]
      simp [hi0, hi2])]
    simp [Finset.sum_insert, Finset.sum_singleton, h2]
  · have hm : m < 2 := by omega
    have hsub : ({0} : Finset ℕ) ⊆ range (m + 1) := by
      intro i hi
      simp at hi
      subst i
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub (by
      intro i hi hnot
      have hi0 : i ≠ 0 := by
        intro h; apply hnot; simp [h]
      have hi1 : i = 1 := by
        have : i < m + 1 := Finset.mem_range.mp hi
        omega
      simp [hi0, hi1])]
    simp [h2]

lemma h_collapse_id (m : ℕ) (B : ℕ → ℝ) :
    (∑ i ∈ range (m + 1), (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ => x) 0 * B (m - i)) =
    (if 1 ≤ m then (m.choose 1 : ℝ) * B (m - 1) else 0) := by
  classical
  simp_rw [iteratedDeriv_fun_id_zero]
  by_cases h1 : 1 ≤ m
  · have hsub : ({1} : Finset ℕ) ⊆ range (m + 1) := by
      intro i hi
      simp at hi
      subst i
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub (by
      intro i hi hnot
      have hi1 : i ≠ 1 := by
        intro h; apply hnot; simp [h]
      simp [hi1])]
    simp [h1]
  · have hm : m = 0 := by omega
    subst m
    simp

/-! ## Leibniz expansions of g1 and g2 -/

lemma h_it_g1 (m : ℕ) : iteratedDeriv m g1 0 =
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ => 1 + x ^ 2) 0 * iteratedDeriv (m - i) f2 0 := by
  rw [show g1 = (fun x : ℝ => 1 + x ^ 2) * f2 from rfl]
  rw [iteratedDeriv_mul (h_cd_poly m) (h_cd_f2 m)]

lemma h_it_g2 (m : ℕ) : iteratedDeriv m g2 0 =
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ => x) 0 * iteratedDeriv (m - i) f1 0 := by
  rw [show g2 = (fun x : ℝ => x) * f1 from rfl]
  rw [iteratedDeriv_mul (h_cd_id m) (h_cd_f1 m)]

/-! ## The coefficient recurrence from the ODE -/

lemma h_expand (m : ℕ) : coef (m + 2) + (if 2 ≤ m then (m.choose 2 : ℝ) * 2 * coef (m - 2 + 2) else 0) + (if 1 ≤ m then (m.choose 1 : ℝ) * coef (m - 1 + 1) else 0) + coef m = 0 := by
  have h := h_it_ode m
  rw [h_it_g123 m, h_it_g12 m, h_it_g1 m, h_it_g2 m] at h
  rw [h_collapse_poly m (fun j => iteratedDeriv j f2 0), h_collapse_id m (fun j => iteratedDeriv j f1 0)] at h
  simp_rw [h_B2, h_B1] at h
  exact h

lemma h_choose2 (m : ℕ) : (m.choose 2 : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [add_mul, ih]
    ring

lemma h_c_rec (m : ℕ) : coef (m + 2) = -((m : ℝ) ^ 2 + 1) * coef m := by
  have h := h_expand m
  by_cases h2 : 2 ≤ m
  · have h1 : 1 ≤ m := by omega
    simp [h2, h1, Nat.choose_one_right] at h
    have hsol : coef (m + 2) = -(((m.choose 2 : ℝ) * 2 * coef m) + ((m : ℝ) * coef m) + coef m) := by
      linarith
    rw [hsol, h_choose2 m]
    ring
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with (rfl | rfl)
    · simp [h_c0] at h ⊢
      linarith
    · simp [h_c1] at h ⊢
      linarith

/-! ## The recurrence form (Slattery's product) and the bridge -/

def egfCoeff : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m+2 => -((m : ℤ)^2 + 1) * egfCoeff m

def absOddCoefficient (n : ℕ) : ℕ := ∏ j ∈ range n, ((2*j+1)^2+1)

lemma h_bridge (m : ℕ) : coef m = (egfCoeff m : ℝ) := by
  have h : ∀ k : ℕ, coef k = (egfCoeff k : ℝ) ∧ coef (k + 1) = (egfCoeff (k + 1) : ℝ) := by
    intro k
    induction' k with k ih
    · constructor
      · simp [egfCoeff, h_c0]
      · simp [egfCoeff, h_c1]
    · rcases ih with ⟨ih0, ih1⟩
      constructor
      · exact ih1
      · rw [h_c_rec k, ih0]
        simp [egfCoeff]
  exact (h m).1

lemma h_absOdd_succ (n : ℕ) : absOddCoefficient (n+1) = absOddCoefficient n * ((2*n+1)^2+1) := by
  simp [absOddCoefficient, prod_range_succ]

lemma h_egf_odd (n : ℕ) : egfCoeff (2*n+1) = (-1 : ℤ)^n * (absOddCoefficient n : ℤ) := by
  induction' n with n ih
  · simp [egfCoeff, absOddCoefficient]
  · have hstep : egfCoeff (2*(n+1)+1) = -(((2*n+1 : ℕ) : ℤ)^2 + 1) * egfCoeff (2*n+1) := by
      rw [show 2*(n+1)+1 = (2*n+1)+2 by omega]
      simp [egfCoeff]
    rw [hstep, ih, h_absOdd_succ n]
    push_cast
    rw [pow_succ]
    ring

lemma h_abs_real (n : ℕ) : |(egfCoeff (2*n+1) : ℝ)| = (absOddCoefficient n : ℝ) := by
  rw [h_egf_odd n]
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (by exact_mod_cast Nat.zero_le (absOddCoefficient n) : (0 : ℝ) ≤ absOddCoefficient n)]

/-! ## Row sums equal the product (adapted from the merged first-edition proof) -/

lemma h_rowSum (n : ℕ) : ∑ k ∈ range (n+1), entry n k = ∏ j ∈ range n, ((2*j+1)^2+1) := by
  suffices h : ∀ m ≥ n, ∑ k ∈ range (m+1), entry n k = ∏ j ∈ range n, ((2*j+1)^2+1) from h n le_rfl
  induction' n with n ih
  · simp [sum_range_succ', entry]
  rintro (_|m) hm
  · lia
  have h2 := ih (m+1) (by lia)
  rw [sum_range_succ'] at h2 ⊢
  simp [prod_range_succ, entry, sum_add_distrib, ← mul_sum, ih m (by lia)]
  cases n <;> grind [entry]

/-! ## Assembly -/

theorem OMA.solution : type_of% @OMA.S_oeis_a008956_c2.main := by
  intro n
  have hsum : (∑ k ∈ range (n+1), (entry n k : ℝ)) = (absOddCoefficient n : ℝ) := by
    exact_mod_cast h_rowSum n
  have hbridge : (egfCoeff (2*n+1) : ℝ) = sinArsinhCoeff (2*n+1) :=
    (h_bridge (2*n+1)).symm
  calc
    (∑ k ∈ range (n+1), (entry n k : ℝ)) = (absOddCoefficient n : ℝ) := hsum
    _ = |(egfCoeff (2*n+1) : ℝ)| := (h_abs_real n).symm
    _ = |sinArsinhCoeff (2*n+1)| := by rw [hbridge]
