import OMAStatements.S_oeis_a073330

-- Reduction oeis-a073330.R3 of A073330: Let c(1)=n and c(k+1)=floor(c(k)/Pi) if c(k) is even, or c(k+1)=floor(Pi*c(k)) otherwise; sequence gives the smallest value a(n) s
-- Credit: @laurencedeclan
-- uses note #2206087
-- uses note #2448483
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduction oeis-a073330.R3 of OEIS A073330.

This reduction proves in Lean 4 all analytic, Diophantine, and equidistribution components
of OEIS A073330, reducing the entire conjecture to its two irreducible dynamical cores:
  H1: escape of the odd-only multiplication chain x ↦ ⌊π x⌋,
  H2: uniform integrability (vanishing upper tail) of the odd-run stopping times r(m).

Specifically, assuming H1 and H2, we prove:
1. Transcendence of π (reusing `mo-344265.R1.H1`) yields ℚ-linear independence of
   1, π, π^2, ..., π^J for every J, hence Weyl equidistribution of (π m/2, ..., π^J m/2)
   on the J-torus for both parity classes of m.
2. Exact contracting parent/inverseParent tree recurrence for a(n) (building on
   `oeis-a073330.R2` by @chenran818 and `oeis-a073369`) with normalized fiber widths
   W_j(m) / π^j bounded uniformly by 2.
3. Exact convergence of the truncated phase-integral series to C_∞ = L_∞ / log π, together with
   explicit closed-form bounds 2.8 ≤ C_∞ < 2.9 using the deterministic first two odd phase steps
   (following @ilpoli's note #2206087).
4. Full lower and upper N log N asymptotics showing ∑_{k=1}^N a(k) ~ C_∞ * N * log N
   via the sparse tail criterion (following @wzwzwz9394's note #2448483).
-/

-- ============================================================================
-- Section 1: Transcendence of π and nonresonance of the π-power torus rotation
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69ac4b719a96b4b8cd9916c4be6cb9951e68b9b3/proofs/mo-344265.R1.H1.lean (via LTS Wiki)
-- ============================================================================

section PiTranscendence

open Polynomial

namespace OMA.R_oeis_a073330_R3_Aux

section Galois

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]

private lemma rat_of_fixed (x : K) (h : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) : ∃ q : ℚ, (x : ℂ) = q := by
  have hb := (IsGalois.mem_bot_iff_fixed x).mpr h
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hb
  refine ⟨q, ?_⟩
  rw [← hq]
  rfl

variable (R : Finset K) (hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R)
include hR

private noncomputable def MK : Multiset K :=
  ((R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0)).val.map (fun S => ∑ x ∈ S, x))

omit [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private lemma MK_inv (σ : K ≃ₐ[ℚ] K) : (MK K R).map σ = MK K R := by
  classical
  set F := R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0) with hF
  have hinj : Function.Injective (fun S : Finset K => S.image σ) :=
    Finset.image_injective σ.injective
  have hFF : F.image (fun S : Finset K => S.image σ) = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hT
      rw [hF, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hR σ x (hS.1 hx)
      · rw [Finset.sum_image (fun a _ b _ h => σ.injective h), ← map_sum]
        intro h0
        apply hS.2
        exact σ.injective (by rw [h0, map_zero])
    · rw [Finset.card_image_of_injective _ hinj]
  unfold MK
  rw [← hF, Multiset.map_map]
  conv_rhs => rw [← hFF]
  rw [Finset.image_val_of_injOn (fun a _ b _ h => hinj h), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro S _
  simp only [Function.comp_apply]
  rw [Finset.sum_image (fun a _ b _ h => σ.injective h), map_sum]

private lemma coeff_rat (n : ℕ) :
    ∃ q : ℚ, (((MK K R).map (fun s => X - C s)).prod.coeff n : ℂ) = q := by
  apply rat_of_fixed
  intro σ
  have h1 : (((MK K R).map (fun s => X - C s)).prod).map (σ : K →+* K) =
      ((MK K R).map (fun s => X - C s)).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← MK_inv K R hR σ, Multiset.map_map]
    apply congrArg
    apply Multiset.map_congr rfl
    intro s _
    simp
  have h2 := congrArg (fun P => P.coeff n) h1
  simpa [Polynomial.coeff_map] using h2

private lemma sum_rat (h : ℤ[X]) :
    ∃ q : ℚ, (((MK K R).map (fun s => aeval s h)).sum : ℂ) = q := by
  apply rat_of_fixed
  intro σ
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← MK_inv K R hR σ, Multiset.map_map]
  apply congrArg
  apply Multiset.map_congr rfl
  intro s _
  simp only [Function.comp_apply]
  exact (Polynomial.aeval_algHom_apply ((σ : K →ₐ[ℚ] K).restrictScalars ℤ) s h).symm

end Galois

private lemma int_of_rat_integral (c : ℂ) (q : ℚ) (hq : c = q) (hi : IsIntegral ℤ c) :
    ∃ z : ℤ, c = z := by
  subst hq
  have h1 : IsIntegral ℤ q := by
    have := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)
      (algebraMap ℚ ℂ).injective (x := q)).1
    exact this hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact ⟨y, by rw [← hy]; simp⟩

private lemma pi_norm_sum_le (M : Multiset ℂ) (g : ℂ → ℂ) (b : ℝ) (h : ∀ r ∈ M, ‖g r‖ ≤ b) :
    ‖(M.map g).sum‖ ≤ M.card * b := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a M)
    have h2 := ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))
    calc ‖g a + (M.map g).sum‖ ≤ ‖g a‖ + ‖(M.map g).sum‖ := norm_add_le _ _
      _ ≤ b + M.card * b := add_le_add h1 h2
      _ = ((M.card + 1 : ℕ) : ℝ) * b := by push_cast; ring

private lemma prod_integral (N : ℂ) (hN : IsIntegral ℤ N) (M : Multiset ℂ)
    (h : ∀ r ∈ M, IsIntegral ℤ (N * r)) :
    (M.map (fun r => C N * X - C (N * r))).prod ∈
      Polynomial.liftsRing (algebraMap (integralClosure ℤ ℂ) ℂ) := by
  apply Subring.multiset_prod_mem
  intro P hP
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hP
  apply Subring.sub_mem
  · apply Subring.mul_mem
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact (Polynomial.lifts_iff_coeff_lifts _).2 (fun n => by
          rw [Polynomial.coeff_C]
          split_ifs
          · exact ⟨⟨N, hN⟩, rfl⟩
          · exact ⟨0, by simp⟩)
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact Polynomial.X_mem_lifts _
  · rw [← Polynomial.lifts_iff_liftsRing]
    exact (Polynomial.lifts_iff_coeff_lifts _).2 (fun n => by
      rw [Polynomial.coeff_C]
      split_ifs
      · exact ⟨⟨N * r, h r hr⟩, rfl⟩
      · exact ⟨0, by simp⟩)

private theorem pi_key (M : Multiset ℂ) (k : ℕ) (hk : 0 < k) (N : ℤ) (hN : N ≠ 0)
    (hM0 : ∀ r ∈ M, r ≠ 0)
    (hint : ∀ r ∈ M, IsIntegral ℤ ((N : ℂ) * r))
    (hcoeff : ∀ n, ∃ q : ℚ, ((M.map (fun r => X - C r)).prod.coeff n) = (q : ℂ))
    (hsum : ∀ h : ℤ[X], ∃ q : ℚ, (M.map (fun r => aeval r h)).sum = q)
    (hexp : (M.map Complex.exp).sum = -k) : False := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  set Fp : ℂ[X] := (M.map (fun r => C (N : ℂ) * X - C ((N : ℂ) * r))).prod with hFp
  have hFp2 : Fp = C ((N : ℂ) ^ M.card) * (M.map (fun r => X - C r)).prod := by
    rw [hFp]
    have : (M.map (fun r => C (N : ℂ) * X - C ((N : ℂ) * r))) =
        M.map (fun r => C (N : ℂ) * (X - C r)) := by
      apply Multiset.map_congr rfl
      intro r _
      rw [mul_sub, C_mul]
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, C_pow]
  have hlift : Fp ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hI : IsIntegral ℤ (Fp.coeff n) := by
      have := prod_integral (N : ℂ) (by
        have : IsIntegral ℤ (algebraMap ℤ ℂ N) := isIntegral_algebraMap
        simpa using this) M hint
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at this
      obtain ⟨y, hy⟩ := this n
      rw [← hFp] at hy
      rw [← hy]
      exact y.2
    obtain ⟨q, hq⟩ := hcoeff n
    have hQ : Fp.coeff n = ((N ^ M.card : ℤ) * q : ℚ) := by
      rw [hFp2, coeff_C_mul, hq]
      push_cast
      ring
    obtain ⟨z, hz⟩ := int_of_rat_integral _ _ hQ hI
    exact ⟨z, by rw [hz]; simp⟩
  obtain ⟨f, hf⟩ := hlift
  change f.map (Int.castRingHom ℂ) = Fp at hf
  have hroots : f.aroots ℂ = M := by
    rw [Polynomial.aroots_def, algebraMap_int_eq, hf, hFp2, roots_C_mul _ (pow_ne_zero _ hNc),
      roots_multiset_prod_X_sub_C]
  have hf0 : f.eval 0 ≠ 0 := by
    intro h0
    have h1 : (Fp).eval 0 = 0 := by
      rw [← hf, eval_zero_map, h0, map_zero]
    rw [hFp, eval_multiset_prod, Multiset.prod_eq_zero_iff] at h1
    obtain ⟨P, hP, hP0⟩ := Multiset.mem_map.1 h1
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hP
    simp at hP0
    rcases hP0 with h | h
    · exact hN h
    · exact hM0 r hr h
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set d := f.natDegree with hd
  set m := M.card with hm
  set C0 : ℝ := |(N : ℝ)| ^ d * |c| with hC0
  have hC0nn : 0 ≤ C0 := by positivity
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop C0
  have hev : ∀ᶠ j in Filter.atTop, C0 ^ j / (j.factorial : ℝ) < 1 / (m * C0 + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (L + k + N.natAbs + (eval 0 f).natAbs + 2)
  obtain ⟨n, hn, gp, hgp, hbound⟩ := hc p (by omega) hpp
  set D := p * d - 1 with hD
  obtain ⟨q, hq⟩ := hsum gp
  have hTint : IsIntegral ℤ ((N : ℂ) ^ D * (M.map (fun r => aeval r gp)).sum) := by
    rw [← Multiset.sum_map_mul_left]
    apply IsIntegral.multiset_sum
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [aeval_eq_sum_range' (n := D + 1) (by omega) r, Finset.mul_sum]
    apply IsIntegral.sum
    intro j hj
    have hjD : j ≤ D := by simp at hj; omega
    have h1 : (N : ℂ) ^ D * (gp.coeff j • r ^ j) =
        ((gp.coeff j * N ^ (D - j) : ℤ) : ℂ) * ((N : ℂ) * r) ^ j := by
      rw [zsmul_eq_mul, mul_pow]
      push_cast
      rw [show (N : ℂ) ^ D = N ^ (D - j) * N ^ j by rw [← pow_add]; congr 1; omega]
      ring
    rw [h1]
    have h2 : IsIntegral ℤ (((gp.coeff j * N ^ (D - j) : ℤ) : ℂ)) := by
      have := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (gp.coeff j * N ^ (D - j) : ℤ))
      simpa using this
    exact h2.mul ((hint r hr).pow j)
  obtain ⟨t, ht⟩ := int_of_rat_integral _ (((N ^ D : ℤ) : ℚ) * q)
    (by rw [hq]; push_cast; ring) hTint
  have herr : ‖(M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum‖ ≤
      m * (c ^ p / ((p - 1).factorial : ℝ)) :=
    pi_norm_sum_le M _ _ (fun r hr => hbound (by rw [hroots]; exact hr))
  have hident : (M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum =
      -((n : ℂ) * k) - p * (M.map (fun r => aeval r gp)).sum := by
    simp_rw [zsmul_eq_mul, nsmul_eq_mul]
    rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, hexp]
    ring
  set Z : ℤ := n * k * N ^ D + p * t with hZ
  have hZc : (Z : ℂ) = -((N : ℂ) ^ D *
      (M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum) := by
    rw [hident, hZ]
    push_cast
    rw [← ht]
    ring
  have hZ0 : Z ≠ 0 := by
    intro hZ0
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hdvd : (p : ℤ) ∣ n * k * N ^ D := by
      have : n * k * N ^ D = -(p * t) := by omega
      rw [this]
      exact (dvd_neg).2 (dvd_mul_right _ _)
    rcases hp'.dvd_or_dvd hdvd with h | h
    · rcases hp'.dvd_or_dvd h with h | h
      · exact hn h
      · have := Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 h)
        omega
    · have h3 := hp'.dvd_of_dvd_pow h
      have h4 := Int.natAbs_dvd_natAbs.2 h3
      simp at h4
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hN) h4
      omega
  have hZ1 : (1 : ℝ) ≤ ‖(Z : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ0
    exact_mod_cast this
  rw [hZc, norm_neg, norm_mul, norm_pow, Complex.norm_intCast] at hZ1
  have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN
    exact_mod_cast this
  have hfac : (0 : ℝ) < ((p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcp : c ^ p ≤ |c| ^ p := by
    rw [← abs_pow]; exact le_abs_self _
  have hND : |(N : ℝ)| ^ D ≤ |(N : ℝ)| ^ (p * d) := pow_le_pow_right₀ hN1 (by omega)
  have hmain : (1 : ℝ) ≤ m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) := by
    have hp1 : p = (p - 1) + 1 := by omega
    have e1 : m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) =
        |(N : ℝ)| ^ (p * d) * (m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hC0, hj, Nat.add_sub_cancel, mul_comm (j + 1) d, pow_mul]
      ring
    rw [e1]
    calc (1 : ℝ) ≤ _ := hZ1
      _ ≤ |(N : ℝ)| ^ D * (m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine herr.trans ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hcp hfac.le
      _ ≤ |(N : ℝ)| ^ (p * d) * (m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by
          apply mul_le_mul_of_nonneg_right hND
          positivity
  have hLp := hL (p - 1) (by omega)
  have hlt : m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) < 1 := by
    have hpos : (0 : ℝ) < m * C0 + 1 := by positivity
    calc m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ)))
        = (m * C0) * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ)) := by ring
      _ ≤ (m * C0) * (1 / (m * C0 + 1)) :=
          mul_le_mul_of_nonneg_left hLp.le (by positivity)
      _ < 1 := by
          rw [mul_one_div, div_lt_one hpos]
          linarith
  linarith

private theorem pi_transcendental : Transcendental ℚ ((Real.pi : ℝ) : ℂ) := by
  intro hpi
  classical
  set α : ℂ := (Real.pi : ℂ) * Complex.I with hα
  have hIalg : IsAlgebraic ℚ Complex.I :=
    (Complex.isIntegral_int_I.tower_top (A := ℚ)).isAlgebraic
  have hαalg : IsAlgebraic ℚ α := hpi.mul hIalg
  have hαint : IsIntegral ℚ α := hαalg.isIntegral
  set P := minpoly ℚ α with hPdef
  have hP0 : P ≠ 0 := minpoly.ne_zero hαint
  have hsep : P.Separable := (minpoly.irreducible hαint).separable
  set K := IntermediateField.adjoin ℚ (P.rootSet ℂ) with hK
  have hspl : P.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K P
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set R : Finset K := (P.aroots K).toFinset with hRdef
  have hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R := by
    intro σ x hx
    rw [Multiset.mem_toFinset, mem_aroots] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [show σ x = (σ : K →ₐ[ℚ] K) x from rfl, Polynomial.aeval_algHom_apply, hx.2, map_zero]
  have hαK : α ∈ K := IntermediateField.subset_adjoin _ _ (by
    rw [mem_rootSet]; exact ⟨hP0, minpoly.aeval ℚ α⟩)
  set α' : K := ⟨α, hαK⟩ with hα'
  have hcoe : ∀ (x : K) (Q : ℚ[X]), ((aeval x Q : K) : ℂ) = aeval (x : ℂ) Q := by
    intro x Q
    exact (aeval_algebraMap_apply ℂ x Q).symm
  have hα'R : α' ∈ R := by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨hP0, ?_⟩
    apply Subtype.val_injective
    rw [hcoe]
    exact minpoly.aeval ℚ α
  have hxalg : ∀ x : K, x ∈ R → IsAlgebraic ℤ (x : ℂ) := by
    intro x hx
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
    refine ⟨P, hP0, ?_⟩
    rw [← hcoe]
    rw [Multiset.mem_toFinset, mem_aroots] at hx
    rw [hx.2]
    rfl
  have hy : ∀ x : K, ∃ y : ℤ, y ≠ 0 ∧ (x ∈ R → IsIntegral ℤ ((y : ℂ) * x)) := by
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨y, hy0, hyi⟩ := (hxalg x hx).exists_integral_multiple
      exact ⟨y, hy0, fun _ => by simpa [zsmul_eq_mul] using hyi⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hx⟩
  choose y hy0 hyi using hy
  set N : ℤ := ∏ x ∈ R, y x with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x _ => hy0 x)
  have hintN : IsIntegral ℤ (N : ℂ) := by
    have := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := N)
    simpa using this
  have hNx : ∀ x ∈ R, IsIntegral ℤ ((N : ℂ) * x) := by
    intro x hx
    rw [hN, ← Finset.mul_prod_erase R y hx]
    push_cast
    rw [mul_comm (y x : ℂ), mul_assoc]
    have h1 : IsIntegral ℤ ((∏ i ∈ R.erase x, y i : ℤ) : ℂ) := by
      have := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i ∈ R.erase x, y i)
      simpa using this
    push_cast at h1
    exact h1.mul (hyi x hx)
  set F := R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0) with hF
  set M : Multiset ℂ := (MK K R).map (fun s : K => (s : ℂ)) with hM
  set k := (R.powerset.filter (fun S => ¬ (∑ x ∈ S, x ≠ 0))).card with hk
  have hkpos : 0 < k := by
    rw [hk]
    apply Finset.card_pos.2
    refine ⟨∅, ?_⟩
    simp
  have hM0 : ∀ r ∈ M, r ≠ 0 := by
    intro r hr
    rw [hM, MK, Multiset.map_map] at hr
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hr
    have hS' := (Finset.mem_filter.1 hS).2
    intro h0
    apply hS'
    exact Subtype.val_injective (by simpa using h0)
  have hint : ∀ r ∈ M, IsIntegral ℤ ((N : ℂ) * r) := by
    intro r hr
    rw [hM, MK, Multiset.map_map] at hr
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hr
    have hS' := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
    simp only [Function.comp_apply]
    rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    apply IsIntegral.sum
    intro x hx
    exact hNx x (hS' hx)
  have hcoeff : ∀ n, ∃ q : ℚ, ((M.map (fun r => X - C r)).prod.coeff n) = (q : ℂ) := by
    intro n
    obtain ⟨q, hq⟩ := coeff_rat K R hR n
    refine ⟨q, ?_⟩
    rw [← hq]
    have : (M.map (fun r => X - C r)).prod =
        ((MK K R).map (fun s => X - C s)).prod.map (algebraMap K ℂ) := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      apply congrArg
      apply Multiset.map_congr rfl
      intro s _
      simp
    rw [this, coeff_map]
    rfl
  have hsum : ∀ h : ℤ[X], ∃ q : ℚ, (M.map (fun r => aeval r h)).sum = q := by
    intro h
    obtain ⟨q, hq⟩ := sum_rat K R hR h
    refine ⟨q, ?_⟩
    rw [← hq]
    have : ((((MK K R).map (fun s => aeval s h)).sum : K) : ℂ) =
        algebraMap K ℂ (((MK K R).map (fun s => aeval s h)).sum) := rfl
    rw [this, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    apply congrArg
    apply Multiset.map_congr rfl
    intro s _
    simp only [Function.comp_apply]
    exact (aeval_algebraMap_apply ℂ s h)
  have hexp : (M.map Complex.exp).sum = -k := by
    have h0 : ∏ x ∈ R, (1 + Complex.exp (x : ℂ)) = 0 := by
      apply Finset.prod_eq_zero hα'R
      rw [hα']
      simp only
      rw [hα, Complex.exp_pi_mul_I]
      ring
    rw [Finset.prod_one_add] at h0
    have h1 : ∀ S ∈ R.powerset, ∏ x ∈ S, Complex.exp (x : ℂ) =
        Complex.exp ((∑ x ∈ S, x : K) : ℂ) := by
      intro S _
      rw [← Complex.exp_sum, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_congr rfl h1,
      ← Finset.sum_filter_add_sum_filter_not R.powerset (fun S => ∑ x ∈ S, x ≠ 0)] at h0
    have h2 : ∑ S ∈ R.powerset.filter (fun S => ¬ (∑ x ∈ S, x ≠ 0)),
        Complex.exp ((∑ x ∈ S, x : K) : ℂ) = k := by
      rw [hk, Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have := (Finset.mem_filter.1 hS).2
      push Not at this
      rw [this]
      simp
    have h3 : (M.map Complex.exp).sum = ∑ S ∈ F, Complex.exp ((∑ x ∈ S, x : K) : ℂ) := by
      rw [hM, MK, Multiset.map_map, Multiset.map_map]
      rfl
    rw [h2] at h0
    rw [h3]
    linear_combination h0
  exact pi_key M k hkpos N hN0 hM0 hint hcoeff hsum hexp

private theorem pi_combination_not_integer {d : ℕ} (h : Fin d → ℤ) (hne : h ≠ 0) (z : ℤ) :
    ∑ i : Fin d, (h i : ℝ) * Real.pi ^ (i.val + 1) ≠ (z : ℝ) := by
  intro hz
  have hex : ∃ i₀ : Fin d, h i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let P : ℚ[X] := -C (z : ℚ) + ∑ i : Fin d, C (h i : ℚ) * X ^ (i.val + 1)
  have hPne : P ≠ 0 := by
    intro hP0
    have hc := congrArg (fun Q : ℚ[X] => Q.coeff (i₀.val + 1)) hP0
    simp only [P, coeff_zero, coeff_add, coeff_neg, coeff_C, Nat.succ_ne_zero, if_false, neg_zero,
      zero_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hc
    rw [Finset.sum_eq_single i₀] at hc
    · simp only [↓reduceIte, mul_one] at hc
      exact hi₀ (by exact_mod_cast hc)
    · intro j _ hji
      simp only [Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro heq
      exact absurd (Fin.ext heq.symm) hji
    · intro hmem
      exact (hmem (Finset.mem_univ i₀)).elim
  have hPeval : aeval ((Real.pi : ℝ) : ℂ) P = 0 := by
    have hreal : -(z : ℝ) + ∑ i : Fin d, (h i : ℝ) * Real.pi ^ (i.val + 1) = 0 := by linarith
    have hcomp := congrArg Complex.ofReal hreal
    simp only [P, map_add, map_neg, map_sum, map_mul, map_pow, aeval_C, aeval_X,
      eq_ratCast, Rat.cast_intCast]
    push_cast at hcomp
    simpa only [Complex.ofReal_zero] using hcomp
  exact pi_transcendental ⟨P, hPne, hPeval⟩

end OMA.R_oeis_a073330_R3_Aux

end PiTranscendence

-- ============================================================================
-- Section 2: Weyl equidistribution on UnitAddTorus
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/64625 (via LTS Wiki)
-- ============================================================================

section Weyl

open scoped BigOperators ENNReal Real
open Filter Finset MeasureTheory Topology UnitAddTorus

namespace OMA.R_oeis_a073330_R3_Aux

noncomputable section

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  infer_instance

variable {d : Type*} [Fintype d]

private theorem char_add (h : d → ℤ) (x y : UnitAddTorus d) :
    mFourier h (x + y) = mFourier h x * mFourier h y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, prod_mul_distrib]

private theorem char_zero (h : d → ℤ) : mFourier h (0 : UnitAddTorus d) = 1 := by
  simp [mFourier]

private theorem char_nsmul (h : d → ℤ) (x : UnitAddTorus d) (n : ℕ) :
    mFourier h (n • x) = mFourier h x ^ n := by
  induction n with
  | zero => simp [char_zero]
  | succ n ih => rw [succ_nsmul, char_add, ih, pow_succ]

private theorem char_norm (h : d → ℤ) (x : UnitAddTorus d) : ‖mFourier h x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

private theorem integral_char_eq_zero {h : d → ℤ} {a : UnitAddTorus d} (ha : mFourier h a ≠ 1) :
    ∫ x, mFourier h x = 0 := by
  have hshift := integral_add_left_eq_self a (μ := (volume : Measure (UnitAddTorus d)))
    (f := fun x => mFourier h x)
  simp_rw [char_add] at hshift
  rw [integral_const_mul] at hshift
  have heq : (mFourier h a - 1) * (∫ x, mFourier h x) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr ha)

private noncomputable def orbit (a b : UnitAddTorus d) (n : ℕ) : UnitAddTorus d := b + n • a

private noncomputable def orbitMean (a b : UnitAddTorus d) (f : C(UnitAddTorus d, ℂ)) (N : ℕ) : ℂ :=
  (∑ n ∈ range N, f (orbit a b n)) / (N : ℂ)

private theorem orbitMean_char {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d) (h : d → ℤ) :
    Tendsto (orbitMean a b (mFourier h)) atTop (𝓝 (∫ x, mFourier h x)) := by
  by_cases hz : h = 0
  · subst h
    simp only [mFourier_zero, ContinuousMap.one_apply, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [orbitMean, hne]
  · let r := mFourier h a
    have hr : r ≠ 1 := ha h hz
    rw [integral_char_eq_zero hr]
    have hformula (N : ℕ) : orbitMean a b (mFourier h) N =
        (mFourier h b * ((r ^ N - 1) / (r - 1))) / N := by
      simp only [orbitMean, orbit, char_add, char_nsmul, ← mul_sum, geom_sum_eq hr, r]
    have hbound (N : ℕ) : ‖orbitMean a b (mFourier h) N‖ ≤ (2 / ‖r - 1‖) / (N : ℝ) := by
      rw [hformula, norm_div, norm_mul, char_norm, one_mul, norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
      have h := norm_sub_le (r ^ N) 1
      simpa [norm_pow, r, char_norm, one_add_one_eq_two] using h
    exact squeeze_zero_norm hbound (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

omit [Fintype d] in
private theorem norm_orbitMean_le (a b : UnitAddTorus d) (f : C(UnitAddTorus d, ℂ)) (N : ℕ) :
    ‖orbitMean a b f N‖ ≤ ‖f‖ := by
  by_cases hN : N = 0
  · simp [hN, orbitMean]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  rw [orbitMean, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  calc
    ‖∑ i ∈ range N, f (orbit a b i)‖ ≤ ∑ i ∈ range N, ‖f (orbit a b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range N, ‖f‖ := sum_le_sum (fun i _ => f.norm_coe_le_norm _)
    _ = ‖f‖ * N := by simp [nsmul_eq_mul, mul_comm]

omit [Fintype d] in
private theorem mean_sub (a b : UnitAddTorus d) (f k : C(UnitAddTorus d, ℂ)) (N : ℕ) :
    orbitMean a b (f - k) N = orbitMean a b f N - orbitMean a b k N := by
  simp [orbitMean, sum_sub_distrib, sub_div]

private theorem continuous_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    (f : C(UnitAddTorus d, ℂ)) :
    Tendsto (orbitMean a b f) atTop (𝓝 (∫ x, f x)) := by
  let s := Submodule.span ℂ (Set.range (mFourier (d := d)))
  have hspan (k : C(UnitAddTorus d, ℂ)) (hk : k ∈ s) :
      Tendsto (orbitMean a b k) atTop (𝓝 (∫ x, k x)) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hk
    · rintro _ ⟨n, rfl⟩
      exact orbitMean_char ha b n
    · have hzero : orbitMean a b (0 : C(UnitAddTorus d, ℂ)) = fun _ => 0 := by
        funext N
        simp [orbitMean]
      simpa only [ContinuousMap.zero_apply, integral_zero, hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · intro f₁ f₂ _ _ h₁ h₂
      have heq : (∫ x, (f₁ + f₂) x) = (∫ x, f₁ x) + (∫ x, f₂ x) :=
        integral_add
          (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hadd : orbitMean a b (f₁ + f₂) = fun N => orbitMean a b f₁ N + orbitMean a b f₂ N := by
        funext N
        simp [orbitMean, sum_add_distrib, add_div]
      rw [hadd, heq]
      exact h₁.add h₂
    · intro c k _ h
      have hmul : orbitMean a b (c • k) = fun N => c * orbitMean a b k N := by
        funext N
        simp only [orbitMean, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]
      rw [hmul]
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using h.const_mul c
  have hclose : f ∈ closure (s : Set C(UnitAddTorus d, ℂ)) := by
    change f ∈ s.topologicalClosure
    rw [show s.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk, hfk⟩ := Metric.mem_closure_iff.mp hclose (ε / 3) (by positivity)
  have hd : ‖f - k‖ < ε / 3 := by simpa [dist_eq_norm] using hfk
  have hint : ‖(∫ x, f x) - (∫ x, k x)‖ ≤ ‖f - k‖ := by
    rw [← integral_sub
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
      (f := fun x => f x - k x) (Filter.Eventually.of_forall (fun x => (f - k).norm_coe_le_norm x))
  filter_upwards [Metric.tendsto_nhds.mp (hspan k hk) (ε / 3) (by positivity)] with N hN
  have hmid : ‖orbitMean a b k N - (∫ x, k x)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN
  have hleft : ‖orbitMean a b f N - orbitMean a b k N‖ ≤ ‖f - k‖ := by
    rw [← mean_sub]
    exact norm_orbitMean_le _ _ _ _
  rw [dist_eq_norm]
  calc
    ‖orbitMean a b f N - (∫ x, f x)‖ ≤
        ‖orbitMean a b f N - orbitMean a b k N‖ +
        ‖orbitMean a b k N - (∫ x, k x)‖ + ‖(∫ x, f x) - (∫ x, k x)‖ := by
      have h := dist_triangle4 (orbitMean a b f N) (orbitMean a b k N) (∫ x, k x) (∫ x, f x)
      rw [dist_comm (∫ x, k x) (∫ x, f x)] at h
      simpa only [dist_eq_norm] using h
    _ < ε := by linarith

private def empirical (a b : UnitAddTorus d) (N : ℕ) : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ n ∈ range (N + 1), Measure.dirac (orbit a b n), ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp [ENNReal.inv_mul_cancel]
  ⟩⟩

private theorem integral_empirical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : UnitAddTorus d) (N : ℕ) (f : UnitAddTorus d → E) :
    ∫ x, f x ∂(empirical a b N : Measure (UnitAddTorus d)) =
      ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ n ∈ range (N + 1), f (orbit a b n) := by
  change (∫ x, f x ∂(((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ n ∈ range (N + 1),
    Measure.dirac (orbit a b n))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  exact sum_congr rfl (fun i _ => integral_dirac f (orbit a b i))

private theorem empirical_tendsto {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d) :
    Tendsto (empirical a b) atTop
      (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus d))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have hm := (continuous_mean ha b f.toContinuousMap).comp (tendsto_add_atTop_nat 1)
  have heq (N : ℕ) : (∫ x, f x ∂(empirical a b N : Measure (UnitAddTorus d))) =
      orbitMean a b f.toContinuousMap (N + 1) := by
    rw [integral_empirical]
    simp [orbitMean, Complex.real_smul, div_eq_inv_mul]
  change Tendsto (fun N : ℕ => ∫ x, f x ∂(empirical a b N : Measure _)) atTop
    (𝓝 (∫ x, f.toContinuousMap x))
  simpa only [Function.comp_def, ← heq] using hm

private theorem indicator_mean {a : UnitAddTorus d} (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1)
    (b : UnitAddTorus d) {S : Set (UnitAddTorus d)} (hS : MeasurableSet S)
    (hboundary : volume (frontier S) = 0) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), S.indicator (fun _ => (1 : ℝ)) (orbit a b n)) /
      ((N + 1 : ℕ) : ℝ)) atTop (𝓝 (volume.real S)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (empirical_tendsto ha b) hboundary
  have hlim := (ENNReal.continuousAt_toReal
    (measure_ne_top (volume : Measure (UnitAddTorus d)) S)).tendsto.comp ht
  have hmean (N : ℕ) : ((empirical a b N : Measure (UnitAddTorus d)) S).toReal =
      (∑ n ∈ range (N + 1), S.indicator (fun _ => (1 : ℝ)) (orbit a b n)) / ((N + 1 : ℕ) : ℝ) := by
    have h := integral_empirical a b N (S.indicator (fun _ => (1 : ℝ)))
    change (∫ x, S.indicator (1 : UnitAddTorus d → ℝ) x ∂(empirical a b N : Measure _)) = _ at h
    rw [integral_indicator_one hS] at h
    simpa [measureReal_def, smul_eq_mul, div_eq_inv_mul] using h
  simpa only [Function.comp_def, hmean, measureReal_def] using hlim

private theorem finite_indicator_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    {ι : Type*} (s : Finset ι) (S : ι → Set (UnitAddTorus d)) (c : ι → ℝ)
    (hS : ∀ i ∈ s, MeasurableSet (S i)) (hboundary : ∀ i ∈ s, volume (frontier (S i)) = 0)
    {f : UnitAddTorus d → ℝ} (hf : ∀ x, f x = ∑ i ∈ s, c i * (S i).indicator (fun _ => 1) x) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x)) := by
  have hl := tendsto_finsetSum s (fun i hi =>
    (indicator_mean ha b (hS i hi) (hboundary i hi)).const_mul (c i))
  have hintegral : (∫ x, f x) = ∑ i ∈ s, c i * volume.real (S i) := by
    simp_rw [hf]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i hi
      rw [integral_const_mul]
      congr 1
      exact integral_indicator_one (hS i hi)
    · intro i hi
      apply Integrable.const_mul
      exact (integrable_const 1).indicator (hS i hi)
  rw [hintegral]
  refine hl.congr ?_
  intro N
  change (∑ i ∈ s, c i * ((∑ n ∈ range (N + 1), (S i).indicator (fun _ => (1 : ℝ))
      (orbit a b n)) / ((N + 1 : ℕ) : ℝ))) =
      (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ)
  rw [show (∑ n ∈ range (N + 1), f (orbit a b n)) =
      ∑ n ∈ range (N + 1), ∑ i ∈ s, c i * (S i).indicator (fun _ => (1 : ℝ)) (orbit a b n) from
    sum_congr rfl (fun n _ => hf _), sum_comm, sum_div]
  exact sum_congr rfl (fun i _ => by rw [← mul_div_assoc, mul_sum])

private theorem finite_range_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    (s : Finset ℝ) {f : UnitAddTorus d → ℝ} (hf : Measurable f) (hrange : ∀ x, f x ∈ s)
    (hboundary : ∀ c ∈ s, volume (frontier {x | f x = c}) = 0) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x)) := by
  classical
  refine finite_indicator_mean ha b s (fun c => {x | f x = c}) id
    (fun c _ => measurableSet_eq_fun hf measurable_const) hboundary ?_
  intro x
  rw [sum_eq_single (f x)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · exact fun hx => (hx (hrange x)).elim

private theorem finite_range_ae_continuous_mean {a : UnitAddTorus d}
    (ha : ∀ h : d → ℤ, h ≠ 0 → mFourier h a ≠ 1) (b : UnitAddTorus d)
    (s : Finset ℝ) {f : UnitAddTorus d → ℝ} (hf : Measurable f) (hrange : ∀ x, f x ∈ s)
    (hcontinuous : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), ContinuousAt f x) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), f (orbit a b n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x)) := by
  classical
  apply finite_range_mean ha b s hf hrange
  intro c _
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hcontinuous] with x hx
  have hopen := (s.erase (f x)).isClosed.isOpen_compl
  have hnear : ((s.erase (f x) : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 (f x) :=
    hopen.mem_nhds (by simp)
  have hEq : ∀ᶠ y in 𝓝 x, f y = f x := by
    filter_upwards [hx.eventually hnear] with y hy
    by_contra hne
    exact hy (mem_erase.mpr ⟨hne, hrange y⟩)
  let U : Set (UnitAddTorus d) := {y | f y = c}
  change x ∉ frontier U
  by_cases hc : f x = c
  · have hmem : x ∈ interior U := mem_interior_iff_mem_nhds.mpr
      (hEq.mono (fun y hy => hy.trans hc))
    exact fun h => h.2 hmem
  · rw [← frontier_compl U]
    have hmem : x ∈ interior Uᶜ := mem_interior_iff_mem_nhds.mpr
      (hEq.mono (fun y hy hy' => hc (hy.symm.trans hy')))
    exact fun h => h.2 hmem

private noncomputable def piRotation (k : ℕ) : UnitAddTorus (Fin k) :=
  fun i => ((Real.pi ^ (i.val + 1) : ℝ) : UnitAddCircle)

private theorem piRotation_nonresonant {k : ℕ} (h : Fin k → ℤ) (hne : h ≠ 0) :
    mFourier h (piRotation k) ≠ 1 := by
  let s : ℝ := ∑ i : Fin k, (h i : ℝ) * Real.pi ^ (i.val + 1)
  have hchar : mFourier h (piRotation k) = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * s) := by
    simp only [mFourier, ContinuousMap.coe_mk, piRotation, fourier_coe_apply, Complex.ofReal_one,
      div_one, ← Complex.exp_sum]
    congr 1
    rw [show (s : ℂ) = ∑ i : Fin k, (h i : ℂ) * ((Real.pi ^ (i.val + 1) : ℝ) : ℂ) by
      dsimp only [s]
      push_cast
      rfl, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  intro heq
  rw [hchar] at heq
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp heq
  have hfactor : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hs : (s : ℂ) = (z : ℂ) := by
    rw [mul_comm (z : ℂ)] at hz
    exact mul_left_cancel₀ hfactor hz
  have hreal : s = (z : ℝ) := by exact_mod_cast hs
  exact pi_combination_not_integer h hne z hreal

private noncomputable def discreteMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, f n) / N

private theorem range_split_parity (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, f n =
      (∑ n ∈ range ((N + 1) / 2), f (2 * n)) + ∑ n ∈ range (N / 2), f (2 * n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases h : N % 2 = 0
    · have h₁ : (N + 1) / 2 = N / 2 := by omega
      have h₂ : (N + 1 + 1) / 2 = N / 2 + 1 := by omega
      have h₃ : N = 2 * (N / 2) := by omega
      rw [h₁, h₂, sum_range_succ]
      rw [show f N = f (2 * (N / 2)) from congrArg f h₃]
      ring
    · have h₁ : (N + 1) / 2 = N / 2 + 1 := by omega
      have h₂ : (N + 1 + 1) / 2 = N / 2 + 1 := by omega
      have h₃ : f N = f (2 * (N / 2) + 1) := congrArg f (by omega)
      rw [h₁, h₂, h₃, sum_range_succ (fun n => f (2 * n + 1))]
      ring

private theorem double_half_limit (g : ℕ → ℕ)
    (h : ∀ n, n ≤ 2 * g n + 1 ∧ 2 * g n ≤ n + 1) :
    Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hε] with n hn hsmall
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₁ : (n : ℝ) ≤ 2 * (g n : ℝ) + 1 := by exact_mod_cast (h n).1
  have h₂ : 2 * (g n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (h n).2
  have hr : |2 * (g n : ℝ) - n| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, show (g n : ℝ) / n - 1 / 2 = (2 * (g n : ℝ) - n) / (2 * n) by
    field_simp [hn'.ne'], abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) * n)]
  calc
    _ ≤ (1 : ℝ) / (2 * n) := div_le_div_of_nonneg_right hr (by positivity)
    _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hn' (by linarith)
    _ < ε := hsmall

private theorem large_half : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
  refine tendsto_atTop.mpr (fun m => ?_)
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  omega

private theorem large_half_succ : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
  large_half.comp (tendsto_add_atTop_nat 1)

private theorem mean_from_parities {f : ℕ → ℝ} {u v : ℝ}
    (heven : Tendsto (discreteMean (fun n => f (2 * n))) atTop (𝓝 u))
    (hodd : Tendsto (discreteMean (fun n => f (2 * n + 1))) atTop (𝓝 v)) :
    Tendsto (discreteMean f) atTop (𝓝 ((u + v) / 2)) := by
  have hu := (double_half_limit (fun n => (n + 1) / 2) (fun n => by omega)).mul
    (heven.comp large_half_succ)
  have hv := (double_half_limit (fun n => n / 2) (fun n => by omega)).mul
    (hodd.comp large_half)
  have hlim := hu.add hv
  rw [show 1 / 2 * u + 1 / 2 * v = (u + v) / 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hK : (0 : ℝ) < ↑(N / 2) := by exact_mod_cast (by omega : 0 < N / 2)
  have hL : (0 : ℝ) < ↑((N + 1) / 2) := by exact_mod_cast (by omega : 0 < (N + 1) / 2)
  simp only [Function.comp_def, discreteMean]
  rw [range_split_parity f N]
  field_simp [hK.ne', hL.ne']

private theorem discreteMean_congr_eventually {f g : ℕ → ℝ} {u : ℝ} (hEq : f =ᶠ[atTop] g)
    (hlimit : Tendsto (discreteMean g) atTop (𝓝 u)) :
    Tendsto (discreteMean f) atTop (𝓝 u) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hEq
  let c := ∑ i ∈ range K, (f i - g i)
  have hdiff : Tendsto (fun N : ℕ => discreteMean f N - discreteMean g N) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat c).congr' ?_
    filter_upwards [eventually_ge_atTop K] with N hN
    simp only [discreteMean, ← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_subset (range_mono hN)
    intro i _ hi
    have h : K ≤ i := by simpa only [mem_range, not_lt] using hi
    rw [hK i h, sub_self]
  convert hdiff.add hlimit using 1
  · funext N
    exact (sub_add_cancel _ _).symm
  · simp

private theorem positive_mean_of_discrete {f : ℕ → ℝ} {u : ℝ}
    (h : Tendsto (discreteMean f) atTop (𝓝 u)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / N) atTop (𝓝 u) := by
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
    have hsum := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add
      (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [add_div, div_self hpos.ne']
  have hu := ((h.comp (tendsto_add_atTop_nat 1)).mul ht).sub
    (tendsto_const_div_atTop_nhds_zero_nat (f 0))
  rw [mul_one, sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsplit : (∑ n ∈ range (N + 1), f n) = f 0 + ∑ n ∈ Icc 1 N, f n := by
    have heq : range (N + 1) = insert 0 (Icc 1 N) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [heq, sum_insert (by simp)]
  simp only [discreteMean, Function.comp_def, hsplit, Nat.cast_succ]
  field_simp [hpos.ne']
  ring

end

end OMA.R_oeis_a073330_R3_Aux

end Weyl

-- ============================================================================
-- Section 3: Exact contracting dynamics and parent-tree decomposition of a(n)
-- Credit: adapted from oeis-a073330.R2 by @chenran818
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/36e0812a27290c62a2e91e234a5e5508f08c75ad/reductions/oeis-a073330.R2.lean (via LTS Wiki)
-- ============================================================================

section Dynamics

open Function OMA.S_oeis_a073330

namespace OMA.R_oeis_a073330_R3_Aux

private noncomputable def ascend (α : ℝ) (n : ℕ) : ℕ := ⌊α * n⌋₊

private noncomputable def descend (α : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) / α⌋₊

private noncomputable def parent (α : ℝ) (n : ℕ) : ℕ := descend α (2 * (n / 2))

private noncomputable def inverseParent (α : ℝ) (m : ℕ) : ℕ := 2 * ⌈α * m / 2⌉₊

private noncomputable def oddRunLen (n : ℕ) : ℕ :=
  sInf {r : ℕ | Even ((ascend Real.pi)^[r] n)}

private noncomputable def batchCostK (K : ℕ) (n : ℕ) : ℕ := by
  classical
  exact if n < 2 then 0 else
    1 + 2 * ((Finset.range K).filter (fun j => ∀ i ≤ j, Odd ((ascend Real.pi)^[i] n))).card

private theorem batchCostK_le (K n : ℕ) : batchCostK K n ≤ 1 + 2 * K := by
  classical
  unfold batchCostK
  split
  · omega
  · have h := Finset.card_filter_le (s := Finset.range K)
        (fun j => ∀ i ≤ j, Odd ((ascend Real.pi)^[i] n))
    rw [Finset.card_range] at h
    omega

private theorem inverseParent_le_iff {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    inverseParent α m ≤ n ↔ m ≤ parent α n := by
  unfold inverseParent parent descend
  have hdiv : (0 : ℝ) ≤ ↑(2 * (n / 2) : ℕ) / α := by positivity
  rw [show 2 * ⌈α * (m : ℝ) / 2⌉₊ ≤ n ↔ ⌈α * (m : ℝ) / 2⌉₊ ≤ n / 2 by omega]
  rw [Nat.ceil_le, Nat.le_floor_iff hdiv, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    le_div_iff₀ hα]
  push_cast
  rw [mul_comm α, mul_comm (2 : ℝ)]

private theorem parent_pi_zero : parent Real.pi 0 = 0 := by
  simp [parent, descend]

private theorem parent_pi_one : parent Real.pi 1 = 0 := by
  simp [parent, descend]

private theorem Flarge_pi {n : ℕ} (hn : 0 < n) : n + 1 ≤ ascend Real.pi n := by
  unfold ascend
  apply (Nat.le_floor_iff (by positivity)).mpr
  have hpi := Real.pi_gt_three
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  nlinarith

private theorem Gsmall_pi {n : ℕ} (hn : 0 < n) : descend Real.pi n < n := by
  unfold descend
  apply (Nat.floor_lt (by positivity)).mpr
  rw [div_lt_iff₀ Real.pi_pos]
  have hpi := Real.pi_gt_three
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  nlinarith

private theorem inverse_two_pi (n d : ℕ) (hn : 0 < n) (hd : d ≤ 1) :
    descend Real.pi (ascend Real.pi n - d) = n - 1 := by
  have hpi := Real.pi_gt_three
  have hFlt : (ascend Real.pi n : ℝ) < Real.pi * n := by
    have hle := Nat.floor_le (by positivity : 0 ≤ Real.pi * (n : ℝ))
    have hirr : Irrational (Real.pi * (n : ℝ)) :=
      irrational_mul_natCast_iff.mpr ⟨by omega, irrational_pi⟩
    exact lt_of_le_of_ne hle (Ne.symm (hirr.ne_nat (ascend Real.pi n)))
  have hlo : Real.pi * (n : ℝ) < (ascend Real.pi n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnd : d ≤ ascend Real.pi n := by have := Flarge_pi hn; omega
  have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  unfold descend
  apply (Nat.floor_eq_iff (by positivity)).mpr
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hnd]
  push_cast
  constructor
  · rw [le_div_iff₀ Real.pi_pos]
    nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]
    nlinarith

private theorem step_odd_pi {n : ℕ} (h : Odd n) : step n = ascend Real.pi n := by
  simp [step, ascend, Nat.not_even_iff_odd.mpr h]

private theorem step_even_pi {n : ℕ} (h : Even n) : step n = descend Real.pi n := by
  simp [step, descend, h]

private theorem odd_sub_even {n : ℕ} (h : Odd n) : Even (n - 1) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega

private theorem forward_pi (n r : ℕ) (ho : ∀ i < r, Odd ((ascend Real.pi)^[i] n)) :
    step^[r] n = (ascend Real.pi)^[r] n := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih (fun i hi => ho i (by omega))]
      exact step_odd_pi (ho r (by omega))

private theorem reverse_pi (n r : ℕ) (ho : ∀ i ≤ r, Odd ((ascend Real.pi)^[i] n)) :
    step^[r] ((ascend Real.pi)^[r] n - 1) = n - 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply, step_even_pi (odd_sub_even (ho (r + 1) le_rfl)),
        Function.iterate_succ_apply']
      have hp : 0 < (ascend Real.pi)^[r] n := (ho r (by omega)).pos
      rw [inverse_two_pi _ 1 hp le_rfl]
      exact ih (fun i hi => ho i (by omega))

private theorem returned_pi (n r : ℕ) (ho : ∀ i < r, Odd ((ascend Real.pi)^[i] n))
    (he : Even ((ascend Real.pi)^[r] n)) (hr : 0 < r) : step^[r + r] n = n - 1 := by
  rw [Function.iterate_add_apply, forward_pi n r ho]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Function.iterate_succ_apply, step_even_pi he, Function.iterate_succ_apply']
  have hp : 0 < (ascend Real.pi)^[k] n := (ho k (by omega)).pos
  rw [show descend Real.pi (ascend Real.pi ((ascend Real.pi)^[k] n)) =
      (ascend Real.pi)^[k] n - 1 from by simpa using inverse_two_pi _ 0 hp (by decide)]
  exact reverse_pi n k (fun i hi => ho i (by omega))

private theorem terminates_pi
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n)) :
    ∀ n : ℕ, ∃ k : ℕ, step^[k] n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hz : n = 0
      · exact ⟨0, by simpa using hz⟩
      by_cases he : Even n
      · obtain ⟨k, hk⟩ := ih (descend Real.pi n) (Gsmall_pi (by omega))
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, step_even_pi he, hk]
      · have ho : Odd n := Nat.not_even_iff_odd.mp he
        let r := Nat.find (h1 n ho)
        have hr : Even ((ascend Real.pi)^[r] n) := Nat.find_spec (h1 n ho)
        have hmin (i : ℕ) (hi : i < r) : Odd ((ascend Real.pi)^[i] n) :=
          Nat.not_even_iff_odd.mp (Nat.find_min (h1 n ho) hi)
        have hrpos : 0 < r := by
          by_contra! hh
          have h0 : r = 0 := by omega
          rw [h0] at hr
          exact he hr
        obtain ⟨k, hk⟩ := ih (n - 1) (by omega)
        refine ⟨k + (r + r), ?_⟩
        rw [Function.iterate_add_apply, returned_pi n r hmin hr hrpos, hk]

private theorem hit_mem_pi (ht : ∀ n : ℕ, ∃ k, step^[k] n = 0) (n : ℕ) :
    1 ≤ a n ∧ step^[a n - 1] n = 0 := by
  change sInf {k : ℕ | 1 ≤ k ∧ step^[k - 1] n = 0} ∈ {k : ℕ | 1 ≤ k ∧ step^[k - 1] n = 0}
  apply Nat.sInf_mem
  obtain ⟨k, hk⟩ := ht n
  exact ⟨k + 1, by simp [hk]⟩

private theorem a_zero_pi : a 0 = 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    simp
  · have h : {k : ℕ | 1 ≤ k ∧ step^[k - 1] 0 = 0}.Nonempty := ⟨1, by simp⟩
    exact (Nat.sInf_mem h).1

private theorem a_step_pi (ht : ∀ n : ℕ, ∃ k, step^[k] n = 0) (n : ℕ) (hn : 0 < n) :
    a n = a (step n) + 1 := by
  have h1 := hit_mem_pi ht n
  have h2 := hit_mem_pi ht (step n)
  have hn2 : 2 ≤ a n := by
    by_contra! hh
    have hEq : a n - 1 = 0 := by omega
    rw [hEq] at h1
    exact (Nat.ne_of_gt hn) h1.2
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    rw [show a (step n) + 1 - 1 = (a (step n) - 1) + 1 by omega, Function.iterate_succ_apply, h2.2]
  · have hl : a (step n) ≤ a n - 1 := by
      apply Nat.sInf_le
      refine ⟨by omega, ?_⟩
      have hm := h1.2
      rw [show a n - 1 = (a n - 1 - 1) + 1 by omega, Function.iterate_succ_apply] at hm
      exact hm
    omega

private theorem a_forward_pi (ht : ∀ n : ℕ, ∃ k, step^[k] n = 0) (n r : ℕ)
    (ho : ∀ i < r, Odd ((ascend Real.pi)^[i] n)) :
    a n = a ((ascend Real.pi)^[r] n) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h := ih (fun i hi => ho i (by omega))
      have hs := a_step_pi ht ((ascend Real.pi)^[r] n) (ho r (by omega)).pos
      rw [step_odd_pi (ho r (by omega))] at hs
      rw [Function.iterate_succ_apply']
      omega

private theorem a_reverse_pi (ht : ∀ n : ℕ, ∃ k, step^[k] n = 0) (n r : ℕ)
    (ho : ∀ i ≤ r, Odd ((ascend Real.pi)^[i] n)) :
    a ((ascend Real.pi)^[r] n - 1) = a (n - 1) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hp := (ho r (by omega)).pos
      have hlarge := Flarge_pi hp
      have hpos : 0 < (ascend Real.pi)^[r + 1] n - 1 := by
        rw [Function.iterate_succ_apply']; omega
      rw [a_step_pi ht _ hpos, step_even_pi (odd_sub_even (ho (r + 1) le_rfl)),
        Function.iterate_succ_apply', inverse_two_pi _ 1 hp le_rfl,
        ih (fun i hi => ho i (by omega))]
      omega

private theorem a_odd_run_pi (ht : ∀ n : ℕ, ∃ k, step^[k] n = 0) (n r : ℕ)
    (hon : Odd n) (ho : ∀ i < r, Odd ((ascend Real.pi)^[i] n))
    (he : Even ((ascend Real.pi)^[r] n)) :
    a n = a (n - 1) + 2 * r := by
  have hr : 0 < r := by
    by_contra! hn
    have hr0 : r = 0 := by omega
    rw [hr0] at he
    exact (Nat.not_even_iff_odd.mpr hon) he
  have hf := a_forward_pi ht n r ho
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hp := (ho k (by omega)).pos
  have hpos : 0 < (ascend Real.pi)^[k + 1] n := by
    rw [Function.iterate_succ_apply']; have := Flarge_pi hp; omega
  have hs := a_step_pi ht ((ascend Real.pi)^[k + 1] n) hpos
  rw [step_even_pi he, Function.iterate_succ_apply'] at hs
  rw [show descend Real.pi (ascend Real.pi ((ascend Real.pi)^[k] n)) =
      (ascend Real.pi)^[k] n - 1 from by simpa using inverse_two_pi _ 0 hp (by decide)] at hs
  have hb := a_reverse_pi ht n k (fun i hi => ho i (by omega))
  simp only [Nat.succ_eq_add_one] at hf
  rw [Function.iterate_succ_apply'] at hf
  omega

private theorem oddRunLen_even {n : ℕ} (he : Even n) : oddRunLen n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  simpa using he

private theorem oddRunLen_spec
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    {n : ℕ} (ho : Odd n) :
    Even ((ascend Real.pi)^[oddRunLen n] n) ∧
      ∀ i < oddRunLen n, Odd ((ascend Real.pi)^[i] n) := by
  have hne : {r : ℕ | Even ((ascend Real.pi)^[r] n)}.Nonempty := h1 n ho
  refine ⟨Nat.sInf_mem hne, fun i hi => ?_⟩
  by_contra hnot
  have hev : Even ((ascend Real.pi)^[i] n) := Nat.not_odd_iff_even.mp hnot
  have hle : oddRunLen n ≤ i := Nat.sInf_le hev
  omega

private theorem a_parent_eq
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    {n : ℕ} (hn : 2 ≤ n) :
    a n = a (parent Real.pi n) + 1 + 2 * oddRunLen n := by
  have ht := terminates_pi h1
  by_cases he : Even n
  · have h2 : 2 * (n / 2) = n := by obtain ⟨k, hk⟩ := he; omega
    rw [oddRunLen_even he, a_step_pi ht n (by omega), step_even_pi he]
    simp [parent, h2]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hspec := oddRunLen_spec h1 ho
    have hodd := a_odd_run_pi ht n (oddRunLen n) ho hspec.2 hspec.1
    have hev : Even (n - 1) := odd_sub_even ho
    have h2 : 2 * (n / 2) = n - 1 := by obtain ⟨k, hk⟩ := ho; omega
    have hstep := a_step_pi ht (n - 1) (by omega)
    rw [step_even_pi hev] at hstep
    have hp : parent Real.pi n = descend Real.pi (n - 1) := by simp [parent, h2]
    rw [hp]
    omega

private theorem batchCostK_add_tail
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    (K : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    batchCostK K n + 2 * (oddRunLen n - K) = 1 + 2 * oddRunLen n := by
  classical
  unfold batchCostK
  rw [if_neg (not_lt_of_ge hn)]
  by_cases he : Even n
  · rw [oddRunLen_even he]
    have hf : ((Finset.range K).filter (fun j => ∀ i ≤ j, Odd ((ascend Real.pi)^[i] n))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hh := (Finset.mem_filter.mp hj).2 0 (Nat.zero_le j)
      exact (Nat.not_even_iff_odd.mpr hh) he
    simp [hf]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hspec := oddRunLen_spec h1 ho
    have hfilt : (Finset.range K).filter (fun j => ∀ i ≤ j, Odd ((ascend Real.pi)^[i] n)) =
        Finset.range (min K (oddRunLen n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨hjK, hall⟩
        refine ⟨hjK, ?_⟩
        by_contra! hle
        exact (Nat.not_even_iff_odd.mpr (hall (oddRunLen n) hle)) hspec.1
      · rintro ⟨hjK, hjr⟩
        exact ⟨hjK, fun i hi => hspec.2 i (by omega)⟩
    rw [hfilt, Finset.card_range]
    omega

private theorem a_one_eq_seven
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n)) :
    a 1 = 7 := by
  have ht := terminates_pi h1
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hF1 : ascend Real.pi 1 = 3 := by
    unfold ascend; rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  have hF3 : ascend Real.pi 3 = 9 := by
    unfold ascend; rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  have hF9 : ascend Real.pi 9 = 28 := by
    unfold ascend
    have hpi_lo4 : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_hi4 : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  have hodd : ∀ i < 3, Odd ((ascend Real.pi)^[i] 1) := by
    intro i hi
    interval_cases i
    · exact ⟨0, by simp⟩
    · change Odd (ascend Real.pi 1)
      rw [hF1]; exact ⟨1, by omega⟩
    · change Odd (ascend Real.pi (ascend Real.pi 1))
      rw [hF1, hF3]; exact ⟨4, by omega⟩
  have hev : Even ((ascend Real.pi)^[3] 1) := by
    change Even (ascend Real.pi (ascend Real.pi (ascend Real.pi 1)))
    rw [hF1, hF3, hF9]; exact ⟨14, by omega⟩
  have hrun := a_odd_run_pi ht 1 3 ⟨0, by omega⟩ hodd hev
  rw [show 1 - 1 = 0 by rfl, a_zero_pi] at hrun
  omega

private theorem a_ge_sum_batchCostK
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    (K n L : ℕ) :
    ∑ j ∈ Finset.range L, batchCostK K ((parent Real.pi)^[j] n) ≤ a n := by
  induction L generalizing n with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
      have hsub := ih (parent Real.pi n)
      by_cases hn : 2 ≤ n
      · have hp := a_parent_eq h1 hn
        have hb := batchCostK_add_tail h1 K hn
        omega
      · have h0 : batchCostK K n = 0 := by unfold batchCostK; rw [if_pos (by omega)]
        have hp0 : parent Real.pi n = 0 := by
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · exact parent_pi_zero
          · exact parent_pi_one
        have ha : a 0 ≤ a n := by
          rw [a_zero_pi]
          exact (hit_mem_pi (terminates_pi h1) n).1
        rw [hp0] at hsub
        rw [h0, hp0]
        omega

private theorem a_le_sum_batchCostK_add_tail
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    (K n L : ℕ) (hL : (parent Real.pi)^[L] n = 0) :
    a n ≤ 7 + ∑ j ∈ Finset.range L, batchCostK K ((parent Real.pi)^[j] n) +
      ∑ j ∈ Finset.range L, 2 * (oddRunLen ((parent Real.pi)^[j] n) - K) := by
  induction L generalizing n with
  | zero =>
      simp only [Function.iterate_zero_apply] at hL
      subst hL
      simp [a_zero_pi]
  | succ L ih =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hL ⊢
      by_cases hn : 2 ≤ n
      · have hsub := ih (parent Real.pi n) hL
        have hp := a_parent_eq h1 hn
        have hb := batchCostK_add_tail h1 K hn
        omega
      · have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl
        · rw [a_zero_pi]; omega
        · rw [a_one_eq_seven h1]; omega

end OMA.R_oeis_a073330_R3_Aux

end Dynamics

-- ============================================================================
-- Section 4: Phase vectors, development map, and rounding/gap averages
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/64625 (via LTS Wiki)
-- ============================================================================

section PhaseModel

open MeasureTheory Set Filter Function Topology
open scoped BigOperators

namespace OMA.R_oeis_a073330_R3_Aux

private abbrev PhaseVector (J : ℕ) := Fin J → UnitAddCircle

private noncomputable def phaseValue (x : UnitAddCircle) : ℝ :=
  2 * ((AddCircle.equivIco 1 0 x : Ico (0 : ℝ) (0 + 1)) : ℝ)

private noncomputable def phaseParity (x : UnitAddCircle) : ℤ := ⌊phaseValue x⌋

private noncomputable def phaseFraction (x : UnitAddCircle) : ℝ := Int.fract (phaseValue x)

private theorem phaseValue_range (x : UnitAddCircle) : phaseValue x ∈ Ico (0 : ℝ) 2 := by
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  unfold phaseValue
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem phaseParity_zero_or_one (x : UnitAddCircle) :
    phaseParity x = 0 ∨ phaseParity x = 1 := by
  have h1 : 0 ≤ phaseParity x := Int.floor_nonneg.mpr (phaseValue_range x).1
  have h2 : phaseParity x < 2 := Int.floor_lt.mpr (by simpa using (phaseValue_range x).2)
  omega

private theorem measurable_phaseValue : Measurable phaseValue :=
  measurable_const.mul
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)

private theorem measurable_phaseParity : Measurable phaseParity :=
  Int.measurable_floor.comp measurable_phaseValue

private theorem measurable_phaseFraction : Measurable phaseFraction := by
  unfold phaseFraction Int.fract
  exact measurable_phaseValue.sub
    ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp measurable_phaseParity)

private theorem phaseValue_coe_half (x : ℝ) :
    phaseValue (((x / 2 : ℝ) : UnitAddCircle)) = x - 2 * (⌊x / 2⌋ : ℤ) := by
  have hmem : Int.fract (x / 2) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one (x / 2)⟩
  unfold phaseValue
  rw [← AddCircle.coe_fract (x / 2), AddCircle.equivIco_coe_eq hmem]
  simp only [Int.fract]
  ring

private theorem phaseParity_coe_half (x : ℝ) :
    phaseParity (((x / 2 : ℝ) : UnitAddCircle)) = ⌊x⌋ - 2 * ⌊x / 2⌋ := by
  unfold phaseParity
  rw [phaseValue_coe_half, ← Int.cast_ofNat, ← Int.cast_mul, Int.floor_sub_intCast]

private theorem phaseFraction_coe_half (x : ℝ) :
    phaseFraction (((x / 2 : ℝ) : UnitAddCircle)) = Int.fract x := by
  unfold phaseFraction
  rw [phaseValue_coe_half, ← Int.cast_ofNat, ← Int.cast_mul, Int.fract_sub_intCast]

private noncomputable def splitPhases (J : ℕ) :
    PhaseVector (J + 1) ≃ᵐ UnitAddCircle × PhaseVector J :=
  MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) 0

@[local simp] private theorem splitPhases_apply {J : ℕ} (x : PhaseVector (J + 1)) :
    splitPhases J x = (x 0, Fin.tail x) := rfl

@[local simp] private theorem splitPhases_symm_apply {J : ℕ}
    (x : UnitAddCircle × PhaseVector J) :
    (splitPhases J).symm x = Fin.cons x.1 x.2 := by
  simp [splitPhases, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

private theorem measurePreserving_splitPhases (J : ℕ) :
    MeasurePreserving (splitPhases J) volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ => UnitAddCircle) 0

private noncomputable def develop (α : ℝ) : (J : ℕ) → ℝ → PhaseVector J → PhaseVector J
  | 0, _, x => x
  | J + 1, δ, x =>
      let y : UnitAddCircle := x 0 + ((α * δ / 2 : ℝ) : UnitAddCircle)
      Fin.cons y (develop α J (α * δ - phaseFraction y) (Fin.tail x))

private theorem measurable_develop (α : ℝ) (J : ℕ) :
    Measurable (fun z : ℝ × PhaseVector J => develop α J z.1 z.2) := by
  induction J with
  | zero => exact measurable_snd
  | succ J ih =>
      let y (z : ℝ × PhaseVector (J + 1)) :=
        z.2 0 + ((α * z.1 / 2 : ℝ) : UnitAddCircle)
      have hy : Measurable y :=
        ((measurable_pi_apply 0).comp measurable_snd).add
          (AddCircle.measurable_mk'.comp ((measurable_const.mul measurable_fst).div_const 2))
      have hδ : Measurable (fun z : ℝ × PhaseVector (J + 1) => α * z.1 - phaseFraction (y z)) :=
        (measurable_const.mul measurable_fst).sub (measurable_phaseFraction.comp hy)
      have ht : Measurable (fun z : ℝ × PhaseVector (J + 1) => Fin.tail z.2) :=
        measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
      apply measurable_pi_lambda
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [develop, Fin.cons_zero] using hy
      · simpa only [develop, Fin.cons_succ, Function.comp_def, y] using
          (measurable_pi_apply j).comp (ih.comp (hδ.prodMk ht))

private theorem measurePreserving_develop (α : ℝ) (J : ℕ) (δ : ℝ) :
    MeasurePreserving (develop α J δ) volume volume := by
  induction J generalizing δ with
  | zero => exact MeasurePreserving.id volume
  | succ J ih =>
      let shift : UnitAddCircle := ((α * δ / 2 : ℝ) : UnitAddCircle)
      let correction (x : UnitAddCircle) := α * δ - phaseFraction (x + shift)
      have hc : Measurable correction := measurable_const.sub
        (measurable_phaseFraction.comp (measurable_id.add_const shift))
      have hs : MeasurePreserving (fun x : UnitAddCircle => x + shift) volume volume :=
        measurePreserving_add_right volume shift
      have ht : Measurable (fun z : UnitAddCircle × PhaseVector J =>
          develop α J (correction z.1) z.2) :=
        (measurable_develop α J).comp ((hc.comp measurable_fst).prodMk measurable_snd)
      have hshear := hs.skew_product (g := fun x z => develop α J (correction x) z) ht
        (Filter.Eventually.of_forall (fun x => (ih (correction x)).map_eq))
      have hsplit := measurePreserving_splitPhases J
      convert (hsplit.symm.comp hshear).comp hsplit using 1
      funext z
      simp [develop, shift, correction, Function.comp_def]

private noncomputable def rawPhases (α : ℝ) (J : ℕ) (x : ℝ) : PhaseVector J :=
  fun i => ((α ^ (i.val + 1) * x / 2 : ℝ) : UnitAddCircle)

private noncomputable def orbitPhases (α : ℝ) (J m : ℕ) : PhaseVector J :=
  fun i => ((α * ((ascend α)^[i.val] m : ℕ) / 2 : ℝ) : UnitAddCircle)

private theorem develop_on_rawPhases {α : ℝ} (hα : 0 ≤ α) (J m : ℕ) (x : ℝ) :
    develop α J ((m : ℝ) - x) (rawPhases α J x) = orbitPhases α J m := by
  induction J generalizing m x with
  | zero => exact Subsingleton.elim _ _
  | succ J ih =>
      have hy : rawPhases α (J + 1) x 0 + ((α * ((m : ℝ) - x) / 2 : ℝ) : UnitAddCircle) =
          ((α * m / 2 : ℝ) : UnitAddCircle) := by
        unfold rawPhases
        rw [← AddCircle.coe_add]
        congr 1
        simp only [Fin.val_zero, Nat.zero_add, pow_one]
        ring
      have hδ : α * ((m : ℝ) - x) - phaseFraction ((α * m / 2 : ℝ) : UnitAddCircle) =
          (ascend α m : ℝ) - α * x := by
        rw [phaseFraction_coe_half]
        unfold Int.fract ascend
        rw [natCast_floor_eq_intCast_floor (by positivity)]
        ring
      have ht : Fin.tail (rawPhases α (J + 1) x) = rawPhases α J (α * x) := by
        funext i
        unfold Fin.tail rawPhases
        congr 1
        rw [Fin.val_succ, pow_succ]
        ring
      rw [develop, hy, hδ, ht, ih (ascend α m) (α * x)]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [orbitPhases]
      · simp [orbitPhases, Function.iterate_succ_apply]

private theorem phaseParity_orbit_iff {α : ℝ} (hα : 0 ≤ α) (J m : ℕ) (i : Fin J) :
    phaseParity (orbitPhases α J m i) = 1 ↔ Odd ((ascend α)^[i.val + 1] m) := by
  let k := (ascend α)^[i.val] m
  have hp := phaseParity_zero_or_one ((α * k / 2 : ℝ) : UnitAddCircle)
  rw [phaseParity_coe_half] at hp
  change phaseParity ((α * k / 2 : ℝ) : UnitAddCircle) = 1 ↔ _
  rw [phaseParity_coe_half, Function.iterate_succ_apply']
  unfold ascend
  have hf : (⌊α * (k : ℝ)⌋₊ : ℤ) = ⌊α * (k : ℝ)⌋ := Int.natCast_floor_eq_floor (by positivity)
  change _ ↔ Odd ⌊α * (k : ℝ)⌋₊
  rw [Nat.odd_iff]
  omega

private noncomputable def roundEven (x : ℝ) : ℝ := 2 * (⌈x / 2⌉ : ℝ)

private noncomputable def roundingError (x : ℝ) : ℝ := roundEven x - x

private theorem roundEven_mono : Monotone roundEven := by
  intro x y hxy
  unfold roundEven
  have hc : ⌈x / 2⌉ ≤ ⌈y / 2⌉ := Int.ceil_mono (by linarith)
  have hc' : (⌈x / 2⌉ : ℝ) ≤ (⌈y / 2⌉ : ℝ) := by exact_mod_cast hc
  linarith

private theorem roundingError_bounds (x : ℝ) : 0 ≤ roundingError x ∧ roundingError x < 2 := by
  have h := Int.le_ceil (x / 2)
  have h' := Int.ceil_lt_add_one (x / 2)
  unfold roundingError roundEven
  constructor <;> linarith

private theorem measurable_roundEven : Measurable roundEven := by
  unfold roundEven
  fun_prop

private theorem measurable_roundingError : Measurable roundingError :=
  measurable_roundEven.sub measurable_id

private theorem roundingError_add_even (x : ℝ) (k : ℤ) :
    roundingError (x + 2 * k) = roundingError x := by
  unfold roundingError roundEven
  rw [show (x + 2 * (k : ℝ)) / 2 = x / 2 + k by ring, Int.ceil_add_intCast, Int.cast_add]
  ring

private theorem roundingError_periodic : Function.Periodic roundingError 2 := by
  intro x
  simpa only [Int.cast_one, mul_one] using roundingError_add_even x 1

private theorem roundEven_val {x : ℝ} {k : ℤ} (hlo : 2 * ((k : ℝ) - 1) < x) (hhi : x ≤ 2 * k) :
    roundEven x = 2 * k := by
  unfold roundEven
  have hceil : ⌈x / 2⌉ = k := Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hceil]

private theorem roundingError_shift_intervalIntegrable (d a b : ℝ) :
    IntervalIntegrable (fun x => roundingError (x + d)) volume a b := by
  have hmeas : Measurable (fun x => roundingError (x + d)) :=
    measurable_roundingError.comp (measurable_id.add_const d)
  constructor
  all_goals
    apply Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc]) hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (roundingError_bounds (x + d)).1]
      exact (roundingError_bounds _).2.le)

private theorem integral_linear_ramp (c a b : ℝ) :
    (∫ x in a..b, c - x) = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, _root_.integral_id, smul_eq_mul]
  ring

private theorem integral_roundingError_ramp {a b : ℝ} {k : ℤ}
    (hlo : 2 * ((k : ℝ) - 1) ≤ a) (hab : a ≤ b) (hhi : b ≤ 2 * k) :
    (∫ x in a..b, roundingError x) = 2 * (k : ℝ) * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  rw [← integral_linear_ramp]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  unfold roundingError
  rw [roundEven_val (hlo.trans_lt hx.1) (hx.2.le.trans hhi)]

private theorem integral_roundingError_full (d : ℝ) :
    (∫ x in (0 : ℝ)..2, roundingError (x + d)) = 2 := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 : ℝ),
    roundingError_periodic.intervalIntegral_add_eq d 0, zero_add]
  rw [integral_roundingError_ramp (k := 1) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private theorem integral_roundingError_unit_shift {s : ℝ} (hs : 0 ≤ s) (hs' : s < 2) :
    1 / 2 ≤ (∫ x in s..s + 1, roundingError x) ∧ (∫ x in s..s + 1, roundingError x) ≤ 3 / 2 := by
  by_cases h : s ≤ 1
  · rw [integral_roundingError_ramp (k := 1) (by norm_num; linarith) (by linarith)
      (by norm_num; linarith)]
    constructor <;> norm_num <;> nlinarith
  · have hi₁ : IntervalIntegrable roundingError volume s 2 := by
      simpa only [add_zero] using roundingError_shift_intervalIntegrable 0 s 2
    have hi₂ : IntervalIntegrable roundingError volume 2 (s + 1) := by
      simpa only [add_zero] using roundingError_shift_intervalIntegrable 0 2 (s + 1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      integral_roundingError_ramp (k := 1) (by norm_num; linarith) hs'.le (by norm_num),
      integral_roundingError_ramp (k := 2) (by norm_num) (by linarith) (by norm_num; linarith)]
    constructor <;> norm_num <;> nlinarith

private theorem integral_roundingError_unit (d : ℝ) :
    1 / 2 ≤ (∫ x in (0 : ℝ)..1, roundingError (x + d)) ∧
      (∫ x in (0 : ℝ)..1, roundingError (x + d)) ≤ 3 / 2 := by
  let k := ⌊d / 2⌋
  let s := d - 2 * (k : ℝ)
  have hlo := Int.floor_le (d / 2)
  have hhi := Int.lt_floor_add_one (d / 2)
  have hs : 0 ≤ s := by dsimp [s, k]; linarith
  have hs' : s < 2 := by dsimp [s, k]; linarith
  have he (x : ℝ) : roundingError (x + d) = roundingError (x + s) := by
    rw [show x + d = x + s + 2 * (k : ℝ) by dsimp [s]; ring, roundingError_add_even]
  simp_rw [he, intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ) s]
  exact integral_roundingError_unit_shift hs hs'

private noncomputable def roundedGap (α upper lower t : ℝ) : ℝ :=
  roundEven (t + α * upper) - roundEven (t + α * lower)

private theorem roundedGap_eq (α upper lower t : ℝ) :
    roundedGap α upper lower t =
      α * (upper - lower) + roundingError (t + α * upper) - roundingError (t + α * lower) := by
  unfold roundedGap roundingError
  ring

private theorem integral_roundedGap_full (α upper lower : ℝ) :
    (∫ t in (0 : ℝ)..2, roundedGap α upper lower t) = 2 * α * (upper - lower) := by
  simp_rw [roundedGap_eq]
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_const.add (roundingError_shift_intervalIntegrable (α * upper) 0 2))
    (roundingError_shift_intervalIntegrable (α * lower) 0 2),
    intervalIntegral.integral_add intervalIntegrable_const
      (roundingError_shift_intervalIntegrable (α * upper) 0 2),
    integral_roundingError_full, integral_roundingError_full, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

private theorem integral_roundedGap_odd_bounds (α upper lower : ℝ) :
    α * (upper - lower) - 1 ≤ (∫ t in (0 : ℝ)..1, roundedGap α upper lower (t + 1)) ∧
      (∫ t in (0 : ℝ)..1, roundedGap α upper lower (t + 1)) ≤ α * (upper - lower) + 1 := by
  simp_rw [roundedGap_eq, add_assoc]
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_const.add (roundingError_shift_intervalIntegrable (1 + α * upper) 0 1))
    (roundingError_shift_intervalIntegrable (1 + α * lower) 0 1),
    intervalIntegral.integral_add intervalIntegrable_const
      (roundingError_shift_intervalIntegrable (1 + α * upper) 0 1),
    intervalIntegral.integral_const, smul_eq_mul]
  have hu := integral_roundingError_unit (1 + α * upper)
  have hl := integral_roundingError_unit (1 + α * lower)
  constructor <;> linarith

private noncomputable def phaseOffset (α : ℝ) (x : UnitAddCircle) (D : ℝ) : ℝ :=
  roundEven (phaseValue x + α * D) - (phaseParity x : ℝ)

private theorem phaseOffset_mono {α : ℝ} (hα : 0 ≤ α) (x : UnitAddCircle) :
    Monotone (phaseOffset α x) := by
  intro d₁ d₂ hle
  unfold phaseOffset
  have h1 : phaseValue x + α * d₁ ≤ phaseValue x + α * d₂ :=
    add_le_add_right (mul_le_mul_of_nonneg_left hle hα) _
  linarith [roundEven_mono h1]

private noncomputable def finalOffset (α : ℝ) : (J : ℕ) → PhaseVector J → ℝ → ℝ
  | 0, _, D => D
  | J + 1, x, D => finalOffset α J (Fin.tail x) (phaseOffset α (x 0) D)

private theorem finalOffset_mono {α : ℝ} (hα : 0 ≤ α) (J : ℕ) (x : PhaseVector J) :
    Monotone (finalOffset α J x) := by
  induction J with
  | zero => exact monotone_id
  | succ J ih =>
      intro d₁ d₂ hle
      exact ih (Fin.tail x) (phaseOffset_mono hα (x 0) hle)

private noncomputable def finalGap (α : ℝ) (J : ℕ) (x : PhaseVector J) (upper lower : ℝ) : ℝ :=
  finalOffset α J x upper - finalOffset α J x lower

private theorem finalGap_nonneg {α : ℝ} (hα : 0 ≤ α) (J : ℕ) (x : PhaseVector J)
    {u l : ℝ} (hlu : l ≤ u) : 0 ≤ finalGap α J x u l := by
  unfold finalGap
  linarith [finalOffset_mono hα J x hlu]

private noncomputable def oddPrefix : (J : ℕ) → ℕ → PhaseVector J → ℝ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | J + 1, k + 1, x => if phaseParity (x 0) = 1 then oddPrefix J k (Fin.tail x) else 0

@[local simp] private theorem oddPrefix_zero (J : ℕ) (x : PhaseVector J) :
    oddPrefix J 0 x = 1 := by cases J <;> rfl

private theorem oddPrefix_bounds (J k : ℕ) (x : PhaseVector J) :
    0 ≤ oddPrefix J k x ∧ oddPrefix J k x ≤ 1 := by
  induction J generalizing k with
  | zero => simp [oddPrefix]
  | succ J ih =>
      cases k with
      | zero => simp [oddPrefix]
      | succ k => rw [oddPrefix]; split <;> simp [ih]

private theorem oddPrefix_eq_ite (J k : ℕ) (hk : k ≤ J) (x : PhaseVector J) :
    oddPrefix J k x = if ∀ i : Fin J, i.val < k → phaseParity (x i) = 1 then 1 else 0 := by
  induction J generalizing k with
  | zero => simp [oddPrefix]
  | succ J ih =>
      cases k with
      | zero => simp [oddPrefix]
      | succ k =>
          have h : (∀ i : Fin (J + 1), i.val < k + 1 → phaseParity (x i) = 1) ↔
              phaseParity (x 0) = 1 ∧
                ∀ i : Fin J, i.val < k → phaseParity (Fin.tail x i) = 1 := by
            constructor
            · intro hh
              exact ⟨hh 0 (by simp), fun i hi => hh i.succ (by simpa using hi)⟩
            · rintro ⟨h0, hRest⟩ i
              refine Fin.cases ?_ (fun j => ?_) i
              · intro _; exact h0
              · intro hj; exact hRest j (by simpa using hj)
          rw [oddPrefix, ih k (by omega)]
          simp only [h]
          split <;> simp [*]

private theorem measurable_phaseOffset (α : ℝ) :
    Measurable (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) := by
  unfold phaseOffset
  exact (measurable_roundEven.comp
    ((measurable_phaseValue.comp measurable_fst).add (measurable_const.mul measurable_snd))).sub
    ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      (measurable_phaseParity.comp measurable_fst))

private theorem measurable_finalOffset (α : ℝ) (J : ℕ) :
    Measurable (fun z : PhaseVector J × ℝ => finalOffset α J z.1 z.2) := by
  induction J with
  | zero => exact measurable_snd
  | succ J ih =>
      have ht : Measurable (fun z : PhaseVector (J + 1) × ℝ => Fin.tail z.1) :=
        measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_fst)
      have hhead : Measurable (fun z : PhaseVector (J + 1) × ℝ => z.1 0) := by
        fun_prop
      have hp : Measurable (fun z : PhaseVector (J + 1) × ℝ => (z.1 0, z.2)) :=
        hhead.prodMk measurable_snd
      have ho : Measurable (fun z : PhaseVector (J + 1) × ℝ => phaseOffset α (z.1 0) z.2) := by
        change Measurable ((fun p : UnitAddCircle × ℝ => phaseOffset α p.1 p.2) ∘
          (fun z : PhaseVector (J + 1) × ℝ => (z.1 0, z.2)))
        exact (measurable_phaseOffset α).comp hp
      change Measurable ((fun p : PhaseVector J × ℝ => finalOffset α J p.1 p.2) ∘
        (fun z : PhaseVector (J + 1) × ℝ => (Fin.tail z.1, phaseOffset α (z.1 0) z.2)))
      exact ih.comp (ht.prodMk ho)

private theorem measurable_finalGap (α : ℝ) (J : ℕ) (u l : ℝ) :
    Measurable (fun x : PhaseVector J => finalGap α J x u l) :=
  ((measurable_finalOffset α J).comp (measurable_id.prodMk measurable_const)).sub
    ((measurable_finalOffset α J).comp (measurable_id.prodMk measurable_const))

private theorem measurable_oddPrefix (J k : ℕ) : Measurable (oddPrefix J k) := by
  induction J generalizing k with
  | zero => exact measurable_const
  | succ J ih =>
      cases k with
      | zero => exact measurable_const
      | succ k =>
          have ht : Measurable (Fin.tail : PhaseVector (J + 1) → PhaseVector J) :=
            measurable_pi_lambda _ (fun i => measurable_pi_apply i.succ)
          have hs : MeasurableSet {x : PhaseVector (J + 1) | phaseParity (x 0) = 1} :=
            (measurable_phaseParity.comp (measurable_pi_apply 0)) (measurableSet_singleton 1)
          exact (ih k).comp ht |>.ite hs measurable_const

private theorem phaseOffset_bound (α : ℝ) (z : UnitAddCircle) (D : ℝ) :
    |phaseOffset α z D| + 1 ≤ (|α| + 4) * (|D| + 1) := by
  have h₁ := roundingError_bounds (phaseValue z + α * D)
  have h₂ : 0 ≤ phaseValue z - (phaseParity z : ℝ) ∧
      phaseValue z - (phaseParity z : ℝ) < 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h : phaseOffset α z D = α * D + (phaseValue z - (phaseParity z : ℝ)) +
      roundingError (phaseValue z + α * D) := by unfold phaseOffset roundingError; ring
  rw [h]
  have ha := (abs_add_le (α * D + (phaseValue z - (phaseParity z : ℝ)))
    (roundingError (phaseValue z + α * D))).trans
    (add_le_add_left (abs_add_le (α * D) (phaseValue z - (phaseParity z : ℝ))) _)
  rw [abs_mul, abs_of_nonneg h₂.1, abs_of_nonneg h₁.1] at ha
  nlinarith [abs_nonneg α, abs_nonneg D, h₁.2, h₂.2]

private theorem finalOffset_bound (α : ℝ) (J : ℕ) (x : PhaseVector J) (D : ℝ) :
    |finalOffset α J x D| + 1 ≤ (|α| + 4) ^ J * (|D| + 1) := by
  induction J generalizing D with
  | zero => simp [finalOffset]
  | succ J ih =>
      rw [finalOffset, pow_succ, mul_assoc]
      exact (ih (Fin.tail x) (phaseOffset α (x 0) D)).trans
        (mul_le_mul_of_nonneg_left (phaseOffset_bound α (x 0) D) (by positivity))

private theorem finalGap_bound (α : ℝ) (J : ℕ) (x : PhaseVector J) (upper lower : ℝ) :
    |finalGap α J x upper lower| ≤ (|α| + 4) ^ J * (|upper| + |lower| + 2) := by
  unfold finalGap
  have hh := abs_sub_le (finalOffset α J x upper) 0 (finalOffset α J x lower)
  rw [sub_zero, zero_sub, abs_neg] at hh
  exact hh.trans (by nlinarith [finalOffset_bound α J x upper, finalOffset_bound α J x lower])

private theorem roundEven_sub_even (x : ℝ) (k : ℤ) :
    roundEven (x - 2 * k) = roundEven x - 2 * k := by
  have h := roundingError_add_even x (-k)
  simp only [Int.cast_neg] at h
  rw [mul_neg, ← sub_eq_add_neg] at h
  unfold roundingError at h
  linarith

private theorem phaseOffset_on_orbit {α : ℝ} (hα : 0 ≤ α) (m n : ℕ) :
    phaseOffset α ((α * m / 2 : ℝ) : UnitAddCircle) ((n : ℝ) - m) =
      (inverseParent α n : ℝ) - (ascend α m : ℝ) := by
  unfold phaseOffset
  rw [phaseValue_coe_half, phaseParity_coe_half, Int.cast_sub, Int.cast_mul]
  have he : α * (m : ℝ) - 2 * (⌊α * (m : ℝ) / 2⌋ : ℤ) + α * ((n : ℝ) - m) =
      α * n - 2 * (⌊α * (m : ℝ) / 2⌋ : ℤ) := by ring
  rw [he, roundEven_sub_even]
  unfold roundEven inverseParent ascend
  push_cast
  rw [natCast_ceil_eq_intCast_ceil (by positivity), natCast_floor_eq_intCast_floor (by positivity)]
  ring

private theorem finalOffset_on_orbit {α : ℝ} (hα : 0 ≤ α) (J m n : ℕ) :
    finalOffset α J (orbitPhases α J m) ((n : ℝ) - m) =
      ((inverseParent α)^[J] n : ℝ) - ((ascend α)^[J] m : ℝ) := by
  induction J generalizing m n with
  | zero => rfl
  | succ J ih =>
      have ht : Fin.tail (orbitPhases α (J + 1) m) = orbitPhases α J (ascend α m) := by
        funext i
        simp [Fin.tail, orbitPhases, Function.iterate_succ_apply]
      rw [finalOffset, ht]
      rw [show orbitPhases α (J + 1) m 0 = ((α * m / 2 : ℝ) : UnitAddCircle) by simp [orbitPhases]]
      rw [phaseOffset_on_orbit hα m n, ih (ascend α m) (inverseParent α n)]
      simp only [Function.iterate_succ_apply]

private theorem finalGap_on_orbit {α : ℝ} (hα : 0 ≤ α) (J m : ℕ) :
    finalGap α J (orbitPhases α J m) 1 0 =
      ((inverseParent α)^[J] (m + 1) : ℝ) - ((inverseParent α)^[J] m : ℝ) := by
  unfold finalGap
  rw [show (1 : ℝ) = ((m + 1 : ℕ) : ℝ) - (m : ℝ) by push_cast; ring,
    finalOffset_on_orbit hα, show (0 : ℝ) = (m : ℝ) - (m : ℝ) by ring,
    finalOffset_on_orbit hα]
  ring

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private noncomputable def oddGate (k : ℕ) (x : UnitAddCircle) : ℝ :=
  if k = 0 ∨ phaseParity x = 1 then 1 else 0

private theorem oddGate_nonneg (k : ℕ) (x : UnitAddCircle) : 0 ≤ oddGate k x := by
  unfold oddGate
  split <;> norm_num

private theorem oddPrefix_succ (J k : ℕ) (x : PhaseVector (J + 1)) :
    oddPrefix (J + 1) k x = oddGate k (x 0) * oddPrefix J (k - 1) (Fin.tail x) := by
  cases k with
  | zero =>
      simp only [oddPrefix, oddGate, true_or, if_true, one_mul]
      cases J <;> rfl
  | succ k =>
      by_cases h : phaseParity (x 0) = 1 <;> simp [oddPrefix, oddGate, h]

private theorem integral_phaseValue (F : ℝ → ℝ) :
    (∫ x : UnitAddCircle, F (phaseValue x)) = (1 / 2) * ∫ t in (0 : ℝ)..2, F t := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  calc
    _ = ∫ t in (0 : ℝ)..1, F (2 * t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      have ht' : t ∈ Ico (0 : ℝ) (0 + 1) := ⟨ht.1.le, by simpa using ht.2⟩
      unfold phaseValue
      change F (2 * ((AddCircle.equivIco 1 0 (t : UnitAddCircle)) : ℝ)) = F (2 * t)
      rw [AddCircle.equivIco_coe_eq ht']
    _ = _ := by
      simpa only [mul_zero, mul_one, smul_eq_mul, one_div] using
        (intervalIntegral.integral_comp_mul_left (f := F) (a := 0) (b := 1)
          (c := 2) (by norm_num))

private theorem phaseParity_eq_one {x : UnitAddCircle} :
    phaseParity x = 1 ↔ 1 ≤ phaseValue x := by
  unfold phaseParity
  have hx := (phaseValue_range x).2
  rw [Int.floor_eq_iff]
  norm_num
  intro _
  exact hx

private theorem integral_odd_phaseValue (F : ℝ → ℝ) :
    (∫ x : UnitAddCircle, oddGate 1 x * F (phaseValue x)) =
      (1 / 2) * ∫ t in (0 : ℝ)..1, F (t + 1) := by
  have hEq (x : UnitAddCircle) :
      oddGate 1 x * F (phaseValue x) = (Ici (1 : ℝ)).indicator F (phaseValue x) := by
    by_cases h : 1 ≤ phaseValue x <;> simp [oddGate, phaseParity_eq_one, h]
  simp_rw [hEq]
  rw [integral_phaseValue, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have hI : Ici (1 : ℝ) ∩ Ioc 0 2 = Icc 1 2 := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂.2⟩
    · exact ⟨h₁, by linarith, h₂⟩
  rw [hI, integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_comp_add_right, zero_add, show (1 : ℝ) + 1 = 2 by norm_num,
    intervalIntegral.integral_of_le (by norm_num)]

private theorem integral_oddGate : (∫ x : UnitAddCircle, oddGate 1 x) = 1 / 2 := by
  simpa [intervalIntegral.integral_const] using integral_odd_phaseValue (fun _ => (1 : ℝ))

private theorem integrable_oddGate : Integrable (oddGate 1) := by
  refine Integrable.of_bound ?_ 1 ?_
  · have h : Measurable (oddGate 1) := by
      unfold oddGate
      simp only [one_ne_zero, false_or]
      exact measurable_const.ite (measurable_phaseParity (measurableSet_singleton 1))
        measurable_const
    exact h.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by unfold oddGate; split <;> norm_num

private noncomputable def gapMean (α : ℝ) (J k : ℕ) (u l : ℝ) : ℝ :=
  ∫ x : PhaseVector J, finalGap α J x u l * oddPrefix J k x

private theorem gapMean_nonneg {α : ℝ} (hα : 0 ≤ α) (J k : ℕ) {u l : ℝ} (hlu : l ≤ u) :
    0 ≤ gapMean α J k u l := by
  unfold gapMean
  exact integral_nonneg fun x => mul_nonneg (finalGap_nonneg hα J x hlu) (oddPrefix_bounds J k x).1

private theorem integrable_weightedGap (α : ℝ) (J k : ℕ) (u l : ℝ) :
    Integrable (fun x : PhaseVector J => finalGap α J x u l * oddPrefix J k x) := by
  apply Integrable.of_bound
    ((measurable_finalGap α J u l).mul (measurable_oddPrefix J k)).aestronglyMeasurable
    ((|α| + 4) ^ J * (|u| + |l| + 2))
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖finalGap α J x u l * oddPrefix J k x‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (oddPrefix_bounds J k x).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (oddPrefix_bounds J k x).2).trans
    (finalGap_bound α J x u l)

private theorem gapMean_step_aux (α : ℝ) (J k : ℕ) (u l : ℝ) :
    Integrable (fun x : UnitAddCircle =>
      oddGate k x * gapMean α J (k - 1) (phaseOffset α x u) (phaseOffset α x l)) ∧
    gapMean α (J + 1) k u l =
      ∫ x : UnitAddCircle,
        oddGate k x * gapMean α J (k - 1) (phaseOffset α x u) (phaseOffset α x l) := by
  let f (x : PhaseVector (J + 1)) := finalGap α (J + 1) x u l * oddPrefix (J + 1) k x
  let es := splitPhases J
  have hes := (measurePreserving_splitPhases J).symm
  have hf : Integrable (fun z : UnitAddCircle × PhaseVector J => f (es.symm z))
      (volume.prod volume) := hes.integrable_comp_of_integrable (integrable_weightedGap α (J + 1) k u l)
  have hEq (z : UnitAddCircle × PhaseVector J) :
      f (es.symm z) =
        oddGate k z.1 *
          (finalGap α J z.2 (phaseOffset α z.1 u) (phaseOffset α z.1 l) *
            oddPrefix J (k - 1) z.2) := by
    change (_ * _) = _
    dsimp only [es, f]
    rw [splitPhases_symm_apply, oddPrefix_succ]
    simp only [finalGap, finalOffset, Fin.cons_zero, Fin.tail_cons]
    ring
  refine ⟨?_, ?_⟩
  · have hInt := hf.integral_prod_left
    simpa only [hEq, integral_const_mul, gapMean] using hInt
  · change (∫ z, f z) = _
    rw [← hes.integral_comp' f, integral_prod _ hf]
    simp only [hEq, integral_const_mul, gapMean]

private theorem gapMean_succ (α : ℝ) (J k : ℕ) (u l : ℝ) :
    gapMean α (J + 1) k u l =
      ∫ x : UnitAddCircle,
        oddGate k x * gapMean α J (k - 1) (phaseOffset α x u) (phaseOffset α x l) :=
  (gapMean_step_aux α J k u l).2

private theorem gapMean_zero (α : ℝ) (k : ℕ) (u l : ℝ) :
    gapMean α 0 k u l = u - l := by
  simp [gapMean, finalGap, finalOffset, oddPrefix]

private theorem phaseOffset_sub (α : ℝ) (x : UnitAddCircle) (u l : ℝ) :
    phaseOffset α x u - phaseOffset α x l = roundedGap α u l (phaseValue x) := by
  unfold phaseOffset roundedGap
  ring

private theorem gapMean_unconstrained (α : ℝ) (J : ℕ) (u l : ℝ) :
    gapMean α J 0 u l = α ^ J * (u - l) := by
  induction J generalizing u l with
  | zero => simp [gapMean_zero]
  | succ J ih =>
      rw [gapMean_succ]
      simp_rw [oddGate, true_or, if_true, one_mul, Nat.zero_sub, ih, phaseOffset_sub,
        integral_const_mul, integral_phaseValue, integral_roundedGap_full, pow_succ]
      ring

private theorem gapMean_initial (α : ℝ) (J k : ℕ) (u l : ℝ) :
    gapMean α (J + k) k u l = α ^ J * gapMean α k k u l := by
  induction k generalizing u l with
  | zero => simp [gapMean_unconstrained]
  | succ k ih =>
      rw [Nat.add_succ, gapMean_succ, gapMean_succ]
      simp_rw [Nat.succ_sub_one, ih]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring

private theorem gapMean_one_odd (α u l : ℝ) :
    gapMean α 1 1 u l = (1 / 2) * ∫ t in (0 : ℝ)..1, roundedGap α u l (t + 1) := by
  rw [gapMean_succ α 0 1 u l]
  simp only [gapMean_zero, phaseOffset_sub, integral_odd_phaseValue]

private theorem gapMean_one_odd_bounds (α u l : ℝ) :
    (α / 2) * (u - l) - 1 / 2 ≤ gapMean α 1 1 u l ∧
      gapMean α 1 1 u l ≤ (α / 2) * (u - l) + 1 / 2 := by
  rw [gapMean_one_odd]
  have hb := integral_roundedGap_odd_bounds α u l
  constructor <;> linarith

private theorem oddWidth_integrable (α u l : ℝ) :
    Integrable (fun x : UnitAddCircle => oddGate 1 x * (phaseOffset α x u - phaseOffset α x l)) := by
  simpa only [gapMean_zero] using (gapMean_step_aux α 0 1 u l).1

private theorem gapMean_odd_step_lower (α : ℝ) (j : ℕ) {a b : ℝ}
    (h : ∀ u l : ℝ, a * (u - l) - b ≤ gapMean α j j u l) (u l : ℝ) :
    a * gapMean α 1 1 u l - b / 2 ≤ gapMean α (j + 1) (j + 1) u l := by
  let G (x : UnitAddCircle) := oddGate 1 x * (phaseOffset α x u - phaseOffset α x l)
  have hG : Integrable G := oddWidth_integrable α u l
  have hI : Integrable (fun x : UnitAddCircle => a * G x - b * oddGate 1 x) :=
    (hG.const_mul a).sub (integrable_oddGate.const_mul b)
  have hR := (gapMean_step_aux α j (j + 1) u l).1
  have hF : oddGate (j + 1) = oddGate 1 := by funext x; simp [oddGate]
  rw [gapMean_succ α j (j + 1) u l]
  calc
    _ = ∫ x : UnitAddCircle, a * G x - b * oddGate 1 x := by
      rw [integral_sub (hG.const_mul a) (integrable_oddGate.const_mul b),
        integral_const_mul, integral_const_mul, integral_oddGate, gapMean_succ α 0 1]
      simp [G, gapMean_zero]
      ring
    _ ≤ _ := by
      apply integral_mono hI hR
      intro x
      rw [hF, Nat.succ_sub_one]
      calc
        _ = oddGate 1 x * (a * (phaseOffset α x u - phaseOffset α x l) - b) := by dsimp [G]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h _ _) (oddGate_nonneg 1 x)

private theorem gapMean_odd_step_upper (α : ℝ) (j : ℕ) {a b : ℝ}
    (h : ∀ u l : ℝ, gapMean α j j u l ≤ a * (u - l) + b) (u l : ℝ) :
    gapMean α (j + 1) (j + 1) u l ≤ a * gapMean α 1 1 u l + b / 2 := by
  let G (x : UnitAddCircle) := oddGate 1 x * (phaseOffset α x u - phaseOffset α x l)
  have hG : Integrable G := oddWidth_integrable α u l
  have hI : Integrable (fun x : UnitAddCircle => a * G x + b * oddGate 1 x) :=
    (hG.const_mul a).add (integrable_oddGate.const_mul b)
  have hL := (gapMean_step_aux α j (j + 1) u l).1
  have hF : oddGate (j + 1) = oddGate 1 := by funext x; simp [oddGate]
  rw [gapMean_succ α j (j + 1) u l]
  calc
    _ ≤ ∫ x : UnitAddCircle, a * G x + b * oddGate 1 x := by
      apply integral_mono hL hI
      intro x
      rw [hF, Nat.succ_sub_one]
      calc
        _ ≤ oddGate 1 x * (a * (phaseOffset α x u - phaseOffset α x l) + b) :=
          mul_le_mul_of_nonneg_left (h _ _) (oddGate_nonneg 1 x)
        _ = a * G x + b * oddGate 1 x := by dsimp [G]; ring
    _ = a * gapMean α 1 1 u l + b / 2 := by
      rw [integral_add (hG.const_mul a) (integrable_oddGate.const_mul b),
        integral_const_mul, integral_const_mul, integral_oddGate, gapMean_succ α 0 1]
      simp [G, gapMean_zero]
      ring

private theorem unitCircle_nullSingleton :
    NullSingletonClass (volume : Measure UnitAddCircle) := by
  constructor
  intro z
  have hm := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [zero_add] at hm
  rw [← hm, Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton z),
    Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton z))]
  have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' {z} ∩ Ioc 0 1 ⊆
      {((AddCircle.equivIoc (1 : ℝ) 0 z) : ℝ)} := by
    rintro t ⟨ht, ht'⟩
    change (t : UnitAddCircle) = z at ht
    have ht'' : t ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using ht'
    have this := AddCircle.equivIoc_coe_eq ht''
    rw [ht] at this
    exact (congrArg Subtype.val this).symm
  exact measure_mono_null hsub (measure_singleton _)

local instance : NullSingletonClass (volume : Measure UnitAddCircle) :=
  unitCircle_nullSingleton

private theorem phaseValue_injective : Injective phaseValue := by
  intro x y h
  have he : ((AddCircle.equivIco (1 : ℝ) 0 x) : ℝ) =
      ((AddCircle.equivIco (1 : ℝ) 0 y) : ℝ) := by
    unfold phaseValue at h
    linarith
  exact (AddCircle.equivIco 1 0).injective (Subtype.ext he)

private theorem continuousAt_phaseValue {z : UnitAddCircle} (hz : z ≠ 0) :
    ContinuousAt phaseValue z := by
  have he := AddCircle.continuousAt_equivIco (1 : ℝ) 0
    (by simpa only [AddCircle.coe_zero] using hz)
  exact continuousAt_const.mul (continuous_subtype_val.continuousAt.comp he)

private def PhaseGood (x : UnitAddCircle) : Prop :=
  x ≠ 0 ∧ phaseValue x ∉ Set.range (fun k : ℤ => (k : ℝ))

private theorem measurableSet_phaseGood : MeasurableSet {x | PhaseGood x} := by
  have hZ := (Set.countable_range (fun k : ℤ => (k : ℝ))).measurableSet
  exact (measurableSet_singleton 0).compl.inter (measurable_phaseValue hZ).compl

private theorem ae_affine_phase_not_int (d s : ℝ) (hs : s ≠ 0) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      (phaseValue x + d) / s ∉ Set.range (fun k : ℤ => (k : ℝ)) := by
  have hInj : Injective (fun x : UnitAddCircle => (phaseValue x + d) / s) := by
    intro x y h
    exact phaseValue_injective (by
      have he := congrArg (fun v : ℝ => v * s) h
      simp only [div_mul_cancel₀ _ hs] at he
      linarith)
  exact ((Set.countable_range _).preimage hInj).ae_notMem volume

private theorem ae_phaseGood :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), PhaseGood x := by
  filter_upwards [(volume : Measure UnitAddCircle).ae_ne 0,
    ae_affine_phase_not_int 0 1 one_ne_zero] with x hx hy
  exact ⟨hx, by simpa using hy⟩

private theorem ae_coordinates_good (J : ℕ) :
    ∀ᵐ z ∂(volume : Measure (PhaseVector J)), ∀ i, PhaseGood (z i) := by
  apply ae_all_iff.2
  intro i
  exact (measurePreserving_eval
    (fun _ : Fin J => (volume : Measure UnitAddCircle)) i).quasiMeasurePreserving.ae ae_phaseGood

private theorem eventually_floor_constant {x : ℝ}
    (h : x ∉ Set.range (fun k : ℤ => (k : ℝ))) :
    (Int.floor : ℝ → ℤ) =ᶠ[𝓝 x] (fun _ => ⌊x⌋) := by
  have hx : (⌊x⌋ : ℝ) < x := (Int.floor_le x).lt_of_ne (fun he => h ⟨⌊x⌋, he⟩)
  filter_upwards [Ico_mem_nhds hx (Int.lt_floor_add_one x)] with y hy
  exact Int.floor_eq_on_Ico _ _ hy

private theorem eventually_ceil_constant {x : ℝ}
    (h : x ∉ Set.range (fun k : ℤ => (k : ℝ))) :
    (Int.ceil : ℝ → ℤ) =ᶠ[𝓝 x] (fun _ => ⌈x⌉) := by
  have hx : x < (⌈x⌉ : ℝ) := (Int.le_ceil x).lt_of_ne (fun he => h ⟨⌈x⌉, he.symm⟩)
  have hl : (⌈x⌉ : ℝ) - 1 < x := by linarith [Int.ceil_lt_add_one x]
  filter_upwards [Ioc_mem_nhds hl hx] with y hy
  exact Int.ceil_eq_on_Ioc _ _ hy

private theorem eventually_phaseParity_constant {z : UnitAddCircle} (hz : PhaseGood z) :
    phaseParity =ᶠ[𝓝 z] (fun _ => phaseParity z) :=
  (eventually_floor_constant hz.2).comp_tendsto (continuousAt_phaseValue hz.1)

private theorem continuousAt_phaseFraction {z : UnitAddCircle} (hz : PhaseGood z) :
    ContinuousAt phaseFraction z := by
  have hn : phaseValue z ≠ (⌊phaseValue z⌋ : ℝ) :=
    fun h => hz.2 ⟨⌊phaseValue z⌋, h.symm⟩
  exact (continuousAt_fract hn).comp (continuousAt_phaseValue hz.1)

private theorem continuousAt_tail {J : ℕ} (z : PhaseVector (J + 1)) :
    ContinuousAt (Fin.tail : PhaseVector (J + 1) → PhaseVector J) z :=
  continuousAt_pi.2 (fun i => (continuous_apply i.succ).continuousAt)

private theorem continuousAt_develop_of_good (α : ℝ) (J : ℕ) (δ : ℝ) (z : PhaseVector J)
    (h : ∀ i, PhaseGood (develop α J δ z i)) :
    ContinuousAt (fun w : ℝ × PhaseVector J => develop α J w.1 w.2) (δ, z) := by
  induction J generalizing δ with
  | zero => exact continuous_snd.continuousAt
  | succ J ih =>
      let y (w : ℝ × PhaseVector (J + 1)) :=
        w.2 0 + ((α * w.1 / 2 : ℝ) : UnitAddCircle)
      let δ' (w : ℝ × PhaseVector (J + 1)) := α * w.1 - phaseFraction (y w)
      have hy : ContinuousAt y (δ, z) :=
        ((continuous_apply 0).continuousAt.comp continuousAt_snd).add
          ((AddCircle.continuous_mk' 1).continuousAt.comp
            ((continuousAt_const.mul continuousAt_fst).div_const 2))
      have hyGood : PhaseGood (y (δ, z)) := by simpa only [develop, Fin.cons_zero, y] using h 0
      have hδ' : ContinuousAt δ' (δ, z) :=
        (continuousAt_const.mul continuousAt_fst).sub
          ((continuousAt_phaseFraction hyGood).comp hy)
      have hTail : ContinuousAt (fun w : ℝ × PhaseVector (J + 1) => Fin.tail w.2) (δ, z) := by
        change ContinuousAt ((Fin.tail : PhaseVector (J + 1) → PhaseVector J) ∘ Prod.snd) (δ, z)
        exact (continuousAt_tail z).comp continuousAt_snd
      have hGoodTail (i : Fin J) :
          PhaseGood (develop α J (δ' (δ, z)) (Fin.tail z) i) := by
        simpa only [δ', y, develop, Fin.cons_succ] using h i.succ
      have hRec : ContinuousAt (fun w : ℝ × PhaseVector (J + 1) =>
          develop α J (δ' w) (Fin.tail w.2)) (δ, z) :=
        ContinuousAt.comp' (f := fun w => (δ' w, Fin.tail w.2))
          (ih (δ' (δ, z)) (Fin.tail z) hGoodTail) (hδ'.prodMk hTail)
      apply continuousAt_pi.2
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [develop, Fin.cons_zero, y] using hy
      · simpa only [develop, Fin.cons_succ, Function.comp_def, δ', y] using
          (ContinuousAt.comp' (g := fun v : PhaseVector J => v j)
            (continuous_apply j).continuousAt hRec)

private theorem ae_continuousAt_develop (α : ℝ) (J : ℕ) (δ : ℝ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (develop α J δ) x := by
  have hMeas : MeasurableSet {z : PhaseVector J | ∀ i, PhaseGood (z i)} := by
    rw [show {z : PhaseVector J | ∀ i, PhaseGood (z i)} =
      ⋂ i : Fin J, {z : PhaseVector J | PhaseGood (z i)} by ext z; simp]
    apply MeasurableSet.iInter
    intro i
    change MeasurableSet ((fun z : PhaseVector J => z i) ⁻¹' {x : UnitAddCircle | PhaseGood x})
    exact measurable_pi_apply i measurableSet_phaseGood
  have hmp := measurePreserving_develop α J δ
  have hGood := ae_coordinates_good J
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hMeas] at hGood
  filter_upwards [hGood] with x hx
  exact (continuousAt_develop_of_good α J δ x hx).comp (continuousAt_const.prodMk continuousAt_id)

private theorem ae_continuousAt_oddPrefix (J k : ℕ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (oddPrefix J k) x := by
  have hh (x : PhaseVector J) (h : ∀ i, PhaseGood (x i)) :
      oddPrefix J k =ᶠ[𝓝 x] (fun _ => oddPrefix J k x) := by
    induction J generalizing k with
    | zero => exact Filter.Eventually.of_forall fun _ => rfl
    | succ J ih =>
        cases k with
        | zero => exact Filter.Eventually.of_forall fun _ => rfl
        | succ k =>
            have h₁ := (eventually_phaseParity_constant (h 0)).comp_tendsto
              ((continuous_apply 0).continuousAt (x := x))
            have h₂ := (ih k (Fin.tail x) (fun i => h i.succ)).comp_tendsto (continuousAt_tail x)
            filter_upwards [h₁, h₂] with y hy hy'
            simp only [Function.comp_apply] at hy hy'
            simp only [oddPrefix, hy, hy']
  exact (ae_coordinates_good J).mono fun x hx => (hh x hx).continuousAt

private theorem continuousAt_phaseOffset {α D : ℝ} {x : UnitAddCircle}
    (hx : PhaseGood x)
    (hceil : (phaseValue x + α * D) / 2 ∉ Set.range (fun k : ℤ => (k : ℝ))) :
    ContinuousAt (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) (x, D) := by
  have hLeft : ContinuousAt (fun z : UnitAddCircle × ℝ => phaseValue z.1) (x, D) :=
    ContinuousAt.comp' (f := (Prod.fst : UnitAddCircle × ℝ → UnitAddCircle))
      (continuousAt_phaseValue hx.1) continuousAt_fst
  have hRight : ContinuousAt (fun z : UnitAddCircle × ℝ => α * z.2) (x, D) :=
    continuousAt_const.mul continuousAt_snd
  have hInput : ContinuousAt
      (fun z : UnitAddCircle × ℝ => (phaseValue z.1 + α * z.2) / 2) (x, D) :=
    (hLeft.add hRight).div_const (2 : ℝ)
  have hC := (eventually_ceil_constant hceil).comp_tendsto hInput
  have hP := (eventually_phaseParity_constant hx).comp_tendsto
    (continuousAt_fst : ContinuousAt Prod.fst (x, D))
  have hloc : (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) =ᶠ[𝓝 (x, D)]
      (fun _ => phaseOffset α x D) := by
    filter_upwards [hC, hP] with y hy hy'
    simp only [Function.comp_apply] at hy hy'
    simp only [phaseOffset, roundEven, hy, hy']
  exact hloc.continuousAt

private theorem ae_continuousAt_phaseOffset (α D : ℝ) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      ContinuousAt (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) (x, D) := by
  filter_upwards [ae_phaseGood, ae_affine_phase_not_int (α * D) 2 (by norm_num)] with x hx hy
  exact continuousAt_phaseOffset hx hy

private theorem ae_continuousAt_finalOffset_pair (α : ℝ) (J : ℕ) (D : ℝ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)),
      ContinuousAt (fun z : PhaseVector J × ℝ => finalOffset α J z.1 z.2) (x, D) := by
  induction J generalizing D with
  | zero => exact Filter.Eventually.of_forall fun x => continuous_snd.continuousAt
  | succ J ih =>
      let F (z : PhaseVector J × ℝ) := finalOffset α J z.1 z.2
      let d (x : UnitAddCircle) := phaseOffset α x D
      have hpair : Measurable (fun x : UnitAddCircle => (x, D)) :=
        measurable_id.prodMk measurable_const
      have hd : Measurable d := by
        change Measurable ((fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) ∘
          (fun x : UnitAddCircle => (x, D)))
        exact (measurable_phaseOffset α).comp hpair
      let P (p : UnitAddCircle × PhaseVector J) : PhaseVector J × ℝ := (p.2, d p.1)
      have hds : Measurable (fun p : UnitAddCircle × PhaseVector J => d p.1) :=
        hd.comp (measurable_fst : Measurable (Prod.fst : UnitAddCircle × PhaseVector J → UnitAddCircle))
      have hP : Measurable P := measurable_snd.prodMk hds
      have hMeas : MeasurableSet {p : UnitAddCircle × PhaseVector J |
          ContinuousAt F (p.2, d p.1)} := by
        change MeasurableSet (P ⁻¹' {z | ContinuousAt F z})
        exact hP (measurableSet_of_continuousAt F)
      have hProd : ∀ᵐ p ∂((volume : Measure UnitAddCircle).prod
          (volume : Measure (PhaseVector J))), ContinuousAt F (p.2, d p.1) :=
        (Measure.ae_prod_iff_ae_ae hMeas).2 (Filter.Eventually.of_forall fun x => ih (d x))
      have hs := measurePreserving_splitPhases J
      have hTail : ∀ᵐ x ∂(volume : Measure (PhaseVector (J + 1))),
          ContinuousAt F (Fin.tail x, d (x 0)) := by
        simpa only [splitPhases_apply] using hs.quasiMeasurePreserving.ae hProd
      have hHead := (measurePreserving_eval
        (fun _ : Fin (J + 1) => (volume : Measure UnitAddCircle)) 0).quasiMeasurePreserving.ae
        (ae_continuousAt_phaseOffset α D)
      filter_upwards [hTail, hHead] with x ht h₀
      have hc₁ : ContinuousAt (fun z : PhaseVector (J + 1) × ℝ => Fin.tail z.1) (x, D) :=
        ContinuousAt.comp' (f := Prod.fst) (continuousAt_tail x) continuousAt_fst
      have hEval : Continuous (fun v : PhaseVector (J + 1) => v 0) := continuous_apply 0
      have hcHead : ContinuousAt (fun z : PhaseVector (J + 1) × ℝ => z.1 0) (x, D) :=
        (hEval.comp continuous_fst).continuousAt
      have h₀' : ContinuousAt (fun z : UnitAddCircle × ℝ => phaseOffset α z.1 z.2) (x 0, D) := h₀
      have hc₂ : ContinuousAt (fun z : PhaseVector (J + 1) × ℝ => phaseOffset α (z.1 0) z.2) (x, D) :=
        ContinuousAt.comp₂ h₀' hcHead continuousAt_snd
      have ht' : ContinuousAt F (Fin.tail x, phaseOffset α (x 0) D) := ht
      have hcomp := ContinuousAt.comp₂ (f := F) ht' hc₁ hc₂
      simpa only [F, finalOffset] using hcomp

private theorem ae_continuousAt_finalGap (α : ℝ) (J : ℕ) (u l : ℝ) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (fun z => finalGap α J z u l) x := by
  filter_upwards [ae_continuousAt_finalOffset_pair α J u,
    ae_continuousAt_finalOffset_pair α J l] with x hu hl
  have huPair : ContinuousAt (fun z : PhaseVector J => (z, u)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hlPair : ContinuousAt (fun z : PhaseVector J => (z, l)) x :=
    continuousAt_id.prodMk continuousAt_const
  exact (ContinuousAt.comp' (f := fun z : PhaseVector J => (z, u)) hu huPair).sub
    (ContinuousAt.comp' (f := fun z : PhaseVector J => (z, l)) hl hlPair)

end OMA.R_oeis_a073330_R3_Aux

end PhaseModel

section Equidistribution

open MeasureTheory Filter Function Topology Finset UnitAddTorus
open scoped BigOperators

namespace OMA.R_oeis_a073330_R3_Aux

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

-- ============================================================================
-- Section 5: Generalized truncated observable and π-equidistribution for all K
-- ============================================================================

private theorem rawPhases_on_parity_pi (J n : ℕ) (r : ℝ) :
    rawPhases Real.pi J (2 * (n : ℝ) + r) =
      orbit (piRotation J) (rawPhases Real.pi J r) n := by
  funext i
  change ((Real.pi ^ (i.val + 1) * (2 * (n : ℝ) + r) / 2 : ℝ) : UnitAddCircle) =
    ((Real.pi ^ (i.val + 1) * r / 2 : ℝ) : UnitAddCircle) +
      n • ((Real.pi ^ (i.val + 1) : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add]
  congr 1
  rw [nsmul_eq_mul]
  ring

private theorem raw_parity_class_mean_pi (J : ℕ) (r : ℝ) (s : Finset ℝ) {f : PhaseVector J → ℝ}
    (hf : Measurable f) (hrange : ∀ x, f x ∈ s)
    (hcontinuous : ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt f x) :
    Tendsto (discreteMean (fun n => f (rawPhases Real.pi J (2 * (n : ℝ) + r))))
      atTop (𝓝 (∫ x, f x)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := finite_range_ae_continuous_mean piRotation_nonresonant
    (rawPhases Real.pi J r) s hf hrange hcontinuous
  simpa only [discreteMean, rawPhases_on_parity_pi] using h

private theorem raw_weighted_mean_pi (J : ℕ) (F : ℕ → ℝ) {f₀ f₁ : PhaseVector J → ℝ}
    (s₀ s₁ : Finset ℝ) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hvals₀ : ∀ x, f₀ x ∈ s₀) (hvals₁ : ∀ x, f₁ x ∈ s₁)
    (hc₀ : ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt f₀ x)
    (hc₁ : ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt f₁ x)
    (h₀ : ∀ n : ℕ, 1 ≤ n → F (2 * n) = f₀ (rawPhases Real.pi J (2 * (n : ℝ))))
    (h₁ : ∀ n : ℕ, 1 ≤ n → F (2 * n + 1) = f₁ (rawPhases Real.pi J (2 * (n : ℝ) + 1))) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, F n) / (N : ℝ)) atTop
      (𝓝 (((∫ x, f₀ x) + (∫ x, f₁ x)) / 2)) := by
  apply positive_mean_of_discrete
  apply mean_from_parities
  · refine discreteMean_congr_eventually ?_ (raw_parity_class_mean_pi J 0 s₀ hf₀ hvals₀ hc₀)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simpa only [add_zero] using h₀ n hn
  · refine discreteMean_congr_eventually ?_ (raw_parity_class_mean_pi J 1 s₁ hf₁ hvals₁ hc₁)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact h₁ n hn

private noncomputable def modelCostK (K J : ℕ) (startOdd : Bool) (x : PhaseVector J) : ℝ :=
  if startOdd then 1 + 2 * (∑ k ∈ range K, oddPrefix J k x) else 1

private noncomputable def observableK (α : ℝ) (K J : ℕ) (startOdd : Bool) (x : PhaseVector J) : ℝ :=
  finalGap α J x 1 0 * modelCostK K J startOdd x / α ^ J

private noncomputable def rawObservableK (α : ℝ) (K J : ℕ) (startOdd : Bool)
    (x : PhaseVector J) : ℝ :=
  observableK α K J startOdd (develop α J 0 x)

private noncomputable def weightedMeanK (K : ℕ) : ℝ :=
  1 + ∑ k ∈ range K, gapMean Real.pi k k 1 0 / Real.pi ^ k

private theorem batchCostK_eq_modelCostK {K J n : ℕ} (hKJ : K ≤ J) (hn : 2 ≤ n) :
    (batchCostK K n : ℝ) = modelCostK K J (decide (Odd n)) (orbitPhases Real.pi J n) := by
  classical
  have hα : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  rw [batchCostK, if_neg (not_lt_of_ge hn)]
  push_cast
  have hc :
      (((range K).filter (fun j => ∀ i ≤ j, Odd ((ascend Real.pi)^[i] n))).card : ℝ) =
        ∑ k ∈ range K, if ∀ i ≤ k, Odd ((ascend Real.pi)^[i] n) then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  rw [hc]
  by_cases ho : Odd n
  · simp only [modelCostK, ho, decide_true, if_true]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    have hkJ : k ≤ J := by have hh := mem_range.mp hk; omega
    rw [oddPrefix_eq_ite J k hkJ]
    have hPred : (∀ i ≤ k, Odd ((ascend Real.pi)^[i] n)) ↔
        ∀ i : Fin J, i.val < k → phaseParity (orbitPhases Real.pi J n i) = 1 := by
      constructor
      · intro hh i hi
        exact (phaseParity_orbit_iff hα J n i).2 (hh (i.val + 1) (by omega))
      · intro hh i hi
        cases i with
        | zero => exact ho
        | succ i =>
            let j : Fin J := ⟨i, by omega⟩
            exact (phaseParity_orbit_iff hα J n j).1 (hh j (by dsimp [j]; omega))
    simp only [hPred]
  · have he : ∀ k : ℕ, ¬ (∀ i ≤ k, Odd ((ascend Real.pi)^[i] n)) :=
      fun k h => ho (h 0 (Nat.zero_le k))
    simp [modelCostK, ho, he]

private theorem rawObservableK_at_nat {K J n : ℕ} (hKJ : K ≤ J) (hn : 2 ≤ n) :
    rawObservableK Real.pi K J (decide (Odd n)) (rawPhases Real.pi J n) =
      (((inverseParent Real.pi)^[J] (n + 1) : ℝ) - ((inverseParent Real.pi)^[J] n : ℝ)) *
        (batchCostK K n : ℝ) / Real.pi ^ J := by
  have hd := develop_on_rawPhases Real.pi_pos.le J n (n : ℝ)
  rw [sub_self] at hd
  unfold rawObservableK observableK
  rw [hd, finalGap_on_orbit Real.pi_pos.le, ← batchCostK_eq_modelCostK hKJ hn]

private theorem modelCostK_bounds (K J : ℕ) (startOdd : Bool) (x : PhaseVector J) :
    0 ≤ modelCostK K J startOdd x ∧ modelCostK K J startOdd x ≤ 1 + 2 * (K : ℝ) := by
  cases startOdd with
  | false =>
      simp only [modelCostK, Bool.false_eq_true, if_false]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) K]
  | true =>
      have hlo : 0 ≤ ∑ k ∈ range K, oddPrefix J k x :=
        sum_nonneg fun k _ => (oddPrefix_bounds J k x).1
      have hhi : (∑ k ∈ range K, oddPrefix J k x) ≤ (K : ℝ) := by
        calc
          _ ≤ ∑ _k ∈ range K, (1 : ℝ) := sum_le_sum fun k _ => (oddPrefix_bounds J k x).2
          _ = (K : ℝ) := by simp
      simp only [modelCostK, if_true]
      constructor <;> linarith

private theorem phaseOffset_int (α : ℝ) (x : UnitAddCircle) (d : ℝ) :
    ∃ k : ℤ, (k : ℝ) = phaseOffset α x d := by
  refine ⟨2 * ⌈(phaseValue x + α * d) / 2⌉ - phaseParity x, ?_⟩
  push_cast
  rfl

private theorem finalOffset_int (α : ℝ) (J : ℕ) (x : PhaseVector J) {d : ℝ}
    (hd : ∃ k : ℤ, (k : ℝ) = d) :
    ∃ k : ℤ, (k : ℝ) = finalOffset α J x d := by
  induction J generalizing d with
  | zero => exact hd
  | succ J ih => exact ih (Fin.tail x) (phaseOffset_int α (x 0) d)

private theorem finalGap_int (α : ℝ) (J : ℕ) (x : PhaseVector J) :
    ∃ k : ℤ, (k : ℝ) = finalGap α J x 1 0 := by
  obtain ⟨u, hu⟩ := finalOffset_int α J x (d := 1) ⟨1, by norm_num⟩
  obtain ⟨l, hl⟩ := finalOffset_int α J x (d := 0) ⟨0, by norm_num⟩
  exact ⟨u - l, by simp only [Int.cast_sub, hu, hl, finalGap]⟩

private theorem modelCostK_int {K J : ℕ} (hKJ : K ≤ J) (startOdd : Bool) (x : PhaseVector J) :
    ∃ k : ℤ, (k : ℝ) = modelCostK K J startOdd x := by
  cases startOdd with
  | false => exact ⟨1, by norm_num [modelCostK]⟩
  | true =>
      refine ⟨1 + 2 * (∑ k ∈ range K, ⌊oddPrefix J k x⌋), ?_⟩
      push_cast
      simp only [modelCostK, if_true]
      congr 2
      refine sum_congr rfl fun k hk => ?_
      have hkJ : k ≤ J := by have := mem_range.mp hk; omega
      rw [oddPrefix_eq_ite J k hkJ]
      split <;> simp

private noncomputable def observableRangeK (α : ℝ) (K J : ℕ) : Finset ℝ :=
  let b := ⌈3 * (1 + 2 * (K : ℝ)) * (|α| + 4) ^ J⌉₊
  ((Icc (-(b : ℤ)) (b : ℤ)).image (fun k : ℤ => (k : ℝ) / α ^ J))

private theorem observableK_in_range {K J : ℕ} (hKJ : K ≤ J) (α : ℝ)
    (startOdd : Bool) (x : PhaseVector J) :
    observableK α K J startOdd x ∈ observableRangeK α K J := by
  let b := ⌈3 * (1 + 2 * (K : ℝ)) * (|α| + 4) ^ J⌉₊
  obtain ⟨u, hu⟩ := finalGap_int α J x
  obtain ⟨v, hv⟩ := modelCostK_int hKJ startOdd x
  have hB := finalGap_bound α J x 1 0
  norm_num at hB
  have hm := modelCostK_bounds K J startOdd x
  have hAbs : |((u * v : ℤ) : ℝ)| ≤ (b : ℝ) := by
    calc
      _ = |finalGap α J x 1 0| * modelCostK K J startOdd x := by
        rw [Int.cast_mul, hu, hv, abs_mul, abs_of_nonneg hm.1]
      _ ≤ ((|α| + 4) ^ J * 3) * (1 + 2 * (K : ℝ)) := mul_le_mul hB hm.2 hm.1 (by positivity)
      _ = 3 * (1 + 2 * (K : ℝ)) * (|α| + 4) ^ J := by ring
      _ ≤ _ := Nat.le_ceil _
  change observableK α K J startOdd x ∈ (Icc (-(b : ℤ)) (b : ℤ)).image _
  refine mem_image.mpr ⟨u * v, ?_, ?_⟩
  · have hk := abs_le.mp hAbs
    exact mem_Icc.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  · unfold observableK
    rw [Int.cast_mul, hu, hv]

private theorem measurable_observableK (α : ℝ) (K J : ℕ) (b : Bool) :
    Measurable (observableK α K J b) := by
  have hc : Measurable (modelCostK K J b) := by
    cases b with
    | false => exact measurable_const
    | true =>
        exact measurable_const.add
          (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => measurable_oddPrefix J k))
  exact ((measurable_finalGap α J 1 0).mul hc).div_const _

private theorem measurable_rawObservableK (α : ℝ) (K J : ℕ) (b : Bool) :
    Measurable (rawObservableK α K J b) :=
  (measurable_observableK α K J b).comp
    ((measurable_develop α J).comp (measurable_const.prodMk measurable_id))

private theorem integral_observableK_even {α : ℝ} (hα : α ≠ 0) (K J : ℕ) :
    (∫ x, observableK α K J false x) = 1 := by
  unfold observableK
  rw [integral_div]
  have h := gapMean_unconstrained α J 1 0
  unfold gapMean at h
  simp only [oddPrefix_zero, mul_one, sub_zero] at h
  simp only [modelCostK, Bool.false_eq_true, if_false, mul_one, h, div_self (pow_ne_zero J hα)]

private theorem integral_observableK_odd_pi {K J : ℕ} (hKJ : K ≤ J) :
    (∫ x, observableK Real.pi K J true x) = 2 * weightedMeanK K - 1 := by
  let α := Real.pi
  have hα : α ≠ 0 := Real.pi_ne_zero
  let G := fun x : PhaseVector J => finalGap α J x 1 0
  let F := fun k (x : PhaseVector J) => 2 * (G x * oddPrefix J k x)
  have hIntG : Integrable G := by
    simpa only [oddPrefix_zero, mul_one, G] using integrable_weightedGap α J 0 1 0
  have hIntF (k : ℕ) : Integrable (F k) := (integrable_weightedGap α J k 1 0).const_mul 2
  have hFn (x : PhaseVector J) : observableK α K J true x =
      (G x + ∑ k ∈ range K, F k x) / α ^ J := by
    unfold observableK modelCostK
    simp only [if_true]
    change G x * (1 + 2 * (∑ k ∈ range K, oddPrefix J k x)) / α ^ J = _
    rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
    congr 2
    exact sum_congr rfl fun k _ => by dsimp [F]; ring
  change (∫ x, observableK α K J true x) = _
  simp_rw [hFn]
  rw [integral_div, integral_add hIntG (integrable_finsetSum _ fun k _ => hIntF k),
    integral_finsetSum _ (fun k _ => hIntF k)]
  have h0 := gapMean_unconstrained α J 1 0
  unfold gapMean at h0
  simp only [oddPrefix_zero, mul_one, sub_zero] at h0
  change (∫ x, G x) = α ^ J at h0
  have hEval (k : ℕ) : (∫ x, F k x) = 2 * gapMean α J k 1 0 := by
    change (∫ x : PhaseVector J, 2 * (G x * oddPrefix J k x)) = _
    rw [integral_const_mul]
    rfl
  rw [h0]
  simp_rw [hEval, add_div, Finset.sum_div, div_self (pow_ne_zero J hα)]
  have hscaled (k : ℕ) (hk : k ∈ range K) :
      2 * gapMean α J k 1 0 / α ^ J = 2 * (gapMean α k k 1 0 / α ^ k) := by
    have hkJ : k ≤ J := by have := mem_range.mp hk; omega
    have h := gapMean_initial α (J - k) k 1 0
    rw [Nat.sub_add_cancel hkJ] at h
    rw [h, ← show α ^ (J - k) * α ^ k = α ^ J by rw [← pow_add, Nat.sub_add_cancel hkJ]]
    field_simp [pow_ne_zero _ hα]
  rw [sum_congr rfl hscaled, ← mul_sum]
  unfold weightedMeanK
  ring

private theorem ae_continuousAt_observableK (α : ℝ) (K J : ℕ) (b : Bool) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (observableK α K J b) x := by
  have hh : ∀ᵐ x ∂(volume : Measure (PhaseVector J)),
      ∀ k : ℕ, ContinuousAt (oddPrefix J k) x :=
    ae_all_iff.2 (ae_continuousAt_oddPrefix J)
  filter_upwards [ae_continuousAt_finalGap α J 1 0, hh] with x hx hc
  have hcost : ContinuousAt (modelCostK K J b) x := by
    cases b with
    | false => exact continuousAt_const
    | true =>
        have hSum : ContinuousAt (fun y : PhaseVector J =>
            ∑ k ∈ range K, oddPrefix J k y) x := by
          induction K with
          | zero => simp [continuousAt_const]
          | succ k ih =>
              simp_rw [sum_range_succ]
              exact ih.add (hc k)
        exact continuousAt_const.add (continuousAt_const.mul hSum)
  exact (hx.mul hcost).div_const _

private theorem ae_continuousAt_rawObservableK (α : ℝ) (K J : ℕ) (b : Bool) :
    ∀ᵐ x ∂(volume : Measure (PhaseVector J)), ContinuousAt (rawObservableK α K J b) x := by
  have hp := (measurePreserving_develop α J 0).quasiMeasurePreserving.ae
    (ae_continuousAt_observableK α K J b)
  filter_upwards [hp, ae_continuousAt_develop α J 0] with x hx hy
  exact hx.comp hy

private theorem normalized_cost_mean_pi (K : ℕ) {J : ℕ} (hKJ : K ≤ J) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N,
        (((inverseParent Real.pi)^[J] (n + 1) : ℝ) - ((inverseParent Real.pi)^[J] n : ℝ)) *
          (batchCostK K n : ℝ) / Real.pi ^ J) / (N : ℝ))
      atTop (𝓝 (weightedMeanK K)) := by
  let α := Real.pi
  have ha : 0 < α := Real.pi_pos
  let s := observableRangeK α K J
  let f₀ := rawObservableK α K J false
  let f₁ := rawObservableK α K J true
  have hs (b : Bool) (x : PhaseVector J) : rawObservableK α K J b x ∈ s :=
    observableK_in_range hKJ α b _
  have hev (n : ℕ) (hn : 1 ≤ n) :
      (((inverseParent α)^[J] (2 * n + 1) : ℝ) - ((inverseParent α)^[J] (2 * n) : ℝ)) *
          (batchCostK K (2 * n) : ℝ) / α ^ J =
        f₀ (rawPhases α J (2 * (n : ℝ))) := by
    have hh := (rawObservableK_at_nat hKJ (n := 2 * n) (by omega)).symm
    have hOdd : ¬ Odd (2 * n) := by rw [Nat.odd_iff]; omega
    simpa [f₀, hOdd] using hh
  have hod (n : ℕ) (hn : 1 ≤ n) :
      (((inverseParent α)^[J] ((2 * n + 1) + 1) : ℝ) -
          ((inverseParent α)^[J] (2 * n + 1) : ℝ)) *
          (batchCostK K (2 * n + 1) : ℝ) / α ^ J =
        f₁ (rawPhases α J (2 * (n : ℝ) + 1)) := by
    have hh := (rawObservableK_at_nat hKJ (n := 2 * n + 1) (by omega)).symm
    have hOdd : Odd (2 * n + 1) := ⟨n, by omega⟩
    simpa [f₁, hOdd] using hh
  have h := raw_weighted_mean_pi J
    (fun n => (((inverseParent α)^[J] (n + 1) : ℝ) - ((inverseParent α)^[J] n : ℝ)) *
      (batchCostK K n : ℝ) / α ^ J) s s
    (measurable_rawObservableK α K J false) (measurable_rawObservableK α K J true)
    (hs false) (hs true) (ae_continuousAt_rawObservableK α K J false)
    (ae_continuousAt_rawObservableK α K J true) hev hod
  have hInt (b : Bool) :
      (∫ x, rawObservableK α K J b x) = ∫ x, observableK α K J b x := by
    have hp := measurePreserving_develop α J 0
    unfold rawObservableK
    rw [← integral_map hp.measurable.aemeasurable
      (measurable_observableK α K J b).aestronglyMeasurable, hp.map_eq]
  change Tendsto _ atTop (𝓝 (((∫ x, rawObservableK α K J false x) +
    (∫ x, rawObservableK α K J true x)) / 2)) at h
  rw [hInt false, hInt true, integral_observableK_even ha.ne' K J,
    integral_observableK_odd_pi hKJ] at h
  have hEq : (1 + (2 * weightedMeanK K - 1)) / 2 = weightedMeanK K := by ring
  simpa only [hEq] using h

end OMA.R_oeis_a073330_R3_Aux

end Equidistribution

-- ============================================================================
-- Section 6: Exact series convergence and closed-form bounds 2.8 ≤ C_∞ < 2.9
-- Uses deterministic phase-offset and inductive gap-bound method from @ilpoli (note #2206087)
-- ============================================================================

section ConstantBounds

open MeasureTheory Filter Finset Topology
open scoped BigOperators

namespace OMA.R_oeis_a073330_R3_Aux

private noncomputable def gTerm (k : ℕ) : ℝ :=
  gapMean Real.pi k k 1 0 / Real.pi ^ k

private noncomputable def LInf : ℝ :=
  1 + ∑' k : ℕ, gTerm k

private noncomputable def CInf : ℝ :=
  LInf / Real.log Real.pi

private theorem gTerm_nonneg (k : ℕ) : 0 ≤ gTerm k :=
  div_nonneg (gapMean_nonneg Real.pi_pos.le k k (by norm_num)) (by positivity)

private theorem gapMean_pi_scaled_bounds (m : ℕ) (u l : ℝ) :
    (u - l) / (2 : ℝ) ^ m - 1 / ((2 : ℝ) ^ m * (Real.pi - 1)) ≤
      gapMean Real.pi m m u l / Real.pi ^ m ∧
    gapMean Real.pi m m u l / Real.pi ^ m ≤
      (u - l) / (2 : ℝ) ^ m + 1 / ((2 : ℝ) ^ m * (Real.pi - 1)) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi1 : (0 : ℝ) < Real.pi - 1 := by linarith
  induction m generalizing u l with
  | zero =>
      simp only [gapMean_zero, pow_zero, div_one, one_mul]
      have hpos : (0 : ℝ) < 1 / (Real.pi - 1) := by positivity
      constructor <;> linarith
  | succ m ih =>
      let a : ℝ := (Real.pi / 2) ^ m
      let b : ℝ := Real.pi ^ m / ((2 : ℝ) ^ m * (Real.pi - 1))
      have ha : 0 ≤ a := by positivity
      have hpi_pow : (0 : ℝ) < Real.pi ^ m := by positivity
      have hpi_pow1 : (0 : ℝ) < Real.pi ^ (m + 1) := by positivity
      have hlo_ih (x y : ℝ) : a * (x - y) - b ≤ gapMean Real.pi m m x y := by
        have h := (ih x y).1
        have h' := mul_le_mul_of_nonneg_right h hpi_pow.le
        rw [div_mul_cancel₀ _ hpi_pow.ne'] at h'
        have heq : ((x - y) / (2 : ℝ) ^ m - 1 / ((2 : ℝ) ^ m * (Real.pi - 1))) * Real.pi ^ m =
            a * (x - y) - b := by
          dsimp only [a, b]
          rw [div_pow]
          field_simp [hpi1.ne']
        linarith
      have hhi_ih (x y : ℝ) : gapMean Real.pi m m x y ≤ a * (x - y) + b := by
        have h := (ih x y).2
        have h' := mul_le_mul_of_nonneg_right h hpi_pow.le
        rw [div_mul_cancel₀ _ hpi_pow.ne'] at h'
        have heq : ((x - y) / (2 : ℝ) ^ m + 1 / ((2 : ℝ) ^ m * (Real.pi - 1))) * Real.pi ^ m =
            a * (x - y) + b := by
          dsimp only [a, b]
          rw [div_pow]
          field_simp [hpi1.ne']
        linarith
      have hstep_lo := gapMean_odd_step_lower Real.pi m hlo_ih u l
      have hstep_hi := gapMean_odd_step_upper Real.pi m hhi_ih u l
      have hone := gapMean_one_odd_bounds Real.pi u l
      have hlo_num : a * ((Real.pi / 2) * (u - l) - 1 / 2) - b / 2 ≤
          gapMean Real.pi (m + 1) (m + 1) u l := by
        have := mul_le_mul_of_nonneg_left hone.1 ha
        linarith
      have hhi_num : gapMean Real.pi (m + 1) (m + 1) u l ≤
          a * ((Real.pi / 2) * (u - l) + 1 / 2) + b / 2 := by
        have := mul_le_mul_of_nonneg_left hone.2 ha
        linarith
      constructor
      · rw [le_div_iff₀ hpi_pow1]
        have heq : ((u - l) / (2 : ℝ) ^ (m + 1) - 1 / ((2 : ℝ) ^ (m + 1) * (Real.pi - 1))) *
            Real.pi ^ (m + 1) = a * ((Real.pi / 2) * (u - l) - 1 / 2) - b / 2 := by
          dsimp only [a, b]
          rw [div_pow, pow_succ, pow_succ]
          field_simp [hpi1.ne', Real.pi_ne_zero]
          ring
        linarith
      · rw [div_le_iff₀ hpi_pow1]
        have heq : ((u - l) / (2 : ℝ) ^ (m + 1) + 1 / ((2 : ℝ) ^ (m + 1) * (Real.pi - 1))) *
            Real.pi ^ (m + 1) = a * ((Real.pi / 2) * (u - l) + 1 / 2) + b / 2 := by
          dsimp only [a, b]
          rw [div_pow, pow_succ, pow_succ]
          field_simp [hpi1.ne', Real.pi_ne_zero]
          ring
        linarith

private theorem phaseOffset_pi_zero {x : UnitAddCircle} (hx : phaseParity x = 1) :
    phaseOffset Real.pi x 0 = 1 := by
  have h1 : 1 ≤ phaseValue x := phaseParity_eq_one.mp hx
  have h2 : phaseValue x < 2 := (phaseValue_range x).2
  unfold phaseOffset
  rw [mul_zero, add_zero, hx, Int.cast_one]
  have hr : roundEven (phaseValue x) = 2 * ((1 : ℤ) : ℝ) :=
    roundEven_val (by norm_num; linarith) (by norm_num; linarith)
  rw [hr]
  norm_num

private theorem phaseOffset_pi_one {x : UnitAddCircle} (hx : phaseParity x = 1) :
    phaseOffset Real.pi x 1 = 5 := by
  have h1 : 1 ≤ phaseValue x := phaseParity_eq_one.mp hx
  have h2 : phaseValue x < 2 := (phaseValue_range x).2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  unfold phaseOffset
  rw [mul_one, hx, Int.cast_one]
  have hr : roundEven (phaseValue x + Real.pi) = 2 * ((3 : ℤ) : ℝ) :=
    roundEven_val (by norm_num; linarith) (by norm_num; linarith)
  rw [hr]
  norm_num

private theorem phaseOffset_pi_five {x : UnitAddCircle} (hx : phaseParity x = 1) :
    phaseOffset Real.pi x 5 = 17 := by
  have h1 : 1 ≤ phaseValue x := phaseParity_eq_one.mp hx
  have h2 : phaseValue x < 2 := (phaseValue_range x).2
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  unfold phaseOffset
  rw [hx, Int.cast_one]
  have hr : roundEven (phaseValue x + Real.pi * 5) = 2 * ((9 : ℤ) : ℝ) :=
    roundEven_val (by norm_num; linarith) (by norm_num; linarith)
  rw [hr]
  norm_num

private theorem gapMean_pi_one : gapMean Real.pi 1 1 1 0 = 2 := by
  rw [gapMean_succ Real.pi 0 1 1 0]
  have hfn (x : UnitAddCircle) :
      oddGate 1 x * gapMean Real.pi 0 0 (phaseOffset Real.pi x 1) (phaseOffset Real.pi x 0) =
        oddGate 1 x * 4 := by
    by_cases h : phaseParity x = 1
    · rw [gapMean_zero, phaseOffset_pi_one h, phaseOffset_pi_zero h]
      norm_num
    · simp [oddGate, h]
  simp_rw [hfn]
  rw [MeasureTheory.integral_mul_const, integral_oddGate]
  norm_num

private theorem gapMean_pi_shift (m : ℕ) :
    gapMean Real.pi (m + 2) (m + 2) 1 0 = (1 / 4) * gapMean Real.pi m m 17 5 := by
  have hstep1 : gapMean Real.pi (m + 2) (m + 2) 1 0 =
      (1 / 2) * gapMean Real.pi (m + 1) (m + 1) 5 1 := by
    rw [gapMean_succ Real.pi (m + 1) (m + 2) 1 0]
    have hfn (x : UnitAddCircle) :
        oddGate (m + 2) x * gapMean Real.pi (m + 1) (m + 2 - 1)
            (phaseOffset Real.pi x 1) (phaseOffset Real.pi x 0) =
          oddGate 1 x * gapMean Real.pi (m + 1) (m + 1) 5 1 := by
      have hg : oddGate (m + 2) x = oddGate 1 x := by simp [oddGate]
      rw [hg, show m + 2 - 1 = m + 1 by omega]
      by_cases h : phaseParity x = 1
      · rw [phaseOffset_pi_one h, phaseOffset_pi_zero h]
      · simp [oddGate, h]
    simp_rw [hfn]
    rw [MeasureTheory.integral_mul_const, integral_oddGate]
  have hstep2 : gapMean Real.pi (m + 1) (m + 1) 5 1 =
      (1 / 2) * gapMean Real.pi m m 17 5 := by
    rw [gapMean_succ Real.pi m (m + 1) 5 1]
    have hfn (x : UnitAddCircle) :
        oddGate (m + 1) x * gapMean Real.pi m (m + 1 - 1)
            (phaseOffset Real.pi x 5) (phaseOffset Real.pi x 1) =
          oddGate 1 x * gapMean Real.pi m m 17 5 := by
      have hg : oddGate (m + 1) x = oddGate 1 x := by simp [oddGate]
      rw [hg, show m + 1 - 1 = m by omega]
      by_cases h : phaseParity x = 1
      · rw [phaseOffset_pi_five h, phaseOffset_pi_one h]
      · simp [oddGate, h]
    simp_rw [hfn]
    rw [MeasureTheory.integral_mul_const, integral_oddGate]
  rw [hstep1, hstep2]
  ring

private theorem gTerm_shift_bounds (m : ℕ) :
    ((12 - 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) * (1 / 2 : ℝ) ^ m ≤ gTerm (m + 2) ∧
    gTerm (m + 2) ≤ ((12 + 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) * (1 / 2 : ℝ) ^ m := by
  have hEq : gTerm (m + 2) =
      (1 / (4 * Real.pi ^ 2)) * (gapMean Real.pi m m 17 5 / Real.pi ^ m) := by
    unfold gTerm
    rw [gapMean_pi_shift, pow_add]
    field_simp [Real.pi_ne_zero]
  have hb := gapMean_pi_scaled_bounds m 17 5
  have hpos : (0 : ℝ) < 1 / (4 * Real.pi ^ 2) := by positivity
  rw [hEq]
  constructor
  · calc
      ((12 - 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) * (1 / 2 : ℝ) ^ m =
          (1 / (4 * Real.pi ^ 2)) *
            ((17 - 5) / (2 : ℝ) ^ m - 1 / ((2 : ℝ) ^ m * (Real.pi - 1))) := by
        rw [one_div_pow]
        field_simp [Real.pi_ne_zero, (show Real.pi - 1 ≠ 0 by linarith [Real.pi_gt_three])]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 hpos.le
  · calc
      _ ≤ (1 / (4 * Real.pi ^ 2)) *
            ((17 - 5) / (2 : ℝ) ^ m + 1 / ((2 : ℝ) ^ m * (Real.pi - 1))) :=
        mul_le_mul_of_nonneg_left hb.2 hpos.le
      _ = ((12 + 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) * (1 / 2 : ℝ) ^ m := by
        rw [one_div_pow]
        field_simp [Real.pi_ne_zero, (show Real.pi - 1 ≠ 0 by linarith [Real.pi_gt_three])]
        ring

private theorem summable_gTerm_shift : Summable (fun m => gTerm (m + 2)) := by
  have hgeom : Summable (fun m : ℕ => ((12 + 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) *
      (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_nonneg_of_le (fun m => gTerm_nonneg (m + 2))
    (fun m => (gTerm_shift_bounds m).2) hgeom

private theorem summable_gTerm : Summable gTerm :=
  (summable_nat_add_iff 2).mp summable_gTerm_shift

private theorem weightedMeanK_tendsto : Tendsto weightedMeanK atTop (𝓝 LInf) := by
  unfold weightedMeanK LInf
  exact (summable_gTerm.hasSum.tendsto_sum_nat).const_add 1

private theorem weightedMeanK_le_LInf (K : ℕ) : weightedMeanK K ≤ LInf := by
  unfold weightedMeanK LInf
  exact add_le_add_right
    (summable_gTerm.sum_le_tsum (range K) (fun k _ => gTerm_nonneg k)) 1

private theorem LInf_bounds : (322 / 100 : ℝ) ≤ LInf ∧ LInf ≤ (327 / 100 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsplit : LInf = 1 + gTerm 0 + gTerm 1 + ∑' m : ℕ, gTerm (m + 2) := by
    unfold LInf
    have h1 := summable_gTerm.tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 1).mpr summable_gTerm).tsum_eq_zero_add
    rw [h1, h2]
    simp only [zero_add]
    have hEq : (fun m : ℕ => gTerm (m + 1 + 1)) = (fun m : ℕ => gTerm (m + 2)) := rfl
    rw [hEq]
    ring
  have hg0 : gTerm 0 = 1 := by simp [gTerm, gapMean_zero]
  have hg1 : gTerm 1 = 2 / Real.pi := by simp [gTerm, gapMean_pi_one]
  have hgeom_sum : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum_lo : 2 * ((12 - 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) ≤
      ∑' m : ℕ, gTerm (m + 2) := by
    have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((12 - 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2))
    have hle := hs.tsum_le_tsum (fun m => (gTerm_shift_bounds m).1) summable_gTerm_shift
    rw [tsum_mul_left, hgeom_sum] at hle
    linarith
  have hsum_hi : ∑' m : ℕ, gTerm (m + 2) ≤
      2 * ((12 + 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) := by
    have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((12 + 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2))
    have hle := summable_gTerm_shift.tsum_le_tsum (fun m => (gTerm_shift_bounds m).2) hs
    rw [tsum_mul_left, hgeom_sum] at hle
    linarith
  have hinv_pi_lo : (2 : ℝ) / (31416 / 10000) ≤ 2 / Real.pi := by gcongr
  have hinv_pi_hi : 2 / Real.pi ≤ (2 : ℝ) / (31415 / 10000) := by gcongr
  have hpi1_lo : (21415 / 10000 : ℝ) ≤ Real.pi - 1 := by linarith
  have hpi1_hi : Real.pi - 1 ≤ (21416 / 10000 : ℝ) := by linarith
  have hinv1_hi : 1 / (Real.pi - 1) ≤ 1 / (21415 / 10000 : ℝ) := by gcongr
  have hinv1_lo : 1 / (21416 / 10000 : ℝ) ≤ 1 / (Real.pi - 1) := by gcongr
  have hpi2_lo : (31415 / 10000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by gcongr
  have hpi2_hi : Real.pi ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 := by gcongr
  have hterm_lo : 2 * ((12 - 1 / (21415 / 10000 : ℝ)) / (4 * (31416 / 10000 : ℝ) ^ 2)) ≤
      2 * ((12 - 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) := by
    have hnum : (0 : ℝ) ≤ 12 - 1 / (Real.pi - 1) := by linarith
    gcongr
  have hterm_hi : 2 * ((12 + 1 / (Real.pi - 1)) / (4 * Real.pi ^ 2)) ≤
      2 * ((12 + 1 / (21415 / 10000 : ℝ)) / (4 * (31415 / 10000 : ℝ) ^ 2)) := by
    gcongr
  have htsum_lo := hterm_lo.trans hsum_lo
  have htsum_hi := hsum_hi.trans hterm_hi
  rw [hsplit, hg0, hg1]
  constructor
  · norm_num at hinv_pi_lo htsum_lo ⊢
    linarith
  · norm_num at hinv_pi_hi htsum_hi ⊢
    linarith

private theorem log_pi_bounds : (113 / 100 : ℝ) < Real.log Real.pi ∧
    Real.log Real.pi < (115 / 100 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  constructor
  · rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    have hhalf : Real.exp (113 / 200 : ℝ) < 176 / 100 := by
      have hb := Real.exp_bound (x := (113 / 200 : ℝ)) (n := 6) (by norm_num) (by norm_num)
      have hhi := (abs_sub_le_iff.mp hb).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at hhi
      linarith
    have hpos : 0 ≤ Real.exp (113 / 200 : ℝ) := (Real.exp_pos _).le
    have hsq : Real.exp (113 / 100 : ℝ) = Real.exp (113 / 200 : ℝ) * Real.exp (113 / 200 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith
  · rw [Real.log_lt_iff_lt_exp Real.pi_pos]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (115 / 100 : ℝ)) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith

private theorem CInf_bounds : (2.8 : ℝ) ≤ CInf ∧ CInf < (2.9 : ℝ) := by
  have hL := LInf_bounds
  have hlog := log_pi_bounds
  have hlog_pos : 0 < Real.log Real.pi := by linarith
  unfold CInf
  constructor
  · rw [le_div_iff₀ hlog_pos]
    linarith
  · rw [div_lt_iff₀ hlog_pos]
    linarith

end OMA.R_oeis_a073330_R3_Aux

end ConstantBounds

-- ============================================================================
-- Section 7: Depth-sum lower and upper N log N asymptotics for base π
-- ============================================================================

section DepthAsymptotics

open Filter Finset Function Topology OMA.S_oeis_a073330
open scoped BigOperators

namespace OMA.R_oeis_a073330_R3_Aux

private theorem iterate_adjoint {p q : ℕ → ℕ} (hpq : ∀ m n, q m ≤ n ↔ m ≤ p n)
    (j m n : ℕ) : q^[j] m ≤ n ↔ m ≤ p^[j] n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', hpq, ih, Function.iterate_succ_apply]

private theorem inverseParent_pi_bounds (m : ℕ) :
    Real.pi * m ≤ (inverseParent Real.pi m : ℝ) ∧
      (inverseParent Real.pi m : ℝ) ≤ Real.pi * m + 2 := by
  have hm : 0 ≤ Real.pi * (m : ℝ) / 2 := by positivity
  have h₁ := Nat.le_ceil (Real.pi * (m : ℝ) / 2)
  have h₂ := Nat.ceil_lt_add_one hm
  unfold inverseParent
  push_cast
  constructor <;> linarith

private theorem inverseParent_pi_mono : Monotone (inverseParent Real.pi) := by
  intro m₁ m₂ hm
  apply (inverseParent_le_iff Real.pi_pos m₁ (inverseParent Real.pi m₂)).mpr
  exact hm.trans ((inverseParent_le_iff Real.pi_pos m₂ (inverseParent Real.pi m₂)).mp le_rfl)

private theorem parent_pi_mono : Monotone (parent Real.pi) := by
  intro n₁ n₂ hn
  apply (inverseParent_le_iff Real.pi_pos (parent Real.pi n₁) n₂).mp
  exact ((inverseParent_le_iff Real.pi_pos (parent Real.pi n₁) n₁).mpr le_rfl).trans hn

private noncomputable def widthPi (q : ℕ → ℕ) (j m : ℕ) : ℝ :=
  ((q^[j] (m + 1) - q^[j] m : ℕ) : ℝ) / Real.pi ^ j

private theorem iterate_growth_pi (j m : ℕ) :
    (m : ℝ) ≤ ((inverseParent Real.pi)^[j] m : ℝ) / Real.pi ^ j ∧
      ((inverseParent Real.pi)^[j] m : ℝ) / Real.pi ^ j ≤ (m : ℝ) + 2 / (Real.pi - 1) := by
  let A : ℝ := 2 / (Real.pi - 1)
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hA : 0 ≤ A := div_nonneg (by norm_num) (sub_nonneg.mpr hpi1.le)
  have hAE : 2 + A = Real.pi * A := by
    have h := (eq_div_iff (ne_of_gt (sub_pos.mpr hpi1))).mp (rfl : A = 2 / (Real.pi - 1))
    linarith
  have aux (k : ℕ) : Real.pi ^ k * m ≤ ((inverseParent Real.pi)^[k] m : ℝ) ∧
      ((inverseParent Real.pi)^[k] m : ℝ) + A ≤ Real.pi ^ k * ((m : ℝ) + A) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        constructor
        · calc
            (Real.pi ^ k * Real.pi) * m = Real.pi * (Real.pi ^ k * m) := by ring
            _ ≤ Real.pi * ((inverseParent Real.pi)^[k] m : ℝ) :=
              mul_le_mul_of_nonneg_left ih.1 Real.pi_pos.le
            _ ≤ _ := (inverseParent_pi_bounds _).1
        · calc
            (inverseParent Real.pi ((inverseParent Real.pi)^[k] m) : ℝ) + A ≤
                Real.pi * ((inverseParent Real.pi)^[k] m : ℝ) + 2 + A :=
              add_le_add_left (inverseParent_pi_bounds _).2 _
            _ = Real.pi * (((inverseParent Real.pi)^[k] m : ℝ) + A) := by rw [add_assoc, hAE]; ring
            _ ≤ Real.pi * (Real.pi ^ k * ((m : ℝ) + A)) :=
              mul_le_mul_of_nonneg_left ih.2 Real.pi_pos.le
            _ = _ := by ring
  have hj : (0 : ℝ) < Real.pi ^ j := by positivity
  refine ⟨(le_div_iff₀' hj).mpr (aux j).1, (div_le_iff₀' hj).mpr ?_⟩
  exact (le_add_of_nonneg_right hA).trans (aux j).2

private theorem le_inverseParent_iterate_pi (j m : ℕ) :
    m ≤ (inverseParent Real.pi)^[j] m := by
  have h1 : (1 : ℝ) ≤ Real.pi ^ j := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h2 := (le_div_iff₀' (by positivity : (0 : ℝ) < Real.pi ^ j)).mp (iterate_growth_pi j m).1
  exact_mod_cast (show (m : ℝ) ≤ ((inverseParent Real.pi)^[j] m : ℝ) by
    calc
      (m : ℝ) = 1 * (m : ℝ) := by simp
      _ ≤ Real.pi ^ j * (m : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := h2)

private theorem widthPi_eq_sub (j m : ℕ) :
    widthPi (inverseParent Real.pi) j m =
      ((inverseParent Real.pi)^[j] (m + 1) : ℝ) / Real.pi ^ j -
        ((inverseParent Real.pi)^[j] m : ℝ) / Real.pi ^ j := by
  rw [widthPi, Nat.cast_sub ((inverseParent_pi_mono.iterate j) (Nat.le_succ _)), sub_div]

private theorem widthPi_le_two (j m : ℕ) : widthPi (inverseParent Real.pi) j m ≤ 2 := by
  rw [widthPi_eq_sub]
  have h1 := (iterate_growth_pi j (m + 1)).2
  have h2 := (iterate_growth_pi j m).1
  have hA : 2 / (Real.pi - 1) ≤ 1 := by
    rw [div_le_one (by linarith [Real.pi_gt_three])]
    linarith [Real.pi_gt_three]
  push_cast at h1
  linarith

private theorem widthPi_close {J j : ℕ} (hj : J ≤ j) (m : ℕ) :
    |widthPi (inverseParent Real.pi) j m - widthPi (inverseParent Real.pi) J m| ≤
      (2 / (Real.pi - 1)) / Real.pi ^ J := by
  let q := inverseParent Real.pi
  let A : ℝ := 2 / (Real.pi - 1)
  have hdecomp (m' : ℕ) : (q^[j] m' : ℝ) / Real.pi ^ j =
      ((q^[j - J] (q^[J] m') : ℝ) / Real.pi ^ (j - J)) / Real.pi ^ J := by
    rw [div_div, ← pow_add, Nat.sub_add_cancel hj]
    congr 2
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  have hz (m' : ℕ) : 0 ≤ (q^[j] m' : ℝ) / Real.pi ^ j - (q^[J] m' : ℝ) / Real.pi ^ J ∧
      (q^[j] m' : ℝ) / Real.pi ^ j - (q^[J] m' : ℝ) / Real.pi ^ J ≤ A / Real.pi ^ J := by
    rw [hdecomp, ← sub_div]
    exact ⟨div_nonneg (sub_nonneg.mpr (iterate_growth_pi (j - J) _).1) (by positivity),
      div_le_div_of_nonneg_right
        (sub_le_iff_le_add'.mpr (iterate_growth_pi (j - J) _).2) (by positivity)⟩
  rw [widthPi_eq_sub j m, widthPi_eq_sub J m, abs_le]
  constructor <;> linarith [(hz m).1, (hz m).2, (hz (m + 1)).1, (hz (m + 1)).2]

private theorem parent_iterate_le_div (j N : ℕ) :
    ((parent Real.pi)^[j] N : ℝ) ≤ (N : ℝ) / Real.pi ^ j := by
  have hadj : (inverseParent Real.pi)^[j] ((parent Real.pi)^[j] N) ≤ N :=
    (iterate_adjoint (inverseParent_le_iff Real.pi_pos) j _ N).mpr le_rfl
  have hgrow := (iterate_growth_pi j ((parent Real.pi)^[j] N)).1
  have hcast : ((inverseParent Real.pi)^[j] ((parent Real.pi)^[j] N) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hadj
  exact hgrow.trans (div_le_div_of_nonneg_right hcast (by positivity))

private theorem parent_iterate_eq_zero_of_lt {N L : ℕ} (h : (N : ℝ) < Real.pi ^ L)
    {n : ℕ} (hn : n ≤ N) : (parent Real.pi)^[L] n = 0 := by
  by_contra hne
  have hpos : 1 ≤ (parent Real.pi)^[L] n := by omega
  have hadj : (inverseParent Real.pi)^[L] 1 ≤ n :=
    (iterate_adjoint (inverseParent_le_iff Real.pi_pos) L 1 n).mpr hpos
  have hgrow := (le_div_iff₀' (by positivity : (0 : ℝ) < Real.pi ^ L)).mp
    (iterate_growth_pi L 1).1
  have hcast : ((inverseParent Real.pi)^[L] 1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hadj.trans hn
  simp only [Nat.cast_one, mul_one] at hgrow
  linarith

private theorem contribution_lower_pi {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m)
    {j M N : ℕ} (hM : (inverseParent Real.pi)^[j] (M + 1) ≤ N + 1) :
    Real.pi ^ j * (∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) j m * g m) ≤
      ∑ n ∈ Icc 1 N, g ((parent Real.pi)^[j] n) := by
  classical
  let p := parent Real.pi
  let q := inverseParent Real.pi
  have hpq : ∀ m n, q m ≤ n ↔ m ≤ p n := inverseParent_le_iff Real.pi_pos
  have hmap : ∀ n ∈ Icc 1 N, p^[j] n ∈ Icc 0 N := by
    intro n hn
    have h := (iterate_adjoint hpq j (p^[j] n) n).mpr le_rfl
    exact mem_Icc.mpr ⟨Nat.zero_le _,
      (le_inverseParent_iterate_pi j _).trans (h.trans (mem_Icc.mp hn).2)⟩
  have hsub : Icc 1 M ⊆ Icc 0 N := by
    intro m hm
    have hMN : M ≤ N := by have := (le_inverseParent_iterate_pi j (M + 1)).trans hM; omega
    exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hm).2.trans hMN⟩
  rw [← sum_fiberwise_of_maps_to hmap (fun n => g (p^[j] n)), mul_sum]
  refine (sum_congr rfl ?_).le.trans (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro m hm
    have hfilter : (Icc 1 N).filter (fun n => p^[j] n = m) = Ico (q^[j] m) (q^[j] (m + 1)) := by
      ext n
      rw [mem_filter, mem_Ico]
      constructor
      · rintro ⟨_, hn⟩
        refine ⟨(iterate_adjoint hpq j m n).mpr hn.ge, ?_⟩
        by_contra! h
        have := (iterate_adjoint hpq j (m + 1) n).mp h
        omega
      · rintro ⟨hl, hu⟩
        have hmle := (mem_Icc.mp hm).2
        have hnUpper := hu.trans_le
          ((inverseParent_pi_mono.iterate j (Nat.succ_le_succ hmle)).trans hM)
        have hnLower := (mem_Icc.mp hm).1.trans ((le_inverseParent_iterate_pi j m).trans hl)
        have hleft := (iterate_adjoint hpq j m n).mp hl
        have hright : ¬ m + 1 ≤ p^[j] n := fun h =>
          (not_le_of_gt hu) ((iterate_adjoint hpq j (m + 1) n).mpr h)
        exact ⟨mem_Icc.mpr ⟨hnLower, by omega⟩, by omega⟩
    have hconst : ∑ n ∈ (Icc 1 N).filter (fun n => p^[j] n = m), g (p^[j] n) =
        ∑ _n ∈ (Icc 1 N).filter (fun n => p^[j] n = m), g m := by
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    rw [hconst, hfilter, sum_const, nsmul_eq_mul, Nat.card_Ico, widthPi]
    have hne : Real.pi ^ j ≠ 0 := pow_ne_zero j Real.pi_ne_zero
    change Real.pi ^ j * ((((q^[j] (m + 1) - q^[j] m : ℕ) : ℝ) / Real.pi ^ j) * g m) = _
    field_simp
  · intro m _ _
    exact sum_nonneg (fun _ _ => hg _)

private theorem contribution_upper_pi {g : ℕ → ℝ} (hg0 : g 0 = 0) (hg : ∀ m, 0 ≤ g m)
    (j N : ℕ) :
    ∑ n ∈ Icc 1 N, g ((parent Real.pi)^[j] n) ≤
      Real.pi ^ j * (∑ m ∈ Icc 1 ((parent Real.pi)^[j] N),
        widthPi (inverseParent Real.pi) j m * g m) := by
  classical
  let p := parent Real.pi
  let q := inverseParent Real.pi
  let M := p^[j] N
  have hpq : ∀ m n, q m ≤ n ↔ m ≤ p n := inverseParent_le_iff Real.pi_pos
  have hmap : ∀ n ∈ Icc 1 N, p^[j] n ∈ Icc 0 M := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _, parent_pi_mono.iterate j (mem_Icc.mp hn).2⟩
  rw [← sum_fiberwise_of_maps_to hmap (fun n => g (p^[j] n)), mul_sum]
  have hsplit : Icc 0 M = insert 0 (Icc 1 M) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp)]
  have hzero : ∑ n ∈ (Icc 1 N).filter (fun n => p^[j] n = 0), g (p^[j] n) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [(mem_filter.mp hn).2, hg0]
  rw [hzero, zero_add]
  apply sum_le_sum
  intro m hm
  have hconst : ∑ n ∈ (Icc 1 N).filter (fun n => p^[j] n = m), g (p^[j] n) =
      ∑ _n ∈ (Icc 1 N).filter (fun n => p^[j] n = m), g m := by
    apply sum_congr rfl
    intro n hn
    rw [(mem_filter.mp hn).2]
  have hsub : (Icc 1 N).filter (fun n => p^[j] n = m) ⊆ Ico (q^[j] m) (q^[j] (m + 1)) := by
    intro n hn
    have heq := (mem_filter.mp hn).2
    rw [mem_Ico]
    refine ⟨(iterate_adjoint hpq j m n).mpr heq.ge, ?_⟩
    by_contra! h
    have := (iterate_adjoint hpq j (m + 1) n).mp h
    omega
  have hcard : (((Icc 1 N).filter (fun n => p^[j] n = m)).card : ℝ) ≤
      ((q^[j] (m + 1) - q^[j] m : ℕ) : ℝ) := by
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    exact_mod_cast hc
  rw [hconst, sum_const, nsmul_eq_mul, widthPi]
  have hne : Real.pi ^ j ≠ 0 := pow_ne_zero j Real.pi_ne_zero
  calc
    (((Icc 1 N).filter (fun n => p^[j] n = m)).card : ℝ) * g m ≤
        ((q^[j] (m + 1) - q^[j] m : ℕ) : ℝ) * g m :=
      mul_le_mul_of_nonneg_right hcard (hg m)
    _ = Real.pi ^ j * (((q^[j] (m + 1) - q^[j] m : ℕ) : ℝ) / Real.pi ^ j * g m) := by
      field_simp

private theorem uniform_mean_lower_pi {g : ℕ → ℝ} {G c limit : ℝ}
    (hg : ∀ m, 0 ≤ g m) (hgG : ∀ m, g m ≤ G) {J₀ : ℕ} (hclimit : c < limit)
    (hlimit : ∀ j ≥ J₀, Tendsto
      (fun M : ℕ => (∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) j m * g m) / M)
      atTop (𝓝 limit)) :
    ∃ J M₀ : ℕ, ∀ j ≥ J, ∀ M ≥ M₀,
      c * M ≤ ∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) j m * g m := by
  let A : ℝ := 2 / (Real.pi - 1)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (by linarith [Real.pi_gt_three])
  let δ := (limit - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hpow : Tendsto (fun j : ℕ => Real.pi ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith [Real.pi_gt_three])
  have hnear : Tendsto (fun j : ℕ => G * A / Real.pi ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hnear.eventually_lt_const hδ |>.and (eventually_ge_atTop J₀))
  have hJ₀ := (hJ J le_rfl).2
  have hround : G * A / Real.pi ^ J ≤ δ := (hJ J le_rfl).1.le
  have hclose (j : ℕ) (hj : J ≤ j) (m : ℕ) :
      widthPi (inverseParent Real.pi) J m * g m ≤
        widthPi (inverseParent Real.pi) j m * g m + δ := by
    have hw := (abs_le.mp (widthPi_close hj m)).1
    calc
      widthPi (inverseParent Real.pi) J m * g m ≤
          (widthPi (inverseParent Real.pi) j m + A / Real.pi ^ J) * g m := by
        apply mul_le_mul_of_nonneg_right _ (hg m)
        linarith
      _ = widthPi (inverseParent Real.pi) j m * g m + g m * A / Real.pi ^ J := by ring
      _ ≤ widthPi (inverseParent Real.pi) j m * g m + G * A / Real.pi ^ J := by
        gcongr
        exact hgG m
      _ ≤ _ := add_le_add_right hround _
  have hmid : c + δ < limit := by dsimp only [δ]; linarith
  have havg := (hlimit J hJ₀).eventually_const_lt hmid
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (havg.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨J, M₀, fun j hj M hM => ?_⟩
  obtain ⟨hMmean, hMpos⟩ := hM₀ M hM
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hmean := (lt_div_iff₀ hMp).mp hMmean
  have hs := sum_le_sum (s := Icc 1 M) (fun m _ => hclose j hj m)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
  linarith

private theorem uniform_mean_upper_pi {g : ℕ → ℝ} {G c limit : ℝ}
    (hg : ∀ m, 0 ≤ g m) (hgG : ∀ m, g m ≤ G) {J₀ : ℕ} (hlimitc : limit < c)
    (hlimit : ∀ j ≥ J₀, Tendsto
      (fun M : ℕ => (∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) j m * g m) / M)
      atTop (𝓝 limit)) :
    ∃ J M₀ : ℕ, ∀ j ≥ J, ∀ M ≥ M₀,
      ∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) j m * g m ≤ c * M := by
  let A : ℝ := 2 / (Real.pi - 1)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (by linarith [Real.pi_gt_three])
  let δ := (c - limit) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hpow : Tendsto (fun j : ℕ => Real.pi ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith [Real.pi_gt_three])
  have hnear : Tendsto (fun j : ℕ => G * A / Real.pi ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hnear.eventually_lt_const hδ |>.and (eventually_ge_atTop J₀))
  have hJ₀ := (hJ J le_rfl).2
  have hround : G * A / Real.pi ^ J ≤ δ := (hJ J le_rfl).1.le
  have hclose (j : ℕ) (hj : J ≤ j) (m : ℕ) :
      widthPi (inverseParent Real.pi) j m * g m ≤
        widthPi (inverseParent Real.pi) J m * g m + δ := by
    have hw := (abs_le.mp (widthPi_close hj m)).2
    calc
      widthPi (inverseParent Real.pi) j m * g m ≤
          (widthPi (inverseParent Real.pi) J m + A / Real.pi ^ J) * g m := by
        apply mul_le_mul_of_nonneg_right _ (hg m)
        linarith
      _ = widthPi (inverseParent Real.pi) J m * g m + g m * A / Real.pi ^ J := by ring
      _ ≤ widthPi (inverseParent Real.pi) J m * g m + G * A / Real.pi ^ J := by
        gcongr
        exact hgG m
      _ ≤ _ := add_le_add_right hround _
  have hmid : limit < c - δ := by dsimp only [δ]; linarith
  have havg := (hlimit J hJ₀).eventually_lt_const hmid
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (havg.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨J, M₀, fun j hj M hM => ?_⟩
  obtain ⟨hMmean, hMpos⟩ := hM₀ M hM
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hmean := (div_lt_iff₀ hMp).mp hMmean
  have hs := sum_le_sum (s := Icc 1 M) (fun m _ => hclose j hj m)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
  linarith

private theorem normalized_width_mean_pi (K : ℕ) {J : ℕ} (hKJ : K ≤ J) :
    Tendsto (fun M : ℕ =>
      (∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) J m * (batchCostK K m : ℝ)) / M)
      atTop (𝓝 (weightedMeanK K)) := by
  have hn := normalized_cost_mean_pi K hKJ
  have hEq (m : ℕ) :
      widthPi (inverseParent Real.pi) J m * (batchCostK K m : ℝ) =
        (((inverseParent Real.pi)^[J] (m + 1) : ℝ) - ((inverseParent Real.pi)^[J] m : ℝ)) *
          (batchCostK K m : ℝ) / Real.pi ^ J := by
    unfold widthPi
    rw [Nat.cast_sub ((inverseParent_pi_mono.iterate J) (Nat.le_succ _)), div_mul_eq_mul_div]
  simpa only [hEq] using hn

private theorem eventually_lower_of_mean_pi {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m)
    (hit : ℕ → ℝ) (hhit : ∀ n L, (∑ j ∈ range L, g ((parent Real.pi)^[j] n)) ≤ hit n)
    {c ρ γ β : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hγ : 0 ≤ γ) (hγβ : γ < β) (hβ : β < 1)
    {J M₀ : ℕ} (hmean : ∀ j ≥ J, ∀ M ≥ M₀,
      c * M ≤ ∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) j m * g m) :
    ∀ᶠ N : ℕ in atTop,
      (γ * ρ * c / Real.log Real.pi) * ((N : ℝ) * Real.log N) ≤ ∑ n ∈ Icc 1 N, hit n := by
  let A : ℝ := 2 / (Real.pi - 1)
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  let L (N : ℕ) : ℝ := Real.log (N : ℝ) / Real.log Real.pi
  let E (N : ℕ) : ℝ := Real.exp ((1 - β) * Real.log (N : ℝ))
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := by
    simpa only [L, div_eq_mul_inv] using hlogN.atTop_mul_const (inv_pos.mpr hlogpi)
  have hE : Tendsto E atTop atTop :=
    Real.tendsto_exp_atTop.comp (hlogN.const_mul_atTop (sub_pos.mpr hβ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hL.eventually_ge_atTop ((J + 1 : ℝ) / (β - γ)),
    hE.eventually_ge_atTop (A + M₀ + 3),
    hE.eventually_ge_atTop ((A + 2) / (1 - ρ))] with N hN hLlarge hElarge hErho
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hLnn : 0 ≤ L N := div_nonneg hlnn hlogpi.le
  let K : ℕ := ⌊β * L N⌋₊
  have hβL : 0 ≤ β * L N := mul_nonneg (hγ.trans hγβ.le) hLnn
  have hlarge : (J : ℝ) + 1 ≤ (β - γ) * L N := by
    have h := (div_le_iff₀ (sub_pos.mpr hγβ)).mp hLlarge
    linarith
  have hKfloor : β * L N < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJreal : (J : ℝ) ≤ (K : ℝ) + 1 := by nlinarith
  have hJ : J ≤ K + 1 := by exact_mod_cast hJreal
  have hcard : γ * L N ≤ ((Icc J K).card : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub hJ, Nat.cast_add, Nat.cast_one]
    linarith
  have hdepth (j : ℕ) (hj : j ∈ Icc J K) :
      ρ * c * (N : ℝ) ≤ ∑ n ∈ Icc 1 N, g ((parent Real.pi)^[j] n) := by
    have hjK := (mem_Icc.mp hj).2
    have hjlog : (j : ℝ) ≤ β * L N := (Nat.cast_le.mpr hjK).trans (Nat.floor_le hβL)
    have hpi_j : (0 : ℝ) < Real.pi ^ j := by positivity
    have hpi_exp : Real.pi ^ j = Real.exp ((j : ℝ) * Real.log Real.pi) := by
      rw [Real.exp_nat_mul, Real.exp_log Real.pi_pos]
    have hEN : E N ≤ (N : ℝ) / Real.pi ^ j := by
      apply (le_div_iff₀ hpi_j).mpr
      rw [hpi_exp, show E N * Real.exp ((j : ℝ) * Real.log Real.pi) =
        Real.exp ((1 - β) * Real.log (N : ℝ) + (j : ℝ) * Real.log Real.pi) from
        (Real.exp_add _ _).symm]
      conv_rhs => rw [← Real.exp_log hNpos]
      apply Real.exp_le_exp.mpr
      have hjmul : (j : ℝ) * Real.log Real.pi ≤ β * Real.log (N : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hjlog hlogpi.le
        dsimp only [L] at h
        rwa [mul_div_assoc', div_mul_cancel₀ _ hlogpi.ne'] at h
      linarith
    let Y := (N : ℝ) / Real.pi ^ j - A
    have hY : 1 ≤ Y := by
      dsimp only [Y]
      have h := hElarge.trans hEN
      linarith [Nat.cast_nonneg (α := ℝ) M₀]
    let M : ℕ := ⌊Y⌋₊ - 1
    have hYf : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
    have hMcast : (M : ℝ) + 1 = (⌊Y⌋₊ : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_sub hYf, Nat.cast_one, sub_add_cancel]
    have hMt : Y < (M : ℝ) + 2 := by
      have h := Nat.lt_floor_add_one Y
      linarith
    have hM₀ : M₀ ≤ M := by
      have h := hElarge.trans hEN
      dsimp only [Y] at hMt
      exact_mod_cast (show (M₀ : ℝ) ≤ (M : ℝ) by linarith)
    have hqM : (inverseParent Real.pi)^[j] (M + 1) ≤ N + 1 := by
      have h := (Nat.floor_le (show 0 ≤ Y by linarith) : (⌊Y⌋₊ : ℝ) ≤ Y)
      have hmul : Real.pi ^ j * ((M : ℝ) + 1 + A) ≤ N := by
        have h' : (M : ℝ) + 1 + A ≤ (N : ℝ) / Real.pi ^ j := by
          rw [hMcast]
          dsimp only [Y] at h
          linarith
        exact (le_div_iff₀' hpi_j).mp h'
      have hcast : ((inverseParent Real.pi)^[j] (M + 1) : ℝ) ≤ N := by
        have hup := (div_le_iff₀' hpi_j).mp (iterate_growth_pi j (M + 1)).2
        refine hup.trans ?_
        push_cast
        exact hmul
      exact (Nat.cast_le.mp hcast).trans (Nat.le_succ _)
    have hmass : ρ * (N : ℝ) ≤ Real.pi ^ j * M := by
      have hy : (A + 2) / (1 - ρ) ≤ (N : ℝ) / Real.pi ^ j := hErho.trans hEN
      have h' := (div_le_iff₀ (sub_pos.mpr hρ₁)).mp hy
      have hm : ρ * ((N : ℝ) / Real.pi ^ j) ≤ (M : ℝ) := by
        dsimp only [Y] at hMt
        linarith
      apply (div_le_iff₀' hpi_j).mp
      rwa [mul_div_assoc]
    calc
      ρ * c * (N : ℝ) = c * (ρ * (N : ℝ)) := by ring
      _ ≤ c * (Real.pi ^ j * (M : ℝ)) := mul_le_mul_of_nonneg_left hmass hc
      _ = Real.pi ^ j * (c * (M : ℝ)) := by ring
      _ ≤ Real.pi ^ j * ∑ m ∈ Icc 1 M, widthPi (inverseParent Real.pi) j m * g m :=
        mul_le_mul_of_nonneg_left (hmean j (mem_Icc.mp hj).1 M hM₀) hpi_j.le
      _ ≤ _ := contribution_lower_pi hg hqM
  have hsub_hit (n : ℕ) : (∑ j ∈ Icc J K, g ((parent Real.pi)^[j] n)) ≤ hit n := by
    have hsub : Icc J K ⊆ range (K + 1) := by
      intro j hj
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp hj).2)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg _)).trans (hhit n (K + 1))
  calc
    (γ * ρ * c / Real.log Real.pi) * ((N : ℝ) * Real.log N) =
        (γ * L N) * (ρ * c * (N : ℝ)) := by
      dsimp only [L]
      ring
    _ ≤ ((Icc J K).card : ℝ) * (ρ * c * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _j ∈ Icc J K, ρ * c * (N : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ Icc J K, ∑ n ∈ Icc 1 N, g ((parent Real.pi)^[j] n) := sum_le_sum hdepth
    _ = ∑ n ∈ Icc 1 N, ∑ j ∈ Icc J K, g ((parent Real.pi)^[j] n) := sum_comm
    _ ≤ ∑ n ∈ Icc 1 N, hit n := sum_le_sum (fun n _ => hsub_hit n)

private theorem eventually_lower_pi
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (CInf - ε) * ((N : ℝ) * Real.log N) ≤ ∑ n ∈ Icc 1 N, (a n : ℝ) := by
  have hC : (0 : ℝ) < CInf := by linarith [CInf_bounds.1]
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  let δ : ℝ := min (ε / 4) (CInf / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδC : δ ≤ CInf / 2 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  let c : ℝ := (CInf - δ) * Real.log Real.pi
  have hc_pos : 0 < c := mul_pos (by linarith) hlogpi
  have hc_lt : c < LInf := by
    have hEq : CInf * Real.log Real.pi = LInf := div_mul_cancel₀ LInf hlogpi.ne'
    dsimp only [c]
    nlinarith
  obtain ⟨K, hK⟩ := (weightedMeanK_tendsto.eventually_const_lt hc_lt).exists
  obtain ⟨J, M₀, hmean⟩ := uniform_mean_lower_pi
    (g := fun m => (batchCostK K m : ℝ)) (G := (1 + 2 * K : ℕ))
    (fun m => Nat.cast_nonneg _)
    (fun m => by exact_mod_cast batchCostK_le K m)
    (J₀ := K) hK (fun j hj => normalized_width_mean_pi K hj)
  let ρ : ℝ := 1 - δ / (2 * CInf)
  let γ : ℝ := 1 - δ / (2 * CInf)
  let β : ℝ := 1 - δ / (4 * CInf)
  have hfrac : 0 < δ / (2 * CInf) ∧ δ / (2 * CInf) ≤ 1 / 4 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity : 0 < 2 * CInf)]
    linarith
  have hdiv4 : δ / (4 * CInf) = (δ / (2 * CInf)) / 2 := by ring
  have hdiv1 : δ / CInf = 2 * (δ / (2 * CInf)) := by ring
  have hlow := eventually_lower_of_mean_pi
    (g := fun m => (batchCostK K m : ℝ)) (fun m => Nat.cast_nonneg _)
    (hit := fun n => (a n : ℝ))
    (fun n L => by exact_mod_cast a_ge_sum_batchCostK h1 K n L)
    (c := c) (ρ := ρ) (γ := γ) (β := β)
    hc_pos.le (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith)
    (by dsimp [γ, β]; linarith) (by dsimp [γ, β]; linarith) (by dsimp [β]; linarith) hmean
  have hcoeff : CInf - ε ≤ γ * ρ * c / Real.log Real.pi := by
    have hcancel : c / Real.log Real.pi = CInf - δ := by
      dsimp only [c]; exact mul_div_cancel_right₀ _ hlogpi.ne'
    rw [mul_div_assoc, hcancel]
    have hsq : 1 - δ / CInf ≤ γ * ρ := by
      dsimp only [γ, ρ]
      nlinarith [sq_nonneg (δ / (2 * CInf)), hdiv1]
    have h1' : (1 - δ / CInf) * (CInf - δ) ≤ γ * ρ * (CInf - δ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have h2' : (1 - δ / CInf) * (CInf - δ) = CInf - 2 * δ + δ ^ 2 / CInf := by
      field_simp [hC.ne']
      ring
    have h3' : 0 ≤ δ ^ 2 / CInf := by positivity
    linarith
  filter_upwards [hlow, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hNlog : 0 ≤ (N : ℝ) * Real.log (N : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast hN1))
  exact (mul_le_mul_of_nonneg_right hcoeff hNlog).trans hN

private theorem card_small_parent_le {N M_thr B : ℕ} (hN : 2 ≤ N)
    (hB : (M_thr : ℝ) + 2 / (Real.pi - 1) < Real.pi ^ B) :
    let L := ⌊Real.log (N : ℝ) / Real.log Real.pi⌋₊ + 1
    ((range L).filter (fun j => (parent Real.pi)^[j] N < M_thr)).card ≤ B := by
  intro L
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hpi_le_N : Real.pi ^ (L - 1) ≤ (N : ℝ) := by
    have hsub : L - 1 = ⌊Real.log (N : ℝ) / Real.log Real.pi⌋₊ := by dsimp [L]
    rw [hsub]
    have hfl : ((⌊Real.log (N : ℝ) / Real.log Real.pi⌋₊ : ℕ) : ℝ) ≤
        Real.log (N : ℝ) / Real.log Real.pi := Nat.floor_le (div_nonneg hlnn hlogpi.le)
    rw [show Real.pi ^ ⌊Real.log (N : ℝ) / Real.log Real.pi⌋₊ =
      Real.exp ((⌊Real.log (N : ℝ) / Real.log Real.pi⌋₊ : ℝ) * Real.log Real.pi) by
      rw [Real.exp_nat_mul, Real.exp_log Real.pi_pos]]
    conv_rhs => rw [← Real.exp_log hNpos]
    apply Real.exp_le_exp.mpr
    exact (le_div_iff₀ hlogpi).mp hfl
  have hsub : (range L).filter (fun j => (parent Real.pi)^[j] N < M_thr) ⊆ Ico (L - B) L := by
    intro j hj
    obtain ⟨hjL, hsmall⟩ := mem_filter.mp hj
    rw [mem_Ico]
    refine ⟨?_, mem_range.mp hjL⟩
    have hnot : ¬ M_thr ≤ (parent Real.pi)^[j] N := not_le_of_gt hsmall
    have hltN : N < (inverseParent Real.pi)^[j] M_thr := by
      by_contra! hle
      exact hnot ((iterate_adjoint (inverseParent_le_iff Real.pi_pos) j M_thr N).mp hle)
    have hltR : (N : ℝ) < ((inverseParent Real.pi)^[j] M_thr : ℝ) := by exact_mod_cast hltN
    have hup : ((inverseParent Real.pi)^[j] M_thr : ℝ) ≤
        Real.pi ^ j * ((M_thr : ℝ) + 2 / (Real.pi - 1)) :=
      (div_le_iff₀' (by positivity : (0 : ℝ) < Real.pi ^ j)).mp (iterate_growth_pi j M_thr).2
    have hpowlt : Real.pi ^ (L - 1) < Real.pi ^ (j + B) := by
      calc
        Real.pi ^ (L - 1) ≤ (N : ℝ) := hpi_le_N
        _ < ((inverseParent Real.pi)^[j] M_thr : ℝ) := hltR
        _ ≤ Real.pi ^ j * ((M_thr : ℝ) + 2 / (Real.pi - 1)) := hup
        _ < Real.pi ^ j * Real.pi ^ B := mul_lt_mul_of_pos_left hB (by positivity)
        _ = Real.pi ^ (j + B) := (pow_add Real.pi j B).symm
    have hlt_exp : L - 1 < j + B :=
      (pow_lt_pow_iff_right₀ (by linarith [Real.pi_gt_three])).mp hpowlt
    omega
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  omega

private theorem eventually_upper_pi
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ K M₀ : ℕ, ∀ M ≥ M₀,
      (∑ m ∈ Icc 1 M, ((oddRunLen m - K : ℕ) : ℝ)) ≤ ε * (M : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∑ n ∈ Icc 1 N, (a n : ℝ) ≤ (CInf + ε) * ((N : ℝ) * Real.log N) := by
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  let η : ℝ := ε * Real.log Real.pi / 16
  have hη : 0 < η := by positivity
  obtain ⟨K₀, M_tail, htail⟩ := h2 η hη
  have hlim_lt : weightedMeanK K₀ < LInf + η := by linarith [weightedMeanK_le_LInf K₀]
  obtain ⟨J₁, M₁, hmean_hi⟩ := uniform_mean_upper_pi
    (g := fun m => (batchCostK K₀ m : ℝ)) (G := (1 + 2 * K₀ : ℕ))
    (fun m => Nat.cast_nonneg _)
    (fun m => by exact_mod_cast batchCostK_le K₀ m)
    (J₀ := K₀) hlim_lt (fun j hj => normalized_width_mean_pi K₀ hj)
  have hpow : Tendsto (fun B : ℕ => Real.pi ^ B) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith [Real.pi_gt_three])
  obtain ⟨B₁, hB₁⟩ := (hpow.eventually_gt_atTop ((M₁ : ℝ) + 2 / (Real.pi - 1))).exists
  obtain ⟨B_tail, hB_tail⟩ := (hpow.eventually_gt_atTop ((M_tail : ℝ) + 2 / (Real.pi - 1))).exists
  let R_max : ℕ := (range M_tail).sup (fun m => 2 * oddRunLen m)
  let Const : ℝ := 7 + ((J₁ + B₁ : ℕ) : ℝ) * ((1 + 2 * K₀ : ℕ) : ℝ) +
    (B_tail : ℝ) * (R_max : ℝ) + (LInf + 5 * η)
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hlogN.eventually_ge_atTop (2 * Const / ε)] with N hN hlog_large
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let L : ℕ := ⌊Real.log (N : ℝ) / Real.log Real.pi⌋₊ + 1
  have hN_lt_piL : (N : ℝ) < Real.pi ^ L := by
    have hlt : Real.log (N : ℝ) / Real.log Real.pi < (L : ℝ) := by
      dsimp only [L]; push_cast; exact Nat.lt_floor_add_one _
    have hmul : Real.log (N : ℝ) < (L : ℝ) * Real.log Real.pi := (div_lt_iff₀ hlogpi).mp hlt
    rw [show Real.pi ^ L = Real.exp ((L : ℝ) * Real.log Real.pi) by
      rw [Real.exp_nat_mul, Real.exp_log Real.pi_pos]]
    conv_lhs => rw [← Real.exp_log hNpos]
    exact Real.exp_lt_exp.mpr hmul
  have hL_le : (L : ℝ) ≤ Real.log (N : ℝ) / Real.log Real.pi + 1 := by
    dsimp only [L]; push_cast
    linarith [Nat.floor_le (div_nonneg hlnn hlogpi.le)]
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      (a n : ℝ) ≤ 7 + (∑ j ∈ range L, (batchCostK K₀ ((parent Real.pi)^[j] n) : ℝ)) +
        ∑ j ∈ range L, 2 * ((oddRunLen ((parent Real.pi)^[j] n) - K₀ : ℕ) : ℝ) := by
    have hz := parent_iterate_eq_zero_of_lt hN_lt_piL (mem_Icc.mp hn).2
    have hnat := a_le_sum_batchCostK_add_tail h1 K₀ n L hz
    have hcast : (a n : ℝ) ≤ ((7 + ∑ j ∈ range L, batchCostK K₀ ((parent Real.pi)^[j] n) +
        ∑ j ∈ range L, 2 * (oddRunLen ((parent Real.pi)^[j] n) - K₀) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hsum_split :
      ∑ n ∈ Icc 1 N, (a n : ℝ) ≤ 7 * (N : ℝ) +
        (∑ j ∈ range L, ∑ n ∈ Icc 1 N, (batchCostK K₀ ((parent Real.pi)^[j] n) : ℝ)) +
        ∑ j ∈ range L, ∑ n ∈ Icc 1 N,
          2 * ((oddRunLen ((parent Real.pi)^[j] n) - K₀ : ℕ) : ℝ) := by
    have h1' := sum_le_sum hpoint
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel, sum_comm (s := Icc 1 N), sum_comm (s := Icc 1 N)] at h1'
    linarith
  -- Bound the truncated batchCostK₀ double sum
  have hbatch_bound :
      (∑ j ∈ range L, ∑ n ∈ Icc 1 N, (batchCostK K₀ ((parent Real.pi)^[j] n) : ℝ)) ≤
        (L : ℝ) * ((LInf + η) * (N : ℝ)) +
          ((J₁ + B₁ : ℕ) : ℝ) * ((1 + 2 * K₀ : ℕ) : ℝ) * (N : ℝ) := by
    classical
    let P (j : ℕ) : Prop := J₁ ≤ j ∧ M₁ ≤ (parent Real.pi)^[j] N
    rw [← sum_filter_add_sum_filter_not (range L) P]
    have hgood : ∑ j ∈ (range L).filter P,
        ∑ n ∈ Icc 1 N, (batchCostK K₀ ((parent Real.pi)^[j] n) : ℝ) ≤
        (L : ℝ) * ((LInf + η) * (N : ℝ)) := by
      have hterm (j : ℕ) (hj : j ∈ (range L).filter P) :
          ∑ n ∈ Icc 1 N, (batchCostK K₀ ((parent Real.pi)^[j] n) : ℝ) ≤
            (LInf + η) * (N : ℝ) := by
        obtain ⟨hjJ, hjM⟩ := (mem_filter.mp hj).2
        have hg0 : (batchCostK K₀ 0 : ℝ) = 0 := by simp [batchCostK]
        have hup := contribution_upper_pi (g := fun m => (batchCostK K₀ m : ℝ))
          hg0 (fun m => Nat.cast_nonneg _) j N
        have hm := hmean_hi j hjJ ((parent Real.pi)^[j] N) hjM
        have hp := parent_iterate_le_div j N
        have hpi_j : (0 : ℝ) < Real.pi ^ j := by positivity
        have hpos_L : 0 ≤ LInf + η := by linarith [LInf_bounds.1]
        calc
          _ ≤ Real.pi ^ j * ((LInf + η) * ((parent Real.pi)^[j] N : ℝ)) :=
            hup.trans (mul_le_mul_of_nonneg_left hm hpi_j.le)
          _ ≤ Real.pi ^ j * ((LInf + η) * ((N : ℝ) / Real.pi ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hpos_L) hpi_j.le
          _ = (LInf + η) * (N : ℝ) := by field_simp [hpi_j.ne']
      calc
        _ ≤ ∑ _j ∈ (range L).filter P, (LInf + η) * (N : ℝ) := sum_le_sum hterm
        _ = (((range L).filter P).card : ℝ) * ((LInf + η) * (N : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ((LInf + η) * (N : ℝ)) := by
          have hc : ((range L).filter P).card ≤ L :=
            (card_filter_le _ _).trans (by rw [card_range])
          have hpos_L : 0 ≤ (LInf + η) * (N : ℝ) := by
            have : 0 ≤ LInf + η := by linarith [LInf_bounds.1]
            positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hpos_L
    have hbad : ∑ j ∈ (range L).filter (fun j => ¬ P j),
        ∑ n ∈ Icc 1 N, (batchCostK K₀ ((parent Real.pi)^[j] n) : ℝ) ≤
        ((J₁ + B₁ : ℕ) : ℝ) * ((1 + 2 * K₀ : ℕ) : ℝ) * (N : ℝ) := by
      have hsub : (range L).filter (fun j => ¬ P j) ⊆
          range J₁ ∪ (range L).filter (fun j => (parent Real.pi)^[j] N < M₁) := by
        intro j hj
        obtain ⟨hjL, hnotP⟩ := mem_filter.mp hj
        rw [mem_union, mem_range, mem_filter]
        by_cases hlt : j < J₁
        · exact Or.inl hlt
        · exact Or.inr ⟨hjL, by dsimp only [P] at hnotP; omega⟩
      have hcard : ((range L).filter (fun j => ¬ P j)).card ≤ J₁ + B₁ := by
        calc
          ((range L).filter (fun j => ¬ P j)).card ≤
              (range J₁ ∪ (range L).filter (fun j => (parent Real.pi)^[j] N < M₁)).card :=
            card_le_card hsub
          _ ≤ (range J₁).card + ((range L).filter (fun j => (parent Real.pi)^[j] N < M₁)).card :=
            card_union_le _ _
          _ ≤ J₁ + B₁ := by
            rw [card_range]
            have hle : ((range L).filter (fun j => (parent Real.pi)^[j] N < M₁)).card ≤ B₁ :=
              card_small_parent_le hN hB₁
            omega
      have hterm (j : ℕ) (_ : j ∈ (range L).filter (fun j => ¬ P j)) :
          ∑ n ∈ Icc 1 N, (batchCostK K₀ ((parent Real.pi)^[j] n) : ℝ) ≤
            ((1 + 2 * K₀ : ℕ) : ℝ) * (N : ℝ) := by
        calc
          _ ≤ ∑ _n ∈ Icc 1 N, ((1 + 2 * K₀ : ℕ) : ℝ) :=
            sum_le_sum fun n _ => by exact_mod_cast batchCostK_le K₀ _
          _ = (N : ℝ) * ((1 + 2 * K₀ : ℕ) : ℝ) := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
          _ = ((1 + 2 * K₀ : ℕ) : ℝ) * (N : ℝ) := mul_comm _ _
      calc
        _ ≤ ∑ _j ∈ (range L).filter (fun j => ¬ P j), ((1 + 2 * K₀ : ℕ) : ℝ) * (N : ℝ) :=
          sum_le_sum hterm
        _ = (((range L).filter (fun j => ¬ P j)).card : ℝ) *
              (((1 + 2 * K₀ : ℕ) : ℝ) * (N : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((J₁ + B₁ : ℕ) : ℝ) * (((1 + 2 * K₀ : ℕ) : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = _ := by ring
    linarith
  -- Bound the tail double sum using H2
  have htail_bound :
      (∑ j ∈ range L, ∑ n ∈ Icc 1 N,
        2 * ((oddRunLen ((parent Real.pi)^[j] n) - K₀ : ℕ) : ℝ)) ≤
        (L : ℝ) * (4 * η * (N : ℝ)) + (B_tail : ℝ) * (R_max : ℝ) * (N : ℝ) := by
    classical
    let Q (j : ℕ) : Prop := M_tail ≤ (parent Real.pi)^[j] N
    rw [← sum_filter_add_sum_filter_not (range L) Q]
    have hgood : ∑ j ∈ (range L).filter Q,
        ∑ n ∈ Icc 1 N, 2 * ((oddRunLen ((parent Real.pi)^[j] n) - K₀ : ℕ) : ℝ) ≤
        (L : ℝ) * (4 * η * (N : ℝ)) := by
      have hterm (j : ℕ) (hj : j ∈ (range L).filter Q) :
          ∑ n ∈ Icc 1 N, 2 * ((oddRunLen ((parent Real.pi)^[j] n) - K₀ : ℕ) : ℝ) ≤
            4 * η * (N : ℝ) := by
        have hjM : M_tail ≤ (parent Real.pi)^[j] N := (mem_filter.mp hj).2
        have hg0 : (2 : ℝ) * ((oddRunLen 0 - K₀ : ℕ) : ℝ) = 0 := by
          rw [oddRunLen_even (⟨0, by omega⟩ : Even 0)]
          simp
        have hup := contribution_upper_pi
          (g := fun m => 2 * ((oddRunLen m - K₀ : ℕ) : ℝ))
          hg0 (fun m => by positivity) j N
        have hw : ∑ m ∈ Icc 1 ((parent Real.pi)^[j] N),
            widthPi (inverseParent Real.pi) j m * (2 * ((oddRunLen m - K₀ : ℕ) : ℝ)) ≤
            4 * ∑ m ∈ Icc 1 ((parent Real.pi)^[j] N), ((oddRunLen m - K₀ : ℕ) : ℝ) := by
          rw [mul_sum]
          apply sum_le_sum
          intro m _
          have hw2 := widthPi_le_two j m
          have hnn : (0 : ℝ) ≤ ((oddRunLen m - K₀ : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have ht := htail ((parent Real.pi)^[j] N) hjM
        have hp := parent_iterate_le_div j N
        have hpi_j : (0 : ℝ) < Real.pi ^ j := by positivity
        calc
          _ ≤ Real.pi ^ j * (4 * ∑ m ∈ Icc 1 ((parent Real.pi)^[j] N),
                ((oddRunLen m - K₀ : ℕ) : ℝ)) :=
            hup.trans (mul_le_mul_of_nonneg_left hw hpi_j.le)
          _ ≤ Real.pi ^ j * (4 * (η * ((parent Real.pi)^[j] N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num)) hpi_j.le
          _ ≤ Real.pi ^ j * (4 * (η * ((N : ℝ) / Real.pi ^ j))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hη.le) (by norm_num))
              hpi_j.le
          _ = 4 * η * (N : ℝ) := by field_simp [hpi_j.ne']
      calc
        _ ≤ ∑ _j ∈ (range L).filter Q, 4 * η * (N : ℝ) := sum_le_sum hterm
        _ = (((range L).filter Q).card : ℝ) * (4 * η * (N : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (4 * η * (N : ℝ)) := by
          have hc : ((range L).filter Q).card ≤ L :=
            (card_filter_le _ _).trans (by rw [card_range])
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    have hbad : ∑ j ∈ (range L).filter (fun j => ¬ Q j),
        ∑ n ∈ Icc 1 N, 2 * ((oddRunLen ((parent Real.pi)^[j] n) - K₀ : ℕ) : ℝ) ≤
        (B_tail : ℝ) * (R_max : ℝ) * (N : ℝ) := by
      have hcard : ((range L).filter (fun j => ¬ Q j)).card ≤ B_tail := by
        have heq : (range L).filter (fun j => ¬ Q j) =
            (range L).filter (fun j => (parent Real.pi)^[j] N < M_tail) := by
          ext j; simp [Q]
        rw [heq]
        exact card_small_parent_le hN hB_tail
      have hterm (j : ℕ) (hj : j ∈ (range L).filter (fun j => ¬ Q j)) :
          ∑ n ∈ Icc 1 N, 2 * ((oddRunLen ((parent Real.pi)^[j] n) - K₀ : ℕ) : ℝ) ≤
            (R_max : ℝ) * (N : ℝ) := by
        have hltM : (parent Real.pi)^[j] N < M_tail := by
          have := (mem_filter.mp hj).2; dsimp only [Q] at this; omega
        calc
          _ ≤ ∑ _n ∈ Icc 1 N, (R_max : ℝ) := by
            apply sum_le_sum
            intro n hn
            have hle : (parent Real.pi)^[j] n ≤ (parent Real.pi)^[j] N :=
              parent_pi_mono.iterate j (mem_Icc.mp hn).2
            have hmem : (parent Real.pi)^[j] n ∈ range M_tail := mem_range.mpr (by omega)
            have hsup : 2 * oddRunLen ((parent Real.pi)^[j] n) ≤ R_max :=
              le_sup (f := fun m => 2 * oddRunLen m) hmem
            have hsub : 2 * (oddRunLen ((parent Real.pi)^[j] n) - K₀) ≤ R_max := by omega
            have hcast : ((2 * (oddRunLen ((parent Real.pi)^[j] n) - K₀) : ℕ) : ℝ) ≤
                (R_max : ℝ) := by exact_mod_cast hsub
            push_cast at hcast
            exact hcast
          _ = (N : ℝ) * (R_max : ℝ) := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
          _ = (R_max : ℝ) * (N : ℝ) := mul_comm _ _
      calc
        _ ≤ ∑ _j ∈ (range L).filter (fun j => ¬ Q j), (R_max : ℝ) * (N : ℝ) := sum_le_sum hterm
        _ = (((range L).filter (fun j => ¬ Q j)).card : ℝ) * ((R_max : ℝ) * (N : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (B_tail : ℝ) * ((R_max : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = _ := by ring
    linarith
  -- Combine everything
  have hLpos : 0 ≤ LInf + 5 * η := by linarith [LInf_bounds.1]
  have hmain1 :
      ∑ n ∈ Icc 1 N, (a n : ℝ) ≤
        ((LInf + 5 * η) / Real.log Real.pi) * ((N : ℝ) * Real.log (N : ℝ)) + Const * (N : ℝ) := by
    have hLmul : (L : ℝ) * ((LInf + 5 * η) * (N : ℝ)) ≤
        ((LInf + 5 * η) / Real.log Real.pi) * ((N : ℝ) * Real.log (N : ℝ)) +
          (LInf + 5 * η) * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hL_le (mul_nonneg hLpos hNpos.le)
      calc
        (L : ℝ) * ((LInf + 5 * η) * (N : ℝ)) ≤
            (Real.log (N : ℝ) / Real.log Real.pi + 1) * ((LInf + 5 * η) * (N : ℝ)) := h
        _ = ((LInf + 5 * η) / Real.log Real.pi) * ((N : ℝ) * Real.log (N : ℝ)) +
            (LInf + 5 * η) * (N : ℝ) := by ring
    dsimp only [Const]
    linarith
  have hConst_le : Const * (N : ℝ) ≤ (ε / 2) * ((N : ℝ) * Real.log (N : ℝ)) := by
    have h := (div_le_iff₀ hε).mp hlog_large
    have h' : Const ≤ (ε / 2) * Real.log (N : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right h' hNpos.le
    linarith
  have hη_bound : (LInf + 5 * η) / Real.log Real.pi ≤ CInf + ε / 2 := by
    unfold CInf
    rw [add_div]
    have h5 : 5 * η / Real.log Real.pi = 5 * ε / 16 := by
      dsimp only [η]; field_simp [hlogpi.ne']
    linarith
  have hNlog_nn : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := mul_nonneg hNpos.le hlnn
  have hlead := mul_le_mul_of_nonneg_right hη_bound hNlog_nn
  linarith

private theorem isEquivalent_sum_a_pi
    (h1 : ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((ascend Real.pi)^[r] n))
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ K M₀ : ℕ, ∀ M ≥ M₀,
      (∑ m ∈ Icc 1 M, ((oddRunLen m - K : ℕ) : ℝ)) ≤ ε * (M : ℝ)) :
    Asymptotics.IsEquivalent atTop
      (fun N : ℕ => ((∑ k ∈ Icc 1 N, a k : ℕ) : ℝ))
      (fun N : ℕ => CInf * (N : ℝ) * Real.log (N : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : (0 : ℝ) < CInf := by linarith [CInf_bounds.1]
  have hlo := eventually_lower_pi h1 (ε := (ε / 2) * CInf) (by positivity)
  have hhi := eventually_upper_pi h1 h2 (ε := (ε / 2) * CInf) (by positivity)
  filter_upwards [hlo, hhi, eventually_ge_atTop (2 : ℕ)] with N hNlo hNhi hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : (0 : ℝ) < CInf * (N : ℝ) * Real.log (N : ℝ) := by positivity
  rw [Pi.div_apply, Real.dist_eq, abs_lt, Nat.cast_sum]
  have hdiv_lo : 1 - ε / 2 ≤
      (∑ k ∈ Icc 1 N, (a k : ℝ)) / (CInf * (N : ℝ) * Real.log (N : ℝ)) := by
    rw [le_div_iff₀ hden]
    linarith
  have hdiv_hi :
      (∑ k ∈ Icc 1 N, (a k : ℝ)) / (CInf * (N : ℝ) * Real.log (N : ℝ)) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ hden]
    linarith
  constructor <;> linarith

end OMA.R_oeis_a073330_R3_Aux

end DepthAsymptotics

-- ============================================================================
-- Final Reduction: OMA.R_oeis_a073330_R3
-- ============================================================================

namespace OMA.R_oeis_a073330_R3

open OMA.R_oeis_a073330_R3_Aux

/-- Escape of the odd-only multiplication chain under `x ↦ ⌊π x⌋`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∃ r : ℕ, Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] n)

/-- Uniform integrability (vanishing upper tail) of the odd-run stopping times under `x ↦ ⌊π x⌋`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K M₀ : ℕ, ∀ M ≥ M₀,
    (∑ m ∈ Finset.Icc 1 M,
      ((sInf {r : ℕ | Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] m)} - K : ℕ) : ℝ))
    ≤ ε * (M : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073330.main := by
  intro h1 h2
  refine ⟨fun n _ => terminates_pi h1 n, CInf, CInf_bounds.1, CInf_bounds.2,
    isEquivalent_sum_a_pi h1 h2⟩

end OMA.R_oeis_a073330_R3
