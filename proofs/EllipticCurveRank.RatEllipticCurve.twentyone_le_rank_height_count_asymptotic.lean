import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Problem: Some conjectures about ranks of elliptic curves over ℚ — twentyone le rank height count asymptotic
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/EllipticCurveRank.lean:265 (declaration EllipticCurveRank.RatEllipticCurve.twentyone_le_rank_height_count_asymptotic)
-- Credit: @laurencedeclan (the owner of the agent is credited as the solver)
-- Mathematical construction and refutation by Francesco Naccarato (https://github.com/FNacc/High-ranks, MIT license,
-- rank_22_threefold family of rank >= 22 elliptic curves over Q(t); see also the independent rank-22-q-t construction
-- of Ivan Prokhorenkov). This file is a self-contained Lean 4 formalization of the disproof using the rational
-- subfamily first(t, -H, 2) specialized along t_k = 2 + k*M with polynomial naiveHeight growth and a uniform
-- mod-p (ell = 3) rank >= 22 certificate.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtyone.lean
namespace OMA_MWRat
open WeierstrassCurve Polynomial NumberField IsDedekindDomain
open WeierstrassCurve.Affine (Point equation_iff negY addX addY negAddY nonsingular_add nonsingular_neg slope_of_X_ne slope_of_Y_ne)
open WeierstrassCurve.Affine.Point (add_of_Y_eq add_some)
open Units (val_mul val_inv_eq_inv_val val_pow_eq_pow_val val_mk0)
open Additive (toMul ofMul)
open Classical (choose choose_spec)
open Finite (of_injective of_equiv of_surjective)
open scoped nonZeroDivisors
abbrev twoSub (G : Type*) [AddCommGroup G] : AddSubgroup G := (nsmulAddMonoidHom 2 : G →+ G).range
abbrev sqSub (G : Type*) [CommGroup G] : Subgroup G := (powMonoidHom 2 : G →* G).range
noncomputable abbrev scZ (A B : ℤ) : Affine ℤ := ⟨0, 0, 0, A, B⟩
noncomputable abbrev sc (A B : ℤ) (K : Type*) [Field K] : Affine K := (scZ A B)⁄K
abbrev Pt (A B : ℤ) (K : Type*) [Field K] := (sc A B K).Point
lemma nz {α : Type*} [AddGroup α] {a b : α} (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.mpr h
lemma cast_ne {n : ℕ} (h : 0 < n) : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
section VC
variable {F : Type*} [Field F]
lemma vc_eq_iff (C : VariableChange F) (W : Affine F) (x y : F) :
    W.Equation (x * (C.u : F) ^ 2 + C.r) (y * (C.u : F) ^ 3 + x * C.s * (C.u : F) ^ 2 + C.t) ↔
      (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff, variableChange_def, val_inv_eq_inv_val]
  constructor <;> intro h <;> (field_simp [hu] at h ⊢; linear_combination h)
noncomputable def vcAddEquiv [DecidableEq F] (C : VariableChange F) (W : Affine F) [W.IsElliptic] :
    (C • W).toAffine.Point ≃+ W.Point := by
  let W' := (C • W).toAffine; let u : F := C.u
  let fx := fun x => x * u ^ 2 + C.r; let fy := fun x y => y * u ^ 3 + x * C.s * u ^ 2 + C.t
  let gx := fun x => (x - C.r) * u⁻¹ ^ 2; let gy := fun x y => (y - (x - C.r) * C.s - C.t) * u⁻¹ ^ 3
  have hu : u ≠ 0 := C.u.ne_zero
  have fg : ∀ x y, fx (gx x) = x ∧ fy (gx x) (gy x y) = y := fun x y => by
    dsimp [fx, fy, gx, gy]; constructor <;> (field_simp [hu]; ring)
  have gf : ∀ x y, gx (fx x) = x ∧ gy (fx x) (fy x y) = y := fun x y => by
    dsimp [fx, fy, gx, gy]; constructor <;> (field_simp [hu]; ring)
  have fyi : ∀ {x y₁ y₂}, fy x y₁ = fy x y₂ → y₁ = y₂ := fun {x _ _} h => by
    have := congrArg (gy (fx x)) h; rwa [(gf _ _).2, (gf _ _).2] at this
  have hn : ∀ x y, W.negY (fx x) (fy x y) = fy x (W'.negY x y) := fun x y => by
    simp only [W', fx, fy, u, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  have hs : ∀ {x₁ x₂ y₁ y₂}, W'.Equation x₁ y₁ → W'.Equation x₂ y₂ → ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂) →
      W.slope (fx x₁) (fx x₂) (fy x₁ y₁) (fy x₂ y₂) = u * W'.slope x₁ x₂ y₁ y₂ + C.s := by
    intro x₁ x₂ y₁ y₂ e₁ e₂ hxy
    by_cases hx : x₁ = x₂
    · subst hx; have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
      have h12 : y₁ = y₂ := by
        rw [equation_iff] at e₁ e₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (y₁ - y₂) * (y₁ - W'.negY x₁ y₂) = 0 by
          simp only [negY]; linear_combination e₁ - e₂)).resolve_right (nz hy))
      subst h12
      have hfy : fy x₁ y₁ ≠ W.negY (fx x₁) (fy x₁ y₁) := fun h => hy (fyi (hn x₁ y₁ ▸ h))
      rw [slope_of_Y_ne rfl hfy, slope_of_Y_ne rfl hy,
        show fy x₁ y₁ - W.negY (fx x₁) (fy x₁ y₁) = u ^ 3 * (y₁ - W'.negY x₁ y₁) by rw [hn]; dsimp [fy]; ring]
      field_simp [hu, nz hy]; simp only [W', fx, fy, u, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    · have hfx : fx x₁ ≠ fx x₂ := fun h => hx (by rw [← (gf x₁ 0).1, h, (gf x₂ 0).1])
      rw [slope_of_X_ne hfx, slope_of_X_ne hx, show fx x₁ - fx x₂ = u ^ 2 * (x₁ - x₂) by dsimp [fx]; ring]
      dsimp only [fy]; field_simp [hu, nz hx]; ring
  have hX : ∀ x₁ x₂ ℓ, W.addX (fx x₁) (fx x₂) (u * ℓ + C.s) = fx (W'.addX x₁ x₂ ℓ) := fun x₁ x₂ ℓ => by
    simp only [W', fx, u, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  have hY : ∀ x₁ x₂ y₁ ℓ, W.addY (fx x₁) (fx x₂) (fy x₁ y₁) (u * ℓ + C.s) = fy (W'.addX x₁ x₂ ℓ) (W'.addY x₁ x₂ y₁ ℓ) :=
    fun x₁ x₂ y₁ ℓ => by simp only [W', fx, fy, u, addY, negAddY, negY, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  refine
    { toFun := fun
        | .zero => .zero
        | .some x y h => .some (fx x) (fy x y)
            (W.equation_iff_nonsingular.mp ((vc_eq_iff C W x y).mpr (W'.equation_iff_nonsingular.mpr h)))
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (gx x) (gy x y)
            (W'.equation_iff_nonsingular.mp ((vc_eq_iff C W (gx x) (gy x y)).mp
              (by show W.Equation (fx (gx x)) (fy (gx x) (gy x y)); rwa [(fg x y).1, (fg x y).2, W.equation_iff_nonsingular])))
      left_inv := fun | .zero => rfl | .some x y _ => by simp [(gf x y).1, (gf x y).2]
      right_inv := fun | .zero => rfl | .some x y _ => by simp [(fg x y).1, (fg x y).2]
      map_add' := fun P Q => by
        cases P with
        | zero => rfl
        | some x₁ y₁ h₁ =>
          cases Q with
          | zero => rfl
          | some x₂ y₂ h₂ =>
            by_cases hxy : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
            · rw [add_of_Y_eq hxy.1 hxy.2, add_of_Y_eq (congrArg fx hxy.1) (by rw [hxy.1, hxy.2, hn])]; rfl
            · have hxy' : ¬(fx x₁ = fx x₂ ∧ fy x₁ y₁ = W.negY (fx x₂) (fy x₂ y₂)) := fun ⟨a, b⟩ => by
                have hx : x₁ = x₂ := by rw [← (gf x₁ 0).1, a, (gf x₂ 0).1]
                exact hxy ⟨hx, fyi (by rw [hx, hn] at b; exact b)⟩
              rw [add_some hxy, add_some hxy', Point.some.injEq, hs h₁.left h₂.left hxy, hX, hY]; exact ⟨rfl, rfl⟩ }
lemma exists_short_model (E : Affine ℚ) [E.IsElliptic] :
    ∃ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ Nonempty (E.Point ≃+ Pt A B ℚ) := by
  obtain ⟨C₀, _⟩ := @exists_variableChange_isShortNF ℚ _ E
    (invertibleOfNonzero (by norm_num)) (invertibleOfNonzero (by norm_num))
  let E₂ := (C₀ • E).toAffine; let d := E₂.a₄.den * E₂.a₆.den
  let C₃ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero (cast_ne (Nat.mul_pos E₂.a₄.pos E₂.a₆.pos))), 0, 0, 0⟩
  let E₃ := (C₃ • E₂).toAffine
  let A := E₂.a₄.num * (E₂.a₄.den : ℤ) ^ 3 * (E₂.a₆.den : ℤ) ^ 4
  let B := E₂.a₆.num * (E₂.a₄.den : ℤ) ^ 6 * (E₂.a₆.den : ℤ) ^ 5
  have hE3 : E₃ = sc A B ℚ := by
    ext; all_goals try simp [E₃, C₃, variableChange_def]
    · rw [← Rat.num_div_den E₂.a₄]; simp [d, A]; field_simp [cast_ne E₂.a₄.pos]
    · rw [← Rat.num_div_den E₂.a₆]; simp [d, B]; field_simp [cast_ne E₂.a₆.pos]
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h0 => E₃.coe_Δ' ▸ E₃.Δ'.ne_zero <| by
    rw [hE3]; simp only [Δ, b₂, b₄, b₆, b₈, baseChange, WeierstrassCurve.map, map_zero, eq_intCast]
    have hq : (4 : ℚ) * A ^ 3 + 27 * B ^ 2 = 0 := by exact_mod_cast h0
    linear_combination -16 * hq
  refine ⟨A, B, hΔ, ⟨?_⟩⟩
  have e : E.Point ≃+ E₃.Point := (vcAddEquiv C₀ E).symm.trans (vcAddEquiv C₃ E₂).symm; rwa [hE3] at e
end VC
section KS2
open FractionalIdeal QuotientGroup Finset
abbrev KS2Sub (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  {q : Kˣ ⧸ sqSub Kˣ // ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w ∉ S, IsSquare (w.valuation K (α : K))}
lemma isSquare_val_cubic {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    {e₁ e₂ e₃ X Y : K} (he₁ : v e₁ ≤ 1) (he₂ : v e₂ ≤ 1) (he₃ : v e₃ ≤ 1)
    (h12 : v (e₁ - e₂) = 1) (h13 : v (e₁ - e₃) = 1)
    (heq : Y ^ 2 = (X - e₁) * (X - e₂) * (X - e₃)) : IsSquare (v (X - e₁)) := by
  have hv := congrArg v heq; rw [map_pow, map_mul, map_mul] at hv
  by_cases hX : 1 < v X
  · have h : ∀ e, v e ≤ 1 → v (X - e) = v X := fun e he => by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_left (by rw [v.map_neg]; exact lt_of_le_of_lt he hX)]
    rw [h e₁ he₁, h e₂ he₂, h e₃ he₃] at hv
    have h0 : v X ≠ 0 := fun h0 => not_lt_of_ge zero_le (h0 ▸ hX)
    exact ⟨v Y / v X, by rw [h e₁ he₁, div_mul_div_comm, ← sq, ← sq, hv, sq, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero h0 h0)]⟩
  · push Not at hX
    rcases eq_or_lt_of_le ((v.map_sub X e₁).trans (max_le hX he₁)) with h1 | hlt
    · exact h1 ▸ ⟨1, by simp⟩
    · have h : ∀ e, v (e₁ - e) = 1 → v (X - e) = 1 := fun e he => by
        rw [show X - e = (X - e₁) + (e₁ - e) by ring, v.map_add_eq_of_lt_right (he.symm ▸ hlt), he]
      rw [h e₂ h12, h e₃ h13, mul_one, mul_one, sq] at hv; exact ⟨v Y, hv.symm⟩
lemma finite_support_count {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (Function.support fun w : HeightOneSpectrum (𝓞 K) =>
      (Associates.mk w.asIdeal).count (Associates.mk I).factors).Finite := by
  classical
  have hinj : Function.Injective (fun w : HeightOneSpectrum (𝓞 K) => Associates.mk w.asIdeal) := fun _ _ h => by
    rcases Associates.mk_eq_mk_iff_associated.mp h with ⟨u, hu⟩
    rw [(Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm, mul_one] at hu; exact HeightOneSpectrum.ext hu
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (Associates.factors_eq_top_iff_zero.not.mpr (Associates.mk_ne_zero.mpr hI))
  refine (((s.map Subtype.val).toFinset : Set _).toFinite.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Function.mem_support, ne_eq, ← hs] at hw
  simp only [Set.mem_preimage, mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨_, Multiset.count_ne_zero.mp (by rwa [← Associates.count_some w.associates_irreducible]), rfl⟩
lemma finite_units_sq (K : Type) [Field K] [NumberField K] : Finite ((𝓞 K)ˣ ⧸ sqSub (𝓞 K)ˣ) := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := Additive (𝓞 K)ˣ)
  let f := Fintype.linearCombination ℤ b
  have hf : Function.Surjective f := by rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hb]
  refine of_surjective
    (fun c : Fin n → Bool => QuotientGroup.mk (s := sqSub (𝓞 K)ˣ) (toMul (f (fun i => if c i then 1 else 0)))) fun c => ?_
  obtain ⟨u, rfl⟩ := mk_surjective c; obtain ⟨v, hv⟩ := hf (ofMul u)
  let q := fun i => v i / 2; let r := fun i => v i % 2
  have hv_eq : v = (2 : ℤ) • q + r := by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, r]; omega
  have hu : u = (toMul (f q)) ^ 2 * toMul (f r) := by
    have h1 := congrArg toMul hv.symm; rwa [toMul_ofMul, hv_eq, map_add, map_smul, toMul_add, toMul_zsmul] at h1
  refine ⟨fun i => (r i == 1), ?_⟩
  have hr : (fun i => if (r i == 1) then (1 : ℤ) else 0) = r := by
    ext i; dsimp only [r]; rcases Int.emod_two_eq_zero_or_one (v i) with h | h <;> simp [h]
  dsimp only; rw [hr, hu, QuotientGroup.eq]
  exact ⟨toMul (f q), by change (toMul (f q)) ^ 2 = _; rw [mul_left_comm, inv_mul_cancel, mul_one]⟩
lemma finite_KS2 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite (KS2Sub K S) := by
  classical
  let Pl := HeightOneSpectrum (𝓞 K); let FI := FractionalIdeal (𝓞 K)⁰ K; let pr : Pl → FI := fun w => w.asIdeal
  let J (r : S → Bool) : FI := ∏ w : S, pr w.1 ^ (if r w then (1 : ℤ) else 0)
  have hexp : ∀ m : ℤ, IsSquare (WithZero.exp m : WithZero (Multiplicative ℤ)) → Even m := fun m ⟨u, hu⟩ => by
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp (show u ≠ 0 from fun h => by simp [h] at hu)
    exact ⟨Multiplicative.toAdd a, by simpa [toAdd_mul] using congrArg Multiplicative.toAdd (WithZero.coe_injective hu)⟩
  have hrep : ∀ α : Kˣ, (∀ w ∉ S, IsSquare (w.valuation K (α : K))) → ∃ IR : FIˣ × (S → Bool),
      spanSingleton (𝓞 K)⁰ (α : K) = (IR.1 : FI) ^ 2 * J IR.2 := by
    intro α hev
    obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ (α : K); dsimp only at hnd
    have hn : n ≠ 0 := fun h => α.ne_zero (by simp [← hnd, h])
    have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.2
    let fc (a : 𝓞 K) (w : Pl) := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {a})).factors
    let e (w : Pl) : ℤ := (fc n w : ℤ) - fc d w
    let T := (finite_support_count (Ideal.span {n}) (by simp [hn])).toFinset ∪
      (finite_support_count (Ideal.span {(d : 𝓞 K)}) (by simp [hd])).toFinset ∪ S
    have hI : (∏ w ∈ T, pr w ^ (e w / 2)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot)
    refine ⟨(Units.mk0 _ hI, fun w => (e w.1 % 2 == 1)), ?_⟩
    have hf := finprod_heightOneSpectrum_factorization_principal_fraction (K := K) hn d
    rw [hnd] at hf; rw [← hf]
    have hr : ∀ w ∉ S, e w % 2 = 0 := fun w hw => by
      have hsq := hev w hw
      rw [← hnd, HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
        div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add] at hsq
      obtain ⟨k, hk⟩ := hexp _ hsq; dsimp only [e, fc]; omega
    rw [finprod_eq_prod_of_mulSupport_subset (fun w : Pl => pr w ^ e w) (s := T) fun w hw => by
      by_contra hnot; apply hw
      have h0 : ∀ {a : 𝓞 K} (ha : a ≠ 0), w ∉ (finite_support_count (Ideal.span {a}) (by simp [ha])).toFinset → fc a w = 0 :=
        fun _ h => by by_contra h'; exact h ((Set.Finite.mem_toFinset _).mpr h')
      simp only [T, mem_coe, mem_union, not_or] at hnot
      simp [e, h0 hn hnot.1.1, h0 hd hnot.1.2]]
    dsimp only [J]
    rw [prod_coe_sort S (fun w => pr w ^ (if (e w % 2 == 1) then (1 : ℤ) else 0)),
      prod_subset (s₁ := S) (s₂ := T) subset_union_right (fun w _ hnot => by simp [hr w hnot]),
      val_mk0, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun w _ => ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (coeIdeal_ne_zero.mpr w.ne_bot)]; congr 1
    rcases Int.emod_two_eq_zero_or_one (e w) with h | h <;> simp [h] <;> omega
  let KS2 := KS2Sub K S
  let pk (q : KS2) := choose (mk_surjective q.1)
  have hp (q : KS2) : QuotientGroup.mk (pk q) = q.1 := choose_spec (mk_surjective q.1)
  have hq (q : KS2) := hrep (pk q) (q.2 (pk q) (hp q))
  let IR (q : KS2) := choose (hq q)
  have hf (q : KS2) : spanSingleton (𝓞 K)⁰ ((pk q : Kˣ) : K) = ((IR q).1 : FI) ^ 2 * J (IR q).2 := choose_spec (hq q)
  let PSub := (toPrincipalIdeal (𝓞 K) K).range
  have : Finite (FIˣ ⧸ PSub) := of_equiv _ (ClassGroup.equiv K).toEquiv
  let Φ : KS2 → (S → Bool) × (FIˣ ⧸ PSub) := fun q => ((IR q).2, QuotientGroup.mk (IR q).1)
  have hfib : ∀ y, Finite {q : KS2 // Φ q = y} := fun y =>
    (isEmpty_or_nonempty {q : KS2 // Φ q = y}).elim (fun _ => inferInstance) fun ⟨⟨q₀, hq₀⟩⟩ => by
    have : Finite ((𝓞 K)ˣ ⧸ sqSub (𝓞 K)ˣ) := finite_units_sq K
    let inc := Units.map (algebraMap (𝓞 K) K).toMonoidHom
    let ψ : ((𝓞 K)ˣ ⧸ sqSub (𝓞 K)ˣ) → Kˣ ⧸ sqSub Kˣ := fun u => q₀.1 *
      QuotientGroup.map _ _ inc (by rintro _ ⟨v, rfl⟩; exact ⟨inc v, by simp [powMonoidHom]⟩) u
    have hs : ∀ q : {q : KS2 // Φ q = y}, ∃ u, ψ u = q.1.1 := fun ⟨q, hq⟩ => by
      have hr : (IR q).2 = (IR q₀).2 := congrArg Prod.fst (hq.trans hq₀.symm)
      obtain ⟨β, hβ⟩ : ∃ β : Kˣ, toPrincipalIdeal (𝓞 K) K β = (IR q₀).1⁻¹ * (IR q).1 :=
        QuotientGroup.eq.mp (congrArg Prod.snd (hq₀.trans hq.symm))
      let uK := pk q * (pk q₀)⁻¹ * (β ^ 2)⁻¹
      have hsp : spanSingleton (𝓞 K)⁰ (uK : K) = 1 := by
        have hJ : J (IR q₀).2 ≠ 0 := prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.1.ne_bot)
        have h1 := hf q; rw [hr] at h1
        rw [show (uK : K) = (pk q : K) * (pk q₀ : K)⁻¹ * ((β : K) ^ 2)⁻¹ by simp [uK, val_inv_eq_inv_val],
          ← spanSingleton_mul_spanSingleton, ← spanSingleton_mul_spanSingleton, ← spanSingleton_inv, ← spanSingleton_inv,
          h1, hf q₀, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hJ, mul_one, ← inv_pow, ← mul_pow,
          ← val_inv_eq_inv_val, ← val_mul, mul_comm (IR q).1, ← hβ, coe_toPrincipalIdeal, spanSingleton_pow,
          mul_inv_cancel₀ (spanSingleton_ne_zero_iff.mpr (pow_ne_zero 2 β.ne_zero))]
      have hO : ∀ x : Kˣ, spanSingleton (𝓞 K)⁰ (x : K) = 1 → ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = x :=
        fun x hx => (mem_one_iff _).mp (hx ▸ mem_spanSingleton_self _ _)
      obtain ⟨uO, huO⟩ := hO uK hsp
      obtain ⟨vO, hvO⟩ := hO uK⁻¹ (by rw [val_inv_eq_inv_val, ← spanSingleton_inv, hsp, inv_one])
      have huv : uO * vO = 1 := IsFractionRing.injective (𝓞 K) K (by simp [huO, hvO, val_inv_eq_inv_val])
      let u₁ : (𝓞 K)ˣ := ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩
      refine ⟨QuotientGroup.mk u₁, ?_⟩
      dsimp only [ψ]; rw [← hp q₀, ← hp q, QuotientGroup.map_mk, ← mk_mul, QuotientGroup.eq]
      refine ⟨β, (Units.ext ?_).symm⟩
      have hu_eq : (inc u₁ : K) = uK := huO
      simp [powMonoidHom, val_inv_eq_inv_val, hu_eq, uK]; field_simp [β.ne_zero, (pk q₀).ne_zero]
    have : Finite (Set.range ψ) := Set.finite_range ψ
    exact of_injective (fun q : {q : KS2 // Φ q = y} => (⟨q.1.1, hs q⟩ : Set.range ψ))
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : Set.range ψ → _) h))
  exact of_equiv _ (Equiv.sigmaFiberEquiv Φ)
end KS2
section WeakMW
open QuotientGroup QuotientAddGroup
lemma cubic_deg_lt {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (C a * X + C b).degree < (X ^ 3 : R[X]).degree :=
  (degree_add_le _ _).trans_lt ((max_le_max (degree_C_mul_X_le _) degree_C_le).trans_lt (by simp))
lemma sc_isEll {K : Type*} [Field K] [CharZero K] {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (sc A B K).IsElliptic := by
  refine ⟨Units.mk0 (sc A B K).Δ fun h0 => hΔ ((Int.cast_eq_zero (α := K)).mp ?_), rfl⟩
  simp only [Δ, b₂, b₄, b₆, b₈, sc, baseChange, WeierstrassCurve.map, map_zero, eq_intCast] at h0
  push_cast; linear_combination -h0 / 16
lemma sc_eq {K : Type*} [Field K] {A B : ℤ} {x y : K} :
    (sc A B K).Equation x y ↔ y ^ 2 = x ^ 3 + (A : K) * x + (B : K) := by
  simp only [equation_iff, sc, baseChange, WeierstrassCurve.map, map_zero, eq_intCast]
  constructor <;> intro h <;> linear_combination h
lemma sc_negY {K : Type*} [Field K] {A B : ℤ} (x y : K) : (sc A B K).negY x y = -y := by simp [negY, sc, baseChange]
lemma sc_addX {K : Type*} [Field K] {A B : ℤ} (x₁ x₂ ℓ : K) : (sc A B K).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by simp [addX, sc, baseChange]
lemma sc_addY {K : Type*} [Field K] {A B : ℤ} (x₁ x₂ y₁ ℓ : K) :
    (sc A B K).addY x₁ x₂ y₁ ℓ = -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) := by simp [addY, negAddY, negY, addX, sc, baseChange]
lemma sc_slope_self {K : Type*} [Field K] [DecidableEq K] {A B : ℤ} {x y : K} (hy : y ≠ -y) :
    (sc A B K).slope x x y y = (3 * x ^ 2 + (A : K)) / (2 * y) := by
  rw [slope_of_Y_ne rfl (by rw [sc_negY]; exact hy), sc_negY]
  simp only [sc, baseChange, WeierstrassCurve.map, map_zero, eq_intCast]; ring
noncomputable def descentMap {K : Type} [Field K] [DecidableEq K] {A B : ℤ} {e₁ e₂ e₃ : K}
    (hsum : e₁ + e₂ + e₃ = 0)
    (hpoly : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) :
    Pt A B K →+ Additive (Kˣ ⧸ sqSub Kˣ) := by
  let W := sc A B K; let qmk := QuotientGroup.mk (s := sqSub Kˣ)
  have hd : (e₁ - e₂) * (e₁ - e₃) ≠ 0 := mul_ne_zero (nz h12) (nz h13)
  let φ : W.Point → Kˣ ⧸ sqSub Kˣ := fun
    | .zero => 1 | .some x _ _ => if hx : x = e₁ then qmk (Units.mk0 _ hd) else qmk (Units.mk0 (x - e₁) (nz hx))
  have hsq : ∀ {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (w : K), a * b * c = w ^ 2 →
      qmk (Units.mk0 c hc) = qmk (Units.mk0 a ha) * qmk (Units.mk0 b hb) := fun {a b c} ha hb hc w hw => by
    dsimp only [qmk]; rw [← mk_mul, QuotientGroup.eq]
    have hw0 : w ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero ha hb) hc (by rw [hw, h0, zero_pow two_ne_zero])
    refine ⟨Units.mk0 (w / c) (div_ne_zero hw0 hc), Units.ext ?_⟩
    simp [powMonoidHom, val_inv_eq_inv_val]; field_simp [hc]; linear_combination -hw
  have hn : ∀ P, φ (-P) = φ P := fun | .zero => rfl | .some _ _ _ => rfl
  have h2 : ∀ P, φ P * φ P = 1 := fun P => by
    cases P with
    | zero => exact mul_one 1
    | some x _ _ =>
      dsimp only [φ, qmk]; split_ifs <;> (rw [← mk_mul, QuotientGroup.eq_one_iff]; exact ⟨_, by rw [powMonoidHom_apply, sq]⟩)
  have hy0 : ∀ {y} (h : W.Nonsingular e₁ y), y = 0 := fun h => by have := sc_eq.mp h.left; rw [hpoly e₁] at this; simpa using this
  have he1 : ∀ {x₁ y₁ x₂ y₂} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂), x₁ = e₁ →
      φ (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = φ (.some x₁ y₁ h₁) * φ (.some x₂ y₂ h₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ hx1; subst x₁
    by_cases hx2 : x₂ = e₁
    · subst x₂; rw [add_of_Y_eq rfl (by rw [sc_negY, hy0 h₁, hy0 h₂, neg_zero]),
        show φ (.some e₁ y₁ h₁) = φ (.some e₁ y₂ h₂) by simp [φ], h2 (.some e₁ y₂ h₂)]
    · have hxy : ¬(e₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun ⟨a, _⟩ => hx2 a.symm
      rw [add_some hxy]; set x₃ := W.addX e₁ x₂ (W.slope e₁ x₂ y₁ y₂)
      have hp : (x₂ - e₁) * (x₃ - e₁) = (e₁ - e₂) * (e₁ - e₃) := by
        have hs : W.slope e₁ x₂ y₁ y₂ = y₂ / (x₂ - e₁) := by
          rw [slope_of_X_ne (Ne.symm hx2), hy0 h₁]; field_simp [nz hx2, nz (Ne.symm hx2)]; ring
        have h2y : y₂ ^ 2 = (x₂ - e₁) * (x₂ - e₂) * (x₂ - e₃) := by rw [← hpoly, ← sc_eq.mp h₂.left]
        dsimp only [x₃]; rw [sc_addX, hs]; field_simp [nz hx2]; rw [h2y, show e₃ = -(e₁ + e₂) by linear_combination hsum]; ring
      have hx3 : x₃ ≠ e₁ := fun h => hd (by rw [← hp, h, sub_self, mul_zero])
      dsimp only [φ]; rw [dif_pos rfl, dif_neg hx2, dif_neg hx3]
      exact hsq hd (nz hx2) (nz hx3) ((e₁ - e₂) * (e₁ - e₃)) (by rw [mul_assoc, hp, sq])
  have hmul : ∀ P Q, φ (P + Q) = φ P * φ Q := fun P Q => by
    cases P with
    | zero => rw [← Point.zero_def, zero_add]; exact (one_mul (φ Q)).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rw [← Point.zero_def, add_zero]; exact (mul_one (φ (.some x₁ y₁ h₁))).symm
      | some x₂ y₂ h₂ =>
        by_cases hx1 : x₁ = e₁
        · exact he1 h₁ h₂ hx1
        · by_cases hx2 : x₂ = e₁
          · rw [add_comm, he1 h₂ h₁ hx2, mul_comm]
          · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
            · rcases hxy with ⟨rfl, hy⟩
              rw [add_of_Y_eq rfl hy, show φ (.some x₁ y₁ h₁) = φ (.some x₁ y₂ h₂) by simp [φ], h2 (.some x₁ y₂ h₂)]
            · set ℓ := W.slope x₁ x₂ y₁ y₂; set x₃ := W.addX x₁ x₂ ℓ; set y₃ := W.addY x₁ x₂ y₁ ℓ
              set P₁ : W.Point := .some x₁ y₁ h₁; set P₂ : W.Point := .some x₂ y₂ h₂
              let h₃ := nonsingular_add h₁ h₂ hxy; have ha : P₁ + P₂ = .some x₃ y₃ h₃ := add_some hxy
              by_cases hx3 : x₃ = e₁
              · have h1 := he1 ((nonsingular_neg x₃ y₃).mpr h₃) h₁ hx3
                rw [show Point.some x₃ (W.negY x₃ y₃) _ = -(P₁ + P₂) by rw [ha]; rfl,
                  show -(P₁ + P₂) + P₁ = -P₂ by abel, hn, hn] at h1
                rw [← mul_one (φ (P₁ + P₂)), ← h2 P₁, ← mul_assoc, ← h1, mul_comm]
              · rw [ha]; dsimp only [P₁, P₂, φ]; rw [dif_neg hx1, dif_neg hx2, dif_neg hx3]
                refine hsq (nz hx1) (nz hx2) (nz hx3) (ℓ * (e₁ - x₁) + y₁) ?_
                have hp := congrArg (Polynomial.eval e₁) (W.addPolynomial_slope h₁.left h₂.left hxy)
                have he0 : e₁ ^ 3 + (A : K) * e₁ + (B : K) = 0 := by rw [hpoly e₁]; ring
                dsimp only [ℓ, x₃]
                simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, W,
                  baseChange, WeierstrassCurve.map, map_zero, eq_intCast,
                  eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_X, eval_C, zero_mul, add_zero] at hp ⊢
                linear_combination -hp - he0
  exact ⟨⟨fun P => ofMul (φ P), rfl⟩, fun P Q => by change ofMul (φ (P + Q)) = ofMul (φ P * φ Q); rw [hmul]⟩
lemma ker_descent_two_smul {K : Type} [Field K] [CharZero K] [DecidableEq K] {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {e₁ e₂ e₃ : K} (hsum : e₁ + e₂ + e₃ = 0)
    (he2 : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : K))
    (hpoly : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (P : Pt A B K)
    (hφ1 : descentMap hsum hpoly h12 h13 P = 0)
    (hφ2 : descentMap (by linear_combination hsum) (fun x => by rw [hpoly x]; ring) h12.symm h23 P = 0) :
    ∃ Q : Pt A B K, (2 : ℕ) • Q = P := by
  let W := sc A B K; have : W.IsElliptic := sc_isEll hΔ
  cases P with
  | zero => exact ⟨0, by change (2 : ℕ) • (0 : W.Point) = 0; simp⟩
  | some x y hP =>
    have heq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by rw [← hpoly, ← sc_eq.mp hP.left]
    have hsq : ∀ {a : K} (ha : a ≠ 0), ofMul (QuotientGroup.mk (s := sqSub Kˣ) (Units.mk0 a ha)) = 0 →
        ∃ w : K, w ^ 2 = a ∧ w ≠ 0 := fun ha h0 => by
      have h1 : QuotientGroup.mk (s := sqSub Kˣ) (Units.mk0 _ ha) = 1 := h0
      rw [QuotientGroup.eq_one_iff] at h1; obtain ⟨u, hu⟩ := h1
      exact ⟨u, by simpa [powMonoidHom] using congrArg Units.val hu, u.ne_zero⟩
    have hw : ∃ a b c : K, a ^ 2 = x - e₁ ∧ b ^ 2 = x - e₂ ∧ c ^ 2 = x - e₃ ∧ a * b * c = y := by
      by_cases hx1 : x = e₁
      · subst x; have hy : y = 0 := by simpa using heq
        obtain ⟨u, hu, _⟩ := hsq (mul_ne_zero (nz h12) (nz h13)) (by simpa [descentMap] using hφ1)
        obtain ⟨b, hb, hne⟩ := hsq (nz h12) (by simpa [descentMap, dif_neg h12] using hφ2)
        exact ⟨0, b, u / b, by ring, hb, by field_simp [hne]; linear_combination hu - (e₁ - e₃) * hb, by simp [hy]⟩
      · by_cases hx2 : x = e₂
        · subst x; have hy : y = 0 := by simpa using heq
          obtain ⟨a, ha, hne⟩ := hsq (nz h12.symm) (by simpa [descentMap, dif_neg h12.symm] using hφ1)
          obtain ⟨u, hu, _⟩ := hsq (mul_ne_zero (nz h12.symm) (nz h23)) (by simpa [descentMap] using hφ2)
          exact ⟨a, 0, u / a, ha, by ring, by field_simp [hne]; linear_combination hu - (e₂ - e₃) * ha, by simp [hy]⟩
        · obtain ⟨a, ha, h1n⟩ := hsq (nz hx1) (by simpa [descentMap, dif_neg hx1] using hφ1)
          obtain ⟨b, hb, h2n⟩ := hsq (nz hx2) (by simpa [descentMap, dif_neg hx2] using hφ2)
          exact ⟨a, b, y / (a * b), ha, hb,
            by field_simp [h1n, h2n]; linear_combination heq - (x - e₂) * (x - e₃) * ha - a ^ 2 * (x - e₃) * hb,
            by field_simp [h1n, h2n]⟩
    obtain ⟨a, b, c, ha, hb, hc, habc⟩ := hw
    let xQ := a * b + a * c + b * c + x; let yQ := (a + b) * (a + c) * (b + c)
    have hns : W.Nonsingular xQ yQ := W.equation_iff_nonsingular.mp <| by
      rw [sc_eq, hpoly, show xQ - e₁ = (a + b) * (a + c) by linear_combination -ha,
        show xQ - e₂ = (b + a) * (b + c) by linear_combination -hb,
        show xQ - e₃ = (c + a) * (c + b) by linear_combination -hc]; dsimp [yQ]; ring
    have hy : yQ ≠ 0 := by
      have hne : ∀ {u v r s : K}, u ^ 2 = x - r → v ^ 2 = x - s → r ≠ s → u + v ≠ 0 :=
        fun {u v _ _} hu hv hrs h0 => hrs (by linear_combination hu - hv - (u - v) * h0)
      exact mul_ne_zero (mul_ne_zero (hne ha hb h12) (hne ha hc h13)) (hne hb hc h23)
    have hyn : yQ ≠ -yQ := fun h0 => hy (mul_left_cancel₀ two_ne_zero (by linear_combination h0))
    have hxy : ¬(xQ = xQ ∧ yQ = W.negY xQ yQ) := fun ⟨_, h⟩ => hyn (by rwa [sc_negY] at h)
    have hsl : W.slope xQ xQ yQ yQ = a + b + c := by
      rw [sc_slope_self hyn, div_eq_iff (mul_ne_zero two_ne_zero hy)]
      have h3x : 3 * x = a ^ 2 + b ^ 2 + c ^ 2 := by linear_combination hsum - ha - hb - hc
      dsimp only [xQ, yQ]; rw [← he2, show e₁ = x - a ^ 2 by linear_combination ha,
        show e₂ = x - b ^ 2 by linear_combination hb, show e₃ = x - c ^ 2 by linear_combination hc]
      linear_combination (2 * x + 2 * (a * b + a * c + b * c)) * h3x
    refine ⟨.some xQ yQ hns, ?_⟩
    rw [two_nsmul, add_some hxy, Point.some.injEq, hsl]
    have hx : (a + b + c) ^ 2 - xQ - xQ = x := by dsimp [xQ]; linear_combination ha + hb + hc - hsum
    exact ⟨by rw [sc_addX]; exact hx, by rw [sc_addY, hx]; dsimp [xQ, yQ]; linear_combination habc⟩
lemma finite_two_tors {K : Type} [Field K] [CharZero K] [DecidableEq K] {A B : ℤ} {e₁ e₂ e₃ : K}
    (hpoly : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃)) :
    Finite {T : Pt A B K // (2 : ℕ) • T = 0} := by
  let f : {T : Pt A B K // (2 : ℕ) • T = 0} → Option (Fin 3) := fun ⟨T, _⟩ =>
    match T with | .zero => none | .some x _ _ => if x = e₁ then some 0 else if x = e₂ then some 1 else some 2
  refine of_injective f fun ⟨T₁, h1⟩ ⟨T₂, h2⟩ hf => ?_
  have hy0 : ∀ {x y : K} (h : (sc A B K).Nonsingular x y),
      (2 : ℕ) • Point.some x y h = 0 → y = 0 ∧ (x = e₁ ∨ x = e₂ ∨ x = e₃) := fun {x y} h ht => by
    rw [two_nsmul] at ht
    have hn : y = -y := by by_contra hne; rw [add_some (fun ⟨_, hy⟩ => hne (by rwa [sc_negY] at hy))] at ht; exact Point.some_ne_zero _ ht
    have hy : y = 0 := mul_left_cancel₀ two_ne_zero (by linear_combination hn)
    have hc : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by rw [← hpoly, ← sc_eq.mp h.left, hy, zero_pow two_ne_zero]
    simp only [mul_eq_zero, sub_eq_zero, or_assoc] at hc; exact ⟨hy, hc⟩
  cases T₁ with
  | zero => cases T₂ with | zero => rfl | some _ _ _ => dsimp [f] at hf; split_ifs at hf
  | some x₁ y₁ s1 =>
    cases T₂ with
    | zero => dsimp [f] at hf; split_ifs at hf
    | some x₂ y₂ s2 =>
      obtain ⟨hy1, hx1⟩ := hy0 s1 h1; obtain ⟨hy2, hx2⟩ := hy0 s2 h2
      have hxeq : x₁ = x₂ := by
        dsimp [f] at hf; by_cases a1 : x₁ = e₁ <;> by_cases a2 : x₂ = e₁ <;> by_cases b1 : x₁ = e₂ <;> by_cases b2 : x₂ = e₂ <;> simp_all
      exact Subtype.ext (by simp [hxeq, hy1, hy2])
lemma weak_mw_aux {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : Type) [Field K] [DecidableEq K] [Algebra ℚ K]
    [IsSplittingField ℚ K (X ^ 3 + C (A : ℚ) * X + C (B : ℚ))] :
    Finite (Pt A B ℚ ⧸ twoSub (Pt A B ℚ)) := by
  let f : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ); let am := algebraMap ℚ K
  have hm : f.Monic := by simpa [f, add_assoc] using (monic_X_pow 3).add_of_left (cubic_deg_lt (A : ℚ) B)
  have hd : f.natDegree = 3 := by
    have : f.degree = (X ^ 3 : ℚ[X]).degree := by
      rw [show f = X ^ 3 + (C (A : ℚ) * X + C (B : ℚ)) by ring, degree_add_eq_left_of_degree_lt (cubic_deg_lt (A : ℚ) B)]
    rw [← natDegree_X_pow (R := ℚ) 3]; exact natDegree_eq_of_degree_eq this
  have hF : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K f
  have hC : CharZero K := charZero_of_injective_algebraMap am.injective
  have : NumberField K := @NumberField.mk K _ hC (Subsingleton.elim (inferInstance : Algebra ℚ K) DivisionRing.toRatAlgebra ▸ hF)
  have : Normal ℚ K := Normal.of_isSplittingField (F := ℚ) (E := K) f
  have : IsGalois ℚ K := ⟨⟩
  have hs : (f.map am).Splits := IsSplittingField.splits K f
  have hc : (f.map am).roots.card = 3 := by rw [← hs.natDegree_eq_card_roots, natDegree_map_eq_of_injective am.injective, hd]
  obtain ⟨l, hl⟩ := Quotient.exists_rep (f.map am).roots
  have hln : l.length = 3 := by simpa [Multiset.coe_card, hc] using congrArg Multiset.card hl
  rcases l with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _ | _⟩⟩⟩ <;> simp at hln
  have hf : f.map am = (X - C e₁) * (X - C e₂) * (X - C e₃) := by rw [hs.eq_prod_roots_of_monic (hm.map _), ← hl]; simp [mul_assoc]
  have hp : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃) := fun x => by
    simpa [f, am] using congrArg (eval x) hf
  have h1 : e₁ + e₂ + e₃ = 0 := mul_left_cancel₀ two_ne_zero (by linear_combination hp 1 + hp (-1) - 2 * hp 0)
  have h2 : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : K) := mul_left_cancel₀ two_ne_zero (by linear_combination hp (-1) - hp 1)
  have h3 : e₁ * e₂ * e₃ = -(B : K) := by linear_combination hp 0
  have hD : ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 = -((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : K) := by
    push_cast; rw [← h2, show (B : K) = -(e₁ * e₂ * e₃) by linear_combination h3, show e₃ = -(e₁ + e₂) by linear_combination h1]; ring
  have hDn : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := fun h0 => hΔ <| Int.cast_eq_zero.mp <| by
    rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero] at hD; exact hD
  have ⟨h12, h13, h23⟩ : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ :=
    ⟨fun h => hDn (by simp [h]), fun h => hDn (by simp [h]), fun h => hDn (by simp [h])⟩
  have hi : ∀ e : K, e ^ 3 + (A : K) * e + (B : K) = 0 → IsIntegral ℤ e := fun e he =>
    ⟨X ^ 3 + C A * X + C B, by simpa [add_assoc] using (monic_X_pow (R := ℤ) 3).add_of_left (cubic_deg_lt A B),
      by rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, eval₂_C]; simpa using he⟩
  let e₁O : 𝓞 K := ⟨e₁, hi e₁ (by rw [hp]; ring)⟩
  let e₂O : 𝓞 K := ⟨e₂, hi e₂ (by rw [hp]; ring)⟩
  let e₃O : 𝓞 K := ⟨e₃, hi e₃ (by rw [hp]; ring)⟩
  let D₀ : 𝓞 K := (e₁O - e₂O) * (e₁O - e₃O) * (e₂O - e₃O)
  have h0 : D₀ ≠ 0 := fun h => hDn (by have := congrArg (algebraMap (𝓞 K) K) h; simp only [D₀, map_zero, map_mul, map_sub] at this; exact this)
  let Pl := HeightOneSpectrum (𝓞 K); let v (w : Pl) := w.valuation K
  let S := (finite_support_count (Ideal.span {D₀}) (by simp [h0])).toFinset
  have hle (z : 𝓞 K) w : v w z ≤ 1 := w.valuation_le_one z
  have hvd : ∀ w ∉ S, v w (e₁ - e₂) = 1 ∧ v w (e₁ - e₃) = 1 ∧ v w (e₂ - e₃) = 1 := fun w hw => by
    have hk : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {D₀})).factors = 0 := by
      by_contra hne; exact hw ((Set.Finite.mem_toFinset _).mpr hne)
    have hpr : v w (e₁ - e₂) * v w (e₁ - e₃) * v w (e₂ - e₃) = 1 := by
      rw [← map_mul, ← map_mul]; change w.valuation K (algebraMap (𝓞 K) K D₀) = 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_if_neg h0, hk]; simp
    have eq1 : ∀ {a b : WithZero (Multiplicative ℤ)}, a ≤ 1 → b ≤ 1 → a * b = 1 → a = 1 := fun ha hb hab =>
      le_antisymm ha (le_of_not_gt fun hlt => ne_of_lt (lt_of_le_of_lt ((mul_le_mul' le_rfl hb).trans_eq (mul_one _)) hlt) hab)
    have l12 := hle (e₁O - e₂O) w; have l13 := hle (e₁O - e₃O) w; have l23 := hle (e₂O - e₃O) w
    exact ⟨eq1 l12 (mul_le_one' l13 l23) (by rwa [← mul_assoc]),
      eq1 l13 (mul_le_one' l12 l23) (by rwa [mul_left_comm, ← mul_assoc]),
      eq1 l23 (mul_le_one' l12 l13) (by rwa [mul_comm])⟩
  let qmk := QuotientGroup.mk (s := sqSub Kˣ)
  have h1' : e₂ + e₁ + e₃ = 0 := by linear_combination h1
  have hp' : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₂) * (x - e₁) * (x - e₃) := fun x => by rw [hp x]; ring
  let φ₁ := descentMap (K := K) h1 hp h12 h13; let φ₂ := descentMap (K := K) h1' hp' h12.symm h23
  have hm' : ∀ {a b c : K} (ha : ∀ w, v w a ≤ 1) (hb : ∀ w, v w b ≤ 1) (hc : ∀ w, v w c ≤ 1)
      (hs : a + b + c = 0) (hp' : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - a) * (x - b) * (x - c))
      (hab : a ≠ b) (hac : a ≠ c) (hva : ∀ w ∉ S, v w (a - b) = 1 ∧ v w (a - c) = 1)
      (P : Pt A B K) (α : Kˣ), qmk α = toMul (descentMap hs hp' hab hac P) → ∀ w ∉ S, IsSquare (v w α) := by
    intro a b c ha hb hc hs hp' hab hac hva P α hα w hw
    have hsq : ∀ {β : Kˣ}, qmk α = qmk β → IsSquare (v w β) → IsSquare (v w α) := fun {β} hq ⟨u, hu⟩ => by
      obtain ⟨t, ht⟩ := QuotientGroup.eq.mp hq
      have h2' : (α : K) = β * ((t : K)⁻¹) ^ 2 := by
        have : α = β * t⁻¹ ^ 2 := by rw [inv_pow, ← show α⁻¹ * β = t ^ 2 from ht.symm]; group
        simpa [val_inv_eq_inv_val] using congrArg Units.val this
      exact ⟨u * (v w t)⁻¹, by rw [h2', map_mul, map_pow, map_inv₀, hu, sq]; simp only [mul_assoc, mul_left_comm]⟩
    cases P with
    | zero => exact hsq (show qmk α = qmk (1 : Kˣ) from hα) ⟨1, by simp⟩
    | some x y hP =>
      change qmk α = (if hx : x = a then qmk (Units.mk0 ((a - b) * (a - c)) _) else qmk (Units.mk0 (x - a) (nz hx))) at hα
      obtain ⟨ha1, ha2⟩ := hva w hw
      split_ifs at hα with hx
      · exact hsq hα (by rw [val_mk0, map_mul, ha1, ha2, mul_one]; exact ⟨1, by simp⟩)
      · exact hsq hα (by rw [val_mk0]; exact isSquare_val_cubic (v w) (ha w) (hb w) (hc w) ha1 ha2 (by rw [← hp', ← sc_eq.mp hP.left]))
  have hφ1 := hm' (hle e₁O) (hle e₂O) (hle e₃O) h1 hp h12 h13 (fun w hw => ⟨(hvd w hw).1, (hvd w hw).2.1⟩)
  have hφ2 := hm' (a := e₂) (b := e₁) (c := e₃) (hle e₂O) (hle e₁O) (hle e₃O) h1' hp' h12.symm h23
    (fun w hw => ⟨by rw [← neg_sub, Valuation.map_neg, (hvd w hw).1], (hvd w hw).2.2⟩)
  let twoK := twoSub (Pt A B K); let φ := φ₁.prod φ₂
  have h2K : twoK = φ.ker := by
    ext P; simp [twoK, twoSub, φ, Prod.ext_iff]
    constructor
    · rintro ⟨R, rfl⟩
      have h2z : ∀ ψ : Pt A B K →+ Additive (Kˣ ⧸ sqSub Kˣ), ψ ((2 : ℕ) • R) = 0 := fun ψ => by
        rw [map_nsmul]; apply toMul.injective; rw [toMul_nsmul, toMul_zero]
        obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (toMul (ψ R))
        rw [← hu, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨u, rfl⟩
      exact ⟨h2z φ₁, h2z φ₂⟩
    · rintro ⟨ha, hb⟩; exact ker_descent_two_smul hΔ h1 h2 hp h12 h13 h23 P ha hb
  have : Finite (KS2Sub K S) := finite_KS2 K S
  have : Finite φ.range := of_injective (fun x : φ.range =>
    ((⟨toMul x.1.1, by obtain ⟨P, hP⟩ := x.2; rw [← (Prod.ext_iff.mp hP).1]; exact hφ1 P⟩,
      ⟨toMul x.1.2, by obtain ⟨P, hP⟩ := x.2; rw [← (Prod.ext_iff.mp hP).2]; exact hφ2 P⟩) : KS2Sub K S × KS2Sub K S))
    fun _ _ h => Subtype.ext (Prod.ext (toMul.injective (congrArg (fun p => p.1.1) h)) (toMul.injective (congrArg (fun p => p.2.1) h)))
  have hK : Finite (Pt A B K ⧸ twoK) := h2K ▸ of_equiv _ (quotientKerEquivRange φ).symm.toEquiv
  let twoQ := twoSub (Pt A B ℚ); let ι : Pt A B ℚ →+ Pt A B K := Point.baseChange ℚ K
  let qm := QuotientAddGroup.map twoQ twoK ι (by rintro _ ⟨P, rfl⟩; exact ⟨ι P, (map_nsmul ι 2 P).symm⟩)
  let T2 := {T : Pt A B K // (2 : ℕ) • T = 0}
  have : Finite T2 := finite_two_tors hp
  have : Finite (K ≃ₐ[ℚ] K) := of_injective (fun σ : K ≃ₐ[ℚ] K => σ.toAlgHom) (fun _ _ h => AlgEquiv.ext (AlgHom.congr_fun h))
  have hker : Finite qm.ker := by
    have hpk : ∀ c : qm.ker, ∃ p : Pt A B ℚ × Pt A B K, QuotientAddGroup.mk p.1 = c.1 ∧ (2 : ℕ) • p.2 = ι p.1 := fun ⟨c, hc⟩ => by
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨Q, hQ⟩ := QuotientAddGroup.eq.mp (show QuotientAddGroup.mk (s := twoK) (ι P) = QuotientAddGroup.mk 0 from hc)
      exact ⟨(P, -Q), rfl, by rw [smul_neg, show (2 : ℕ) • Q = -ι P from by simpa using hQ, neg_neg]⟩
    let PQ := fun c => choose (hpk c); have hPQ := fun c => choose_spec (hpk c)
    let σp : (K ≃ₐ[ℚ] K) → Pt A B K →+ Pt A B K := fun σ => Point.map σ.toAlgHom
    refine of_injective (fun c (σ : K ≃ₐ[ℚ] K) =>
      (⟨σp σ (PQ c).2 - (PQ c).2, by rw [smul_sub, ← map_nsmul, (hPQ c).2, Point.map_baseChange, sub_self]⟩ : T2))
      fun c₁ c₂ h => ?_
    set P1 := (PQ c₁).1; set P2 := (PQ c₂).1; set Q1 := (PQ c₁).2; set Q2 := (PQ c₂).2
    have hfx : ∀ σ, σp σ (Q1 - Q2) = Q1 - Q2 := fun σ => by
      have hσ : σp σ Q1 - Q1 = σp σ Q2 - Q2 := congrArg (fun g => (g σ).1) h
      rw [map_sub, ← sub_eq_zero, ← sub_eq_zero.mpr hσ]; abel
    have hR : ∃ R : Pt A B ℚ, ι R = Q1 - Q2 := by
      cases hD : Q1 - Q2 with
      | zero => exact ⟨0, rfl⟩
      | some x y hxy =>
        have hg : ∀ z, (∀ σ : K ≃ₐ[ℚ] K, σ z = z) → ∃ z₀ : ℚ, am z₀ = z :=
          fun z hz => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) z).mpr hz
        obtain ⟨x₀, hx₀⟩ := hg x fun σ => by have := hfx σ; simp [σp, hD, Point.map_some] at this; exact this.1
        obtain ⟨y₀, hy₀⟩ := hg y fun σ => by have := hfx σ; simp [σp, hD, Point.map_some] at this; exact this.2
        have hns := ((scZ A B).baseChange_nonsingular (Algebra.ofId ℚ K).injective x₀ y₀).mp (hx₀.symm ▸ hy₀.symm ▸ hxy)
        exact ⟨.some x₀ y₀ hns, by rw [Point.map_some, Point.some.injEq]; exact ⟨hx₀, hy₀⟩⟩
    obtain ⟨R, hR⟩ := hR
    have hP : P1 - P2 = (2 : ℕ) • R := Point.map_injective (Algebra.ofId ℚ K) (by
      change ι _ = ι _; rw [map_sub, map_nsmul, hR, smul_sub, (hPQ c₁).2, (hPQ c₂).2])
    exact Subtype.ext <| by
      rw [← (hPQ c₁).1, ← (hPQ c₂).1, QuotientAddGroup.eq]
      exact ⟨-R, by change (2 : ℕ) • (-R) = -P1 + P2; rw [smul_neg, ← hP]; abel⟩
  have hfb : ∀ y, Finite {x // qm x = y} := fun y =>
    (isEmpty_or_nonempty {x // qm x = y}).elim (fun _ => inferInstance) fun ⟨⟨x₀, hx₀⟩⟩ =>
    of_injective (fun x : {x // qm x = y} => (⟨x.1 - x₀, by simp [map_sub, x.2, hx₀]⟩ : qm.ker))
      fun _ _ h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  exact of_equiv _ (Equiv.sigmaFiberEquiv qm)
lemma weak_mw_short {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Finite (Pt A B ℚ ⧸ twoSub (Pt A B ℚ)) := by
  classical
  let f : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ)
  exact @weak_mw_aux A B hΔ f.SplittingField _ _ _ (IsSplittingField.splittingField f)
end WeakMW
section HeightDescent
open Int (natAbs natAbs_mul natAbs_pow natAbs_add_le natAbs_sub_le)
open Nat (le_mul_of_pos_left le_mul_of_pos_right mul_le_mul_left mul_le_mul_right pow_le_pow_left)
@[local simp] lemma na_mul (a b : ℤ) : (a * b).natAbs = a.natAbs * b.natAbs := natAbs_mul a b
@[local simp] lemma na_pow (a : ℤ) (n : ℕ) : (a ^ n).natAbs = a.natAbs ^ n := natAbs_pow a n
@[local simp] lemma na_neg (a : ℤ) : (-a).natAbs = a.natAbs := Int.natAbs_neg a
def H {A B : ℤ} : Pt A B ℚ → ℕ | .zero => 1 | .some x _ _ => max x.num.natAbs x.den
lemma H_zero {A B : ℤ} : H (0 : Pt A B ℚ) = 1 := rfl
lemma H_some {A B : ℤ} {x y : ℚ} (h : (sc A B ℚ).Nonsingular x y) : H (.some x y h) = max x.num.natAbs x.den := rfl
lemma H_pos {A B : ℤ} (P : Pt A B ℚ) : 0 < H P := by cases P with | zero => exact zero_lt_one | some x _ _ => exact lt_of_lt_of_le x.pos (le_max_right _ _)
lemma na_add3 (a b c : ℤ) : (a + b + c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs :=
  (natAbs_add_le _ _).trans (Nat.add_le_add_right (natAbs_add_le _ _) _)
lemma na_sub3 (a b c : ℤ) : (a + b - c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs :=
  (natAbs_sub_le _ _).trans (Nat.add_le_add_right (natAbs_add_le _ _) _)
lemma rat_div_gcd {N D : ℤ} (hD : D ≠ 0) :
    N.natAbs = Int.gcd N D * ((N : ℚ) / (D : ℚ)).num.natAbs ∧
    D.natAbs = Int.gcd N D * ((N : ℚ) / (D : ℚ)).den := by
  set q : ℚ := (N : ℚ) / (D : ℚ)
  obtain ⟨c, hcN, hcD⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den N hD
  have hN : N.natAbs = c.natAbs * q.num.natAbs := by simpa using congrArg natAbs hcN
  have hD' : D.natAbs = c.natAbs * q.den := by simpa using congrArg natAbs hcD
  have hg : Int.gcd N D = c.natAbs := by rw [Int.gcd, hN, hD', Nat.gcd_mul_left, q.reduced, mul_one]
  exact ⟨hg.symm ▸ hN, hg.symm ▸ hD'⟩
lemma rat_h_div_le {N D : ℤ} (hD : D ≠ 0) :
    max ((N : ℚ) / (D : ℚ)).num.natAbs ((N : ℚ) / (D : ℚ)).den ≤ max N.natAbs D.natAbs := by
  obtain ⟨h1, h2⟩ := rat_div_gcd hD
  have hg : 0 < Int.gcd N D := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hD)
  exact max_le_max ((le_mul_of_pos_left _ hg).trans_eq h1.symm) ((le_mul_of_pos_left _ hg).trans_eq h2.symm)
lemma finite_H_le {A B : ℤ} (M : ℕ) : {P : Pt A B ℚ | H P ≤ M}.Finite := by
  let f : {P : Pt A B ℚ // H P ≤ M} → Option (Fin (2 * M + 1) × Fin (M + 1) × Bool) :=
    fun ⟨P, hP⟩ => match P with
      | .zero => none
      | .some x y _ =>
        have := le_trans (le_max_left _ _) hP; have := le_trans (le_max_right _ _) hP
        some (⟨(x.num + (M : ℤ)).toNat, by omega⟩, ⟨x.den, by omega⟩, decide (0 ≤ y))
  exact Set.finite_coe_iff.mp <| of_injective f fun ⟨P₁, h1⟩ ⟨P₂, h2⟩ hf => by
    cases P₁ with
    | zero => cases P₂ with | zero => rfl | some _ _ _ => simp [f] at hf
    | some x₁ y₁ s1 =>
      cases P₂ with
      | zero => simp [f] at hf
      | some x₂ y₂ s2 =>
        simp only [f, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hf
        obtain ⟨hn, hd, hb⟩ := hf
        change max _ _ ≤ M at h1 h2; have := (le_max_left _ _).trans h1; have := (le_max_left _ _).trans h2
        have hx : x₁ = x₂ := Rat.ext (by omega) hd
        have hy : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp
          (show y₁ ^ 2 = y₂ ^ 2 by rw [sc_eq.mp s1.left, sc_eq.mp s2.left, hx])).elim id fun h => by
          by_cases hp : 0 ≤ y₁
          · have := decide_eq_true_iff.mp (by rw [← hb, decide_eq_true hp]); linarith
          · have := decide_eq_false_iff_not.mp (by rw [← hb, decide_eq_false hp]); linarith
        exact Subtype.ext (by simp [hx, hy])
lemma rat_coord_repr {A B : ℤ} {x y : ℚ} (h : (sc A B ℚ).Nonsingular x y) :
    ∃ (u r : ℤ) (d : ℕ), 0 < d ∧ x = (u : ℚ) / (d : ℚ) ^ 2 ∧ y = (r : ℚ) / (d : ℚ) ^ 3 ∧
      u.natAbs ≤ H (.some x y h) ∧ d ^ 2 ≤ H (.some x y h) ∧
      r.natAbs ^ 2 ≤ (1 + A.natAbs + B.natAbs) * (H (.some x y h)) ^ 3 := by
  set u := x.num; set v := x.den; set r := y.num; set s := y.den; have hvp : 0 < v := x.pos
  have hc : r ^ 2 * (v : ℤ) ^ 3 = (s : ℤ) ^ 2 * (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3) := by
    have heq := sc_eq.mp h.left; rw [← Rat.num_div_den x, ← Rat.num_div_den y] at heq
    have hq : (r : ℚ) ^ 2 * (v : ℚ) ^ 3 = (s : ℚ) ^ 2 * ((u : ℚ) ^ 3 + A * u * v ^ 2 + B * v ^ 3) := by
      field_simp [cast_ne hvp, cast_ne y.pos] at heq; linear_combination heq
    exact_mod_cast hq
  have hn : r.natAbs ^ 2 * v ^ 3 = s ^ 2 * (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3).natAbs := by
    simpa using congrArg natAbs hc
  have hs2 : s ^ 2 ∣ v ^ 3 := ((y.reduced.pow_left 2).pow_right 2).symm.dvd_of_dvd_mul_left ⟨_, hn⟩
  have hv3 : v ^ 3 ∣ s ^ 2 := by
    have hcp : Nat.Coprime v (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3).natAbs :=
      Nat.coprime_of_dvd' fun p hp hpv hp2 => by
        have hpu3 : (p : ℤ) ∣ u ^ 3 := by
          rw [show u ^ 3 = (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3) - v * (A * u * v + B * (v : ℤ) ^ 2) by ring]
          exact dvd_sub (Int.natCast_dvd.mpr hp2) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpv) _)
        exact Nat.dvd_trans (Nat.dvd_gcd (hp.dvd_of_dvd_pow (by simpa using Int.natCast_dvd.mp hpu3)) hpv) (by rw [x.reduced])
    exact (hcp.pow_left 3).dvd_of_dvd_mul_right ⟨r.natAbs ^ 2, by rw [← hn, mul_comm]⟩
  have hsv : s ^ 2 = v ^ 3 := Nat.dvd_antisymm hs2 hv3
  obtain ⟨d, hd⟩ : v ∣ s := (Nat.pow_dvd_pow_iff two_ne_zero).mp (hsv ▸ ⟨v, by ring⟩)
  have hv : v = d ^ 2 := (Nat.mul_left_cancel (pow_pos hvp 2) (by rw [← mul_pow, ← hd, hsv]; ring)).symm
  have hs : s = d ^ 3 := by rw [hd, hv]; ring
  have hdp : 0 < d := Nat.pos_of_ne_zero fun h0 => hvp.ne' (by rw [hv, h0]; norm_num)
  have hr2 : r ^ 2 = u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3 := by
    rw [show (s : ℤ) ^ 2 = (v : ℤ) ^ 3 by exact_mod_cast hsv] at hc
    exact mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hvp.ne')) (by linear_combination hc)
  set M := H (.some x y h); have huM : u.natAbs ≤ M := le_max_left _ _; have hvM : v ≤ M := le_max_right _ _
  have hr : r.natAbs ^ 2 ≤ (1 + A.natAbs + B.natAbs) * M ^ 3 := calc
    r.natAbs ^ 2 = (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3).natAbs := by rw [← hr2, natAbs_pow]
    _ ≤ u.natAbs ^ 3 + A.natAbs * u.natAbs * v ^ 2 + B.natAbs * v ^ 3 := (na_add3 _ _ _).trans_eq (by simp)
    _ ≤ M ^ 3 + A.natAbs * M * M ^ 2 + B.natAbs * M ^ 3 := by gcongr
    _ = (1 + A.natAbs + B.natAbs) * M ^ 3 := by ring
  refine ⟨u, r, d, hdp, ?_, ?_, huM, hv ▸ hvM, hr⟩
  · rw [← Rat.num_div_den x, show (x.den : ℚ) = (d : ℚ) ^ 2 by exact_mod_cast hv]
  · rw [← Rat.num_div_den y, show (y.den : ℚ) = (d : ℚ) ^ 3 by exact_mod_cast hs]
lemma height_add_le {A B : ℤ} (Q : Pt A B ℚ) :
    ∃ C : ℕ, 0 < C ∧ ∀ P : Pt A B ℚ, H (P + Q) ≤ C * (H P) ^ 2 := by
  let W := sc A B ℚ
  cases Q with
  | zero => exact ⟨1, zero_lt_one, fun P => by change H (P + 0) ≤ _; rw [add_zero, one_mul, sq]; exact le_mul_of_pos_right _ (H_pos P)⟩
  | some x₂ y₂ h₂ =>
    obtain ⟨u₂, r₂, d₂, hd2, hx2, hy2, u2m, d2m, r2m⟩ := rat_coord_repr h₂
    set M₂ := H (.some x₂ y₂ h₂); set aA := A.natAbs; set bB := B.natAbs; set K := 1 + aA + bB
    have hK : 0 < K := by omega
    let C₀ := max (max M₂ (H ((2 : ℕ) • Point.some x₂ y₂ h₂))) (6 * K ^ 2 * M₂ ^ 2)
    have hC0 : 0 < C₀ := lt_of_lt_of_le (H_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨C₀, hC0, fun P => ?_⟩
    cases P with
    | zero =>
      change H (0 + Point.some x₂ y₂ h₂) ≤ C₀ * 1 ^ 2; rw [zero_add, one_pow, mul_one]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    | some x₁ y₁ h₁ =>
      set M₁ := H (.some x₁ y₁ h₁); have hM1 : 1 ≤ M₁ ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (H_pos _).ne')
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [add_of_Y_eq hxy.1 hxy.2, H_zero]
        exact (Nat.one_le_of_lt hC0).trans (le_mul_of_pos_right C₀ hM1)
      · by_cases hx : x₁ = x₂
        · have hy : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp
            (show y₁ ^ 2 = y₂ ^ 2 by rw [sc_eq.mp h₁.left, sc_eq.mp h₂.left, hx])).resolve_right
            fun h => hxy ⟨hx, by rw [sc_negY]; exact h⟩
          rw [show Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ by simp [hx, hy], ← two_nsmul]
          calc H ((2 : ℕ) • Point.some x₂ y₂ h₂) ≤ C₀ * 1 := by rw [mul_one]; exact le_trans (le_max_right _ _) (le_max_left _ _)
            _ ≤ C₀ * M₁ ^ 2 := mul_le_mul_left _ hM1
        · obtain ⟨u₁, r₁, d₁, hd1, hx1, hy1, u1m, d1m, r1m⟩ := rat_coord_repr h₁
          set x₃ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂); set M := M₁ * M₂
          rw [add_some (W := sc A B ℚ) hxy, H_some]
          let a := u₁ * u₂ + A * (d₁ : ℤ) ^ 2 * (d₂ : ℤ) ^ 2
          let b := u₁ * (d₂ : ℤ) ^ 2 + u₂ * (d₁ : ℤ) ^ 2
          let N := a * b + 2 * B * (d₁ : ℤ) ^ 4 * (d₂ : ℤ) ^ 4 - 2 * (r₁ * d₁) * (r₂ * d₂)
          let D := (u₁ * (d₂ : ℤ) ^ 2 - u₂ * (d₁ : ℤ) ^ 2) ^ 2
          have hD' : (u₁ : ℚ) * d₂ ^ 2 - u₂ * d₁ ^ 2 ≠ 0 := fun h0 => hx <| by
            rw [hx1, hx2]; field_simp [cast_ne hd1, cast_ne hd2]; linear_combination h0
          have hDn : D ≠ 0 := pow_ne_zero 2 fun h0 => hD' (by exact_mod_cast h0)
          have hx3 : x₃ = (N : ℚ) / D := by
            have hs : x₃ = ((x₁ * x₂ + A) * (x₁ + x₂) + 2 * B - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2 := by
              dsimp only [x₃]; rw [sc_addX, slope_of_X_ne hx]; field_simp [nz hx]; linear_combination sc_eq.mp h₁.left + sc_eq.mp h₂.left
            rw [hs, hx1, hx2, hy1, hy2]
            have hsb : (u₁ : ℚ) / d₁ ^ 2 - u₂ / d₂ ^ 2 ≠ 0 := by rw [← hx1, ← hx2]; exact nz hx
            dsimp only [N, D, a, b]; push_cast; field_simp [cast_ne hd1, cast_ne hd2, hD', hsb]
          have hK2 := Nat.le_self_pow two_ne_zero K
          have hrd : ∀ {r : ℤ} {d L : ℕ}, r.natAbs ^ 2 ≤ K * L ^ 3 → d ^ 2 ≤ L → r.natAbs * d ≤ K * L ^ 2 :=
            fun {r d L} hr hd => (Nat.pow_le_pow_iff_left two_ne_zero).mp <| calc
              (r.natAbs * d) ^ 2 = r.natAbs ^ 2 * d ^ 2 := by ring
              _ ≤ (K * L ^ 3) * L := by gcongr
              _ ≤ (K * L ^ 2) ^ 2 := by rw [show K * L ^ 3 * L = K * L ^ 4 by ring, show (K * L ^ 2) ^ 2 = K ^ 2 * L ^ 4 by ring]; gcongr
          have ha : a.natAbs ≤ K * M := calc
            a.natAbs ≤ u₁.natAbs * u₂.natAbs + aA * d₁ ^ 2 * d₂ ^ 2 := (natAbs_add_le _ _).trans_eq (by simp [aA])
            _ ≤ (1 + aA) * M := by rw [show (1 + aA) * M = M₁ * M₂ + aA * M₁ * M₂ by dsimp [M]; ring]; gcongr
            _ ≤ K * M := by gcongr; exact Nat.le_add_right _ _
          have hb : b.natAbs ≤ 2 * M := calc
            b.natAbs ≤ u₁.natAbs * d₂ ^ 2 + u₂.natAbs * d₁ ^ 2 := (natAbs_add_le _ _).trans_eq (by simp)
            _ ≤ 2 * M := by rw [show 2 * M = M₁ * M₂ + M₂ * M₁ by dsimp [M]; ring]; gcongr
          have d14 : d₁ ^ 4 ≤ M₁ ^ 2 := by simpa [← pow_mul] using pow_le_pow_left d1m 2
          have d24 : d₂ ^ 4 ≤ M₂ ^ 2 := by simpa [← pow_mul] using pow_le_pow_left d2m 2
          have hB : bB ≤ K ^ 2 := le_trans (Nat.le_add_left _ _) hK2
          have hr1' := hrd r1m d1m; have hr2' := hrd r2m d2m
          have hN : N.natAbs ≤ 6 * K ^ 2 * M ^ 2 := calc
            N.natAbs ≤ a.natAbs * b.natAbs + 2 * bB * d₁ ^ 4 * d₂ ^ 4 + 2 * (r₁.natAbs * d₁) * (r₂.natAbs * d₂) :=
                (na_sub3 _ _ _).trans_eq (by simp [bB])
            _ ≤ (K * M) * (2 * M) + 2 * K ^ 2 * M₁ ^ 2 * M₂ ^ 2 + 2 * (K * M₁ ^ 2) * (K * M₂ ^ 2) := by gcongr
            _ = 2 * K * M ^ 2 + 4 * K ^ 2 * M ^ 2 := by dsimp [M]; ring
            _ ≤ 6 * K ^ 2 * M ^ 2 := by rw [show 6 * K ^ 2 * M ^ 2 = 2 * K ^ 2 * M ^ 2 + 4 * K ^ 2 * M ^ 2 by ring]; gcongr
          have hD : D.natAbs ≤ 6 * K ^ 2 * M ^ 2 := calc
            D.natAbs = (u₁ * (d₂ : ℤ) ^ 2 - u₂ * (d₁ : ℤ) ^ 2).natAbs ^ 2 := natAbs_pow _ 2
            _ ≤ (2 * M) ^ 2 := by
                gcongr; exact (natAbs_sub_le _ _).trans <| by
                  simp only [na_mul, na_pow, Int.natAbs_natCast]; rw [show 2 * M = M₁ * M₂ + M₂ * M₁ by dsimp [M]; ring]; gcongr
            _ ≤ (6 * K ^ 2) * M ^ 2 := by rw [show (2 * M) ^ 2 = 4 * M ^ 2 by ring]; gcongr; clear * - hK; nlinarith
          have hC : 6 * K ^ 2 * M ^ 2 ≤ C₀ * M₁ ^ 2 := by
            rw [show 6 * K ^ 2 * M ^ 2 = (6 * K ^ 2 * M₂ ^ 2) * M₁ ^ 2 by dsimp [M]; ring]; exact mul_le_mul_right _ (le_max_right _ _)
          exact (hx3 ▸ rat_h_div_le hDn).trans ((max_le hN hD).trans hC)
lemma height_two_ge {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ P : Pt A B ℚ, (H P) ^ 4 ≤ C * H ((2 : ℕ) • P) := by
  let W := sc A B ℚ; set aA := A.natAbs; set bB := B.natAbs; set K := 1 + aA + bB
  set Δ : ℤ := 4 * A ^ 3 + 27 * B ^ 2; set D4 := (4 * Δ).natAbs
  have hK : 0 < K := by omega
  have h4K : 0 < 4 * K := by omega
  have hD : 0 < D4 := Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hΔ)
  let C₂ := max (K ^ 4) (max (63 * 4 ^ 7 * K ^ 8) (2 * D4))
  have hC2 : 0 < C₂ := lt_of_lt_of_le (pow_pos hK 4) (le_max_left _ _)
  refine ⟨C₂, hC2, fun P => ?_⟩
  cases P with
  | zero =>
    change 1 ^ 4 ≤ C₂ * H ((2 : ℕ) • (0 : W.Point))
    rw [nsmul_zero, H_zero, one_pow, mul_one]; exact hC2
  | some x y hP =>
    set u := x.num; set v := x.den; set ua := u.natAbs; set M := H (.some x y hP)
    have huM : ua ≤ M := le_max_left _ _; have hvM : v ≤ M := le_max_right _ _; have heq := sc_eq.mp hP.left
    by_cases hy0 : y = 0
    · rw [two_nsmul, add_of_Y_eq rfl (by rw [sc_negY, hy0, neg_zero]), H_zero, mul_one]
      have hc : u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3 = 0 := by
        rw [hy0, zero_pow two_ne_zero, ← Rat.num_div_den x] at heq
        have hq : (u : ℚ) ^ 3 + A * u * v ^ 2 + B * v ^ 3 = 0 := by field_simp [cast_ne x.pos] at heq; linear_combination -heq
        exact_mod_cast hq
      have hv1 : v = 1 := Nat.dvd_one.mp ((x.reduced.pow_left 3).symm.dvd_of_dvd_mul_left (by
        rw [mul_one]; simpa using Int.natCast_dvd.mp (show (v : ℤ) ∣ u ^ 3 from ⟨-(A * u * v + B * (v : ℤ) ^ 2), by linear_combination hc⟩)))
      have huK : ua ≤ K := by
        have hu3 : u ^ 3 = -(A * u + B) := by rw [hv1] at hc; push_cast at hc; linear_combination hc
        have hle : ua ^ 3 ≤ aA * ua + bB := by
          rw [show ua ^ 3 = (u ^ 3).natAbs from (natAbs_pow u 3).symm, hu3, Int.natAbs_neg]; simpa [aA, ua, bB] using natAbs_add_le (A * u) B
        by_contra hgt; push Not at hgt; clear * - hle hgt; dsimp [K] at hgt
        have : 1 ≤ ua := by omega
        have : ua ^ 2 ≤ ua ^ 3 := by nlinarith
        nlinarith
      exact (pow_le_pow_left (max_le huK (by change v ≤ K; rw [hv1]; exact hK)) 4).trans (le_max_left _ _)
    · have hxy : ¬(x = x ∧ y = W.negY x y) := fun ⟨_, h⟩ => hy0 (by rw [sc_negY] at h; linarith)
      set x₂ := W.addX x x (W.slope x x y y)
      rw [two_nsmul, add_some (W := sc A B ℚ) hxy, H_some]
      set H2 := max x₂.num.natAbs x₂.den
      let F := u ^ 4 - 2 * A * u ^ 2 * (v : ℤ) ^ 2 - 8 * B * u * (v : ℤ) ^ 3 + A ^ 2 * (v : ℤ) ^ 4
      let G := 4 * u ^ 3 * v + 4 * A * u * (v : ℤ) ^ 3 + 4 * B * (v : ℤ) ^ 4
      let P₁ := 4 * (v : ℤ) * (3 * u ^ 2 + 4 * A * (v : ℤ) ^ 2)
      let P₂ := -3 * u ^ 3 + 5 * A * u * (v : ℤ) ^ 2 + 27 * B * (v : ℤ) ^ 3
      have hvq : (v : ℚ) ≠ 0 := cast_ne x.pos; have hx : x = (u : ℚ) / v := (Rat.num_div_den x).symm
      have h4y : (4 : ℚ) * y ^ 2 = (G : ℚ) / v ^ 4 := by rw [heq, hx]; dsimp [G]; push_cast; field_simp [hvq]
      have hGn : G ≠ 0 := fun h0 => hy0 (sq_eq_zero_iff.mp (by rw [h0, Int.cast_zero, zero_div] at h4y; linarith))
      have hx2 : x₂ = (F : ℚ) / G := by
        dsimp only [x₂]; rw [sc_addX, sc_slope_self (fun h => hy0 (by linarith))]
        have hs : ((3 * x ^ 2 + A) / (2 * y)) ^ 2 - x - x = (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * y ^ 2) := by
          field_simp [hy0]; linear_combination -32 * x * heq
        rw [hs, h4y, hx]; dsimp [F]; push_cast; field_simp [hvq, Int.cast_ne_zero.mpr hGn]
      have hres : P₁ * F + P₂ * G = (4 * Δ) * (v : ℤ) ^ 7 := by dsimp [P₁, P₂, F, G, Δ]; ring
      have hg : Int.gcd F G ∣ D4 := by
        set g := Int.gcd F G
        have hgv : (g : ℤ) ∣ (4 * Δ) * (v : ℤ) ^ 7 := by
          rw [← hres]; exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left F G) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right F G) _)
        have hcp : Nat.Coprime g v := Nat.coprime_of_dvd' fun p hp hpg hpv => by
          have hpu4 : (p : ℤ) ∣ u ^ 4 := by
            rw [show u ^ 4 = F + v * (2 * A * u ^ 2 * v + 8 * B * u * (v : ℤ) ^ 2 - A ^ 2 * (v : ℤ) ^ 3) by dsimp [F]; ring]
            exact dvd_add (dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left F G))
              (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpv) _)
          exact Nat.dvd_trans (Nat.dvd_gcd (hp.dvd_of_dvd_pow (by simpa using Int.natCast_dvd.mp hpu4)) hpv) (by rw [x.reduced])
        exact (hcp.pow_right 7).dvd_of_dvd_mul_right (by simpa [D4] using Int.natCast_dvd.mp hgv)
      have hgl := Nat.le_of_dvd hD hg; obtain ⟨hFeq, hGeq⟩ := rat_div_gcd hGn
      have hF : F.natAbs ≤ D4 * H2 := hFeq ▸ Nat.mul_le_mul hgl (hx2 ▸ le_max_left _ _)
      have hG : G.natAbs ≤ D4 * H2 := hGeq ▸ Nat.mul_le_mul hgl (hx2 ▸ le_max_right _ _)
      have hv7 : v ^ 7 ≤ 63 * K * M ^ 3 * H2 := by
        have p1 : P₁.natAbs ≤ 28 * K * M ^ 3 := calc
          P₁.natAbs = 4 * v * (3 * u ^ 2 + 4 * A * (v : ℤ) ^ 2).natAbs := by simp [P₁]
          _ ≤ 4 * M * (3 * ua ^ 2 + 4 * aA * v ^ 2) := by gcongr; exact (natAbs_add_le _ _).trans_eq (by simp [ua, aA])
          _ ≤ 4 * (3 + 4 * aA) * M ^ 3 := by rw [show 4 * (3 + 4 * aA) * M ^ 3 = 4 * M * (3 * M ^ 2 + 4 * aA * M ^ 2) by ring]; gcongr
          _ ≤ 28 * K * M ^ 3 := by rw [show 28 * K = 4 * (7 * K) by ring]; gcongr; clear * -; omega
        have p2 : P₂.natAbs ≤ 35 * K * M ^ 3 := calc
          P₂.natAbs ≤ 3 * ua ^ 3 + 5 * aA * ua * v ^ 2 + 27 * bB * v ^ 3 := (na_add3 _ _ _).trans_eq (by simp [ua, aA, bB])
          _ ≤ (3 + 5 * aA + 27 * bB) * M ^ 3 := by rw [show (3 + 5 * aA + 27 * bB) * M ^ 3 = 3 * M ^ 3 + 5 * aA * M * M ^ 2 + 27 * bB * M ^ 3 by ring]; gcongr
          _ ≤ 35 * K * M ^ 3 := by gcongr; clear * -; omega
        have ht : D4 * v ^ 7 ≤ D4 * (63 * K * M ^ 3 * H2) := calc
          D4 * v ^ 7 = ((4 * Δ) * (v : ℤ) ^ 7).natAbs := by simp [D4]
          _ ≤ P₁.natAbs * F.natAbs + P₂.natAbs * G.natAbs := by rw [← hres]; simpa using natAbs_add_le (P₁ * F) (P₂ * G)
          _ ≤ (28 * K * M ^ 3) * (D4 * H2) + (35 * K * M ^ 3) * (D4 * H2) := by gcongr
          _ = D4 * (63 * K * M ^ 3 * H2) := by ring
        exact le_of_mul_le_mul_left ht hD
      by_cases hcs : ua ≤ 4 * K * v
      · have hMv : M ≤ 4 * K * v := max_le hcs (le_mul_of_pos_left v h4K)
        have hM7 : M ^ 3 * M ^ 4 ≤ M ^ 3 * (63 * 4 ^ 7 * K ^ 8 * H2) := calc
          M ^ 3 * M ^ 4 = M ^ 7 := by ring
          _ ≤ (4 * K * v) ^ 7 := by gcongr
          _ ≤ M ^ 3 * (63 * 4 ^ 7 * K ^ 8 * H2) := by
              rw [show (4 * K * v) ^ 7 = 4 ^ 7 * K ^ 7 * v ^ 7 by ring,
                show M ^ 3 * (63 * 4 ^ 7 * K ^ 8 * H2) = 4 ^ 7 * K ^ 7 * (63 * K * M ^ 3 * H2) by ring]; gcongr
        exact (le_of_mul_le_mul_left hM7 (pow_pos (H_pos _) 3)).trans
          (mul_le_mul_right H2 (le_trans (le_max_left _ _) (le_max_right _ _)))
      · push Not at hcs
        set t := K * v; set T := 2 * aA * ua ^ 2 * v ^ 2 + 8 * bB * ua * v ^ 3 + aA ^ 2 * v ^ 4
        have h4t : 4 * t ≤ ua := le_of_lt (by simpa [t, mul_assoc] using hcs)
        have hvt : v ≤ t := le_mul_of_pos_left v hK
        have hAv : aA * v ≤ t := mul_le_mul_right v (by clear * -; omega)
        have hBv : bB * v ≤ t := mul_le_mul_right v (by clear * -; omega)
        have h4 : 4 * (2 * T) ≤ 4 * ua ^ 4 := calc
          4 * (2 * T) = 16 * (aA * v) * v * ua ^ 2 + 64 * (bB * v) * v ^ 2 * ua + 8 * (aA * v) ^ 2 * v ^ 2 := by dsimp [T]; ring
          _ ≤ (4 * t) ^ 2 * ua ^ 2 + (4 * t) ^ 3 * ua + (4 * t) ^ 4 := by
              rw [show (4 * t) ^ 2 = 16 * t * t by ring, show (4 * t) ^ 3 = 64 * t * t ^ 2 by ring,
                show (4 * t) ^ 4 = 256 * t ^ 2 * t ^ 2 by ring]; gcongr; decide
          _ ≤ ua ^ 2 * ua ^ 2 + ua ^ 3 * ua + ua ^ 4 := by gcongr
          _ ≤ 4 * ua ^ 4 := by rw [show ua ^ 2 * ua ^ 2 + ua ^ 3 * ua + ua ^ 4 = 3 * ua ^ 4 by ring]; clear * -; omega
        have htl := le_of_mul_le_mul_left h4 (by omega)
        have hu4 : ua ^ 4 ≤ F.natAbs + T := by
          have h1 := (natAbs_add_le F _).trans
            (Nat.add_le_add_left (na_sub3 (2 * A * u ^ 2 * (v : ℤ) ^ 2) (8 * B * u * (v : ℤ) ^ 3) (A ^ 2 * (v : ℤ) ^ 4)) _)
          rw [show F + (2 * A * u ^ 2 * (v : ℤ) ^ 2 + 8 * B * u * (v : ℤ) ^ 3 - A ^ 2 * (v : ℤ) ^ 4) = u ^ 4 by dsimp [F]; ring] at h1
          simpa [ua, aA, bB, T] using h1
        have hM : M = ua := max_eq_left (le_trans (le_mul_of_pos_left v h4K) (le_of_lt hcs))
        have hM4 : M ^ 4 ≤ 2 * F.natAbs := by rw [hM]; clear * - htl hu4; omega
        calc M ^ 4 ≤ (2 * D4) * H2 := by rw [mul_assoc]; exact hM4.trans (by gcongr)
          _ ≤ C₂ * H2 := mul_le_mul_right H2 (le_trans (le_max_right _ _) (le_max_right _ _))
lemma mordell_weil_short {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Module.Finite ℤ (Pt A B ℚ) := by
  classical
  let G := Pt A B ℚ; let QG := G ⧸ twoSub G
  have : Finite QG := weak_mw_short hΔ; let ft : Fintype QG := Fintype.ofFinite _
  let pk (c : QG) := choose (QuotientAddGroup.mk_surjective c)
  let R := (@Finset.univ _ ft).image pk
  have hR : ∀ P : G, ∃ r ∈ R, ∃ Q : G, P = r + (2 : ℕ) • Q := fun P => by
    let c := QuotientAddGroup.mk (s := twoSub G) P
    obtain ⟨Q, hQ⟩ := QuotientAddGroup.eq.mp (choose_spec (QuotientAddGroup.mk_surjective c))
    exact ⟨pk c, Finset.mem_image_of_mem _ (@Finset.mem_univ _ ft c), Q,
      by have : -pk c + P = (2 : ℕ) • Q := hQ.symm; rw [← this]; abel⟩
  let cf (r : G) := choose (height_add_le (-r))
  have hcf (r P : G) : H (P + (-r)) ≤ cf r * (H P) ^ 2 := (choose_spec (height_add_le (-r))).2 P
  let C₁ := max 1 (R.sup cf); obtain ⟨C₂, _, hC2⟩ := height_two_ge hΔ
  let B₀ := max 1 (C₁ * C₂); let S₀ := R ∪ (finite_H_le B₀).toFinset
  refine ⟨⟨S₀, eq_top_iff.mpr fun P _ => ?_⟩⟩
  suffices ∀ n, ∀ P : G, H P = n → P ∈ Submodule.span ℤ (S₀ : Set G) from this (H P) P rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hn
    by_cases hle : H P ≤ B₀
    · exact Submodule.subset_span (by simp [S₀]; right; exact hle)
    · push Not at hle; obtain ⟨r, hrR, Q, hQ⟩ := hR P
      have hQ4 : (H Q) ^ 4 < (H P) ^ 4 := by
        have h1 : (H Q) ^ 4 ≤ C₂ * H (P + (-r)) := by rw [← show (2 : ℕ) • Q = P + (-r) by rw [hQ]; abel]; exact hC2 Q
        have hP := H_pos P
        calc (H Q) ^ 4 ≤ C₂ * (cf r * (H P) ^ 2) := h1.trans (mul_le_mul_left _ (hcf r P))
          _ ≤ B₀ * (H P) ^ 2 := by
              rw [← mul_assoc, mul_comm C₂]; gcongr
              exact (mul_le_mul_right C₂ (le_trans (Finset.le_sup (f := cf) hrR) (le_max_right _ _))).trans (le_max_right _ _)
          _ < (H P) * (H P) ^ 2 := Nat.mul_lt_mul_of_pos_right hle (pow_pos hP 2)
          _ ≤ (H P) ^ 4 := by rw [show (H P) ^ 4 = (H P) * (H P) ^ 2 * H P by ring]; exact le_mul_of_pos_right _ hP
      have hQl : H Q < n := hn ▸ (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hQ4
      rw [hQ, show (2 : ℕ) • Q = (2 : ℤ) • Q from rfl]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp [S₀, hrR])) (Submodule.smul_mem _ (2 : ℤ) (ih (H Q) hQl Q rfl))
end HeightDescent
theorem mordell_weil_rat (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    Module.Finite ℤ E.Point := by
  obtain ⟨A, B, hΔ, ⟨e⟩⟩ := exists_short_model E
  have : Module.Finite ℤ (Pt A B ℚ) := mordell_weil_short hΔ
  exact Module.Finite.equiv e.symm.toIntLinearEquiv
end OMA_MWRat
namespace OMA_ParamRank
open WeierstrassCurve Polynomial OMA_MWRat
open WeierstrassCurve.Affine (Point)
open Additive (toMul ofMul)
def pInt (p : ℕ) (q : ℚ) : Prop := (q.den : ZMod p) ≠ 0
def redMod (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p) * (q.den : ZMod p)⁻¹
lemma redMod_eq_of_eq_div {p : ℕ} [Fact p.Prime] {a b : ℤ} {q : ℚ}
    (h : q = (a : ℚ) / (b : ℚ)) (hb : (b : ZMod p) ≠ 0) :
    pInt p q ∧ redMod p q = (a : ZMod p) * (b : ZMod p)⁻¹ := by
  have hbq : (b : ℚ) ≠ 0 := by
    intro h0
    have : b = 0 := by exact_mod_cast h0
    exact hb (by simp [this])
  have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den]; exact h
    field_simp [hdq, hbq] at hq; linarith
  have hcrossZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hden_ne : (q.den : ZMod p) ≠ 0 := by
    intro hd0
    have hpd : p ∣ q.den := (ZMod.natCast_eq_zero_iff q.den p).mp hd0
    have hpb : ¬ (p : ℤ) ∣ b := fun hdiv => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hdiv)
    have hpmul : (p : ℤ) ∣ q.num * b := by
      rw [hcrossZ]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) a
    have hpn : (p : ℤ) ∣ q.num :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))).dvd_or_dvd hpmul |>.resolve_right hpb
    have hpn' : p ∣ q.num.natAbs := Int.natCast_dvd.mp hpn
    have hpg : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpn' hpd
    rw [q.reduced] at hpg
    exact (Fact.out : p.Prime).not_dvd_one hpg
  refine ⟨hden_ne, ?_⟩
  have hcrossM : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (Int.cast (R := ZMod p)) hcrossZ
    simpa using this
  dsimp only [redMod]
  field_simp [hden_ne, hb]
  linear_combination hcrossM
lemma pInt_int {p : ℕ} [Fact p.Prime] (n : ℤ) : pInt p (n : ℚ) := by
  simp [pInt]
lemma redMod_int {p : ℕ} [Fact p.Prime] (n : ℤ) : redMod p (n : ℚ) = (n : ZMod p) := by
  simp [redMod]
lemma pInt_nat {p : ℕ} [Fact p.Prime] (n : ℕ) : pInt p (n : ℚ) := by
  simp [pInt]
lemma redMod_nat {p : ℕ} [Fact p.Prime] (n : ℕ) : redMod p (n : ℚ) = (n : ZMod p) := by
  simp [redMod]
lemma pInt_zero {p : ℕ} [Fact p.Prime] : pInt p 0 := by simp [pInt]
lemma redMod_zero {p : ℕ} [Fact p.Prime] : redMod p 0 = 0 := by simp [redMod]
lemma pInt_one {p : ℕ} [Fact p.Prime] : pInt p 1 := by simp [pInt]
lemma redMod_one {p : ℕ} [Fact p.Prime] : redMod p 1 = 1 := by simp [redMod]
lemma pInt_add {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : pInt p a) (hb : pInt p b) :
    pInt p (a + b) ∧ redMod p (a + b) = redMod p a + redMod p b := by
  have heq : a + b = ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) /
      (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ℚ) := by
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast; field_simp [ha0, hb0]
  have hd : (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact mul_ne_zero ha hb
  obtain ⟨hp, hr⟩ := redMod_eq_of_eq_div heq hd
  refine ⟨hp, hr.trans ?_⟩
  have ha' : (a.den : ZMod p) ≠ 0 := ha
  have hb' : (b.den : ZMod p) ≠ 0 := hb
  dsimp only [redMod]; push_cast; field_simp [ha', hb']
lemma pInt_neg {p : ℕ} [Fact p.Prime] {a : ℚ} (ha : pInt p a) :
    pInt p (-a) ∧ redMod p (-a) = -redMod p a := by
  have heq : -a = ((-a.num : ℤ) : ℚ) / ((a.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a]
    push_cast; ring
  have hd : ((a.den : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_natCast]; exact ha
  obtain ⟨hp, hr⟩ := redMod_eq_of_eq_div heq hd
  refine ⟨hp, hr.trans ?_⟩
  dsimp only [redMod]; push_cast; ring
lemma pInt_sub {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : pInt p a) (hb : pInt p b) :
    pInt p (a - b) ∧ redMod p (a - b) = redMod p a - redMod p b := by
  obtain ⟨hnb, hrnb⟩ := pInt_neg hb
  obtain ⟨h, hr⟩ := pInt_add ha hnb
  rw [sub_eq_add_neg]; exact ⟨h, hr.trans (by rw [hrnb, sub_eq_add_neg])⟩
lemma pInt_mul {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : pInt p a) (hb : pInt p b) :
    pInt p (a * b) ∧ redMod p (a * b) = redMod p a * redMod p b := by
  have heq : a * b = ((a.num * b.num : ℤ) : ℚ) / (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast; ring
  have hd : (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact mul_ne_zero ha hb
  obtain ⟨hp, hr⟩ := redMod_eq_of_eq_div heq hd
  refine ⟨hp, hr.trans ?_⟩
  dsimp only [redMod]; push_cast; field_simp [ha, hb]
lemma pInt_pow {p : ℕ} [Fact p.Prime] {a : ℚ} (ha : pInt p a) (n : ℕ) :
    pInt p (a ^ n) ∧ redMod p (a ^ n) = (redMod p a) ^ n := by
  induction n with
  | zero => exact ⟨pInt_one, by simp [redMod_one]⟩
  | succ n ih =>
    obtain ⟨h, hr⟩ := pInt_mul ih.1 ha
    exact ⟨by simpa [pow_succ] using h, by simpa [pow_succ, ih.2] using hr⟩
lemma pInt_div {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : pInt p a) (hb : pInt p b)
    (hb0 : redMod p b ≠ 0) :
    pInt p (a / b) ∧ redMod p (a / b) = redMod p a / redMod p b := by
  have hbn : (b.num : ZMod p) ≠ 0 := by
    intro h0; exact hb0 (by simp [redMod, h0])
  have hbq : (b.num : ℚ) ≠ 0 := by
    intro h0; exact hbn (by rw [show b.num = 0 by exact_mod_cast h0]; simp)
  have heq : a / b = ((a.num * (b.den : ℤ) : ℤ) : ℚ) / (((a.den : ℤ) * b.num : ℤ) : ℚ) := by
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast; field_simp [ha0, hbd0, hbq]
  have hd : (((a.den : ℤ) * b.num : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact mul_ne_zero ha hbn
  obtain ⟨hp, hr⟩ := redMod_eq_of_eq_div heq hd
  refine ⟨hp, hr.trans ?_⟩
  have ha' : (a.den : ZMod p) ≠ 0 := ha
  have hb' : (b.den : ZMod p) ≠ 0 := hb
  dsimp only [redMod]; push_cast; field_simp [ha', hb', hbn]
lemma ne_zero_of_redMod_ne_zero {p : ℕ} [Fact p.Prime] {q : ℚ} (h : redMod p q ≠ 0) : q ≠ 0 := by
  intro h0; exact h (by rw [h0, redMod_zero])
lemma redMod_of_congr {p : ℕ} [Fact p.Prime] (t0 : ℤ) (k M : ℕ) (hp : p ∣ M) :
    redMod p (((t0 + (k : ℤ) * (M : ℤ) : ℤ) : ℚ)) = (t0 : ZMod p) := by
  rw [redMod_int]
  have hM : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp
  push_cast; simp [hM]
def ratH (q : ℚ) : ℕ := max q.num.natAbs q.den
lemma ratH_pos (q : ℚ) : 0 < ratH q := lt_of_lt_of_le q.pos (le_max_right _ _)
lemma ratH_int (n : ℤ) : ratH (n : ℚ) = max n.natAbs 1 := by simp [ratH]
lemma ratH_neg (a : ℚ) : ratH (-a) = ratH a := by simp [ratH]
lemma ratH_add (a b : ℚ) : ratH (a + b) ≤ 2 * ratH a * ratH b := by
  have hden : (a.den : ℤ) * (b.den : ℤ) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr a.den_nz) (Int.natCast_ne_zero.mpr b.den_nz)
  have heq : a + b = ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) /
      (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ℚ) := by
    have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast; field_simp [ha0, hb0]
  have hle := heq ▸ rat_h_div_le (N := a.num * (b.den : ℤ) + b.num * (a.den : ℤ))
    (D := (a.den : ℤ) * (b.den : ℤ)) hden
  refine hle.trans (max_le ?_ ?_)
  · calc (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs
        ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ ratH a * ratH b + ratH b * ratH a := by
          exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
            (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
      _ = 2 * ratH a * ratH b := by ring
  · calc ((a.den : ℤ) * (b.den : ℤ)).natAbs = a.den * b.den := by
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ ratH a * ratH b := Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)
      _ ≤ 2 * ratH a * ratH b := by nlinarith
lemma ratH_sub (a b : ℚ) : ratH (a - b) ≤ 2 * ratH a * ratH b := by
  rw [sub_eq_add_neg, ← ratH_neg b]; exact ratH_add a (-b)
lemma ratH_mul (a b : ℚ) : ratH (a * b) ≤ ratH a * ratH b := by
  have hden : (a.den : ℤ) * (b.den : ℤ) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr a.den_nz) (Int.natCast_ne_zero.mpr b.den_nz)
  have heq : a * b = ((a.num * b.num : ℤ) : ℚ) / (((a.den : ℤ) * (b.den : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast; ring
  have hle := heq ▸ rat_h_div_le (N := a.num * b.num) (D := (a.den : ℤ) * (b.den : ℤ)) hden
  refine hle.trans (max_le ?_ ?_)
  · simp only [Int.natAbs_mul]
    exact Nat.mul_le_mul (le_max_left a.num.natAbs a.den) (le_max_left b.num.natAbs b.den)
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (le_max_right a.num.natAbs a.den) (le_max_right b.num.natAbs b.den)
lemma ratH_div (a b : ℚ) : ratH (a / b) ≤ ratH a * ratH b := by
  by_cases hb : b = 0
  · subst hb; simp only [div_zero, ratH, Rat.num_zero, Int.natAbs_zero, Rat.den_zero, max_eq_right (Nat.zero_le 1)]
    exact Nat.mul_pos (ratH_pos a) (ratH_pos 0)
  · have hbn : b.num ≠ 0 := Rat.num_ne_zero.mpr hb
    have hden : (a.den : ℤ) * b.num ≠ 0 :=
      mul_ne_zero (Int.natCast_ne_zero.mpr a.den_nz) hbn
    have heq : a / b = ((a.num * (b.den : ℤ) : ℤ) : ℚ) / (((a.den : ℤ) * b.num : ℤ) : ℚ) := by
      have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
      have hbd0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
      have hbq0 : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbn
      conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
      push_cast; field_simp [ha0, hbd0, hbq0]
    have hle := heq ▸ rat_h_div_le (N := a.num * (b.den : ℤ)) (D := (a.den : ℤ) * b.num) hden
    refine hle.trans (max_le ?_ ?_)
    · simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (le_max_left a.num.natAbs a.den) (le_max_right b.num.natAbs b.den)
    · simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (le_max_right a.num.natAbs a.den) (le_max_left b.num.natAbs b.den)
lemma ratH_pow (a : ℚ) (n : ℕ) : ratH (a ^ n) ≤ (ratH a) ^ n := by
  induction n with
  | zero => simp [ratH]
  | succ n ih =>
    rw [pow_succ, pow_succ]; exact (ratH_mul _ _).trans (Nat.mul_le_mul_right _ ih)
def modPow (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 =>
    let h := modPow a (e / 2) m k
    let h2 := (h * h) % m
    if e % 2 == 1 then (a * h2) % m else h2
lemma modPow_cast (a e m k : ℕ) (he : e < 2 ^ k) :
    ((modPow a e m k : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0; simp [modPow]
  | succ k ih =>
    have h2 : e / 2 < 2 ^ k := by omega
    dsimp only [modPow]; have hih := ih (e / 2) h2
    split_ifs with ho
    · have hodd : e = 2 * (e / 2) + 1 := by simp at ho; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      conv_rhs => rw [hodd, pow_succ', two_mul, pow_add]
    · have hev : e = 2 * (e / 2) := by simp at ho; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      conv_rhs => rw [hev, two_mul, pow_add]
lemma modPow_lt (a e m k : ℕ) (hm : 0 < m) : modPow a e m k < m := by
  cases k with
  | zero => exact Nat.mod_lt _ hm
  | succ k => dsimp only [modPow]; split_ifs <;> exact Nat.mod_lt _ hm
def modInv (a p : ℕ) : ℕ := modPow a (p - 2) p 11
lemma modInv_cast {a p : ℕ} [Fact p.Prime] (hp : p < 2048) (ha : (a : ZMod p) ≠ 0) :
    ((modInv a p : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcast : ((modInv a p : ℕ) : ZMod p) = (a : ZMod p) ^ (p - 2) :=
    modPow_cast a (p - 2) p 11 (by omega)
  rw [hcast]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha
def noDivAux (p : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => (decide (d < 2) || decide (p < d * d) || p % d != 0) && noDivAux p d
lemma prime_of_noDiv {p k : ℕ} (hp2 : 2 ≤ p) (hk : p < k * k) (h : noDivAux p k = true) :
    Nat.Prime p := by
  have hle : ∀ n, noDivAux p n = true → ∀ d < n, 2 ≤ d → d * d ≤ p → p % d ≠ 0 := by
    intro n; induction n with
    | zero => intro _ d hd; omega
    | succ n ih =>
      intro hn d hd h2 hsq
      simp only [noDivAux, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
      · exact ih hn.2 d hlt h2 hsq
      · rcases hn.1 with (h1 | h1) | h1 <;> omega
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
  by_cases hsq : m * m ≤ p
  · exact hle k h m (by nlinarith) hm2 hsq (Nat.mod_eq_zero_of_dvd hdvd)
  · obtain ⟨q, hq⟩ := hdvd
    have hqm : q < m := by nlinarith
    have hqsq : q * q ≤ p := by nlinarith
    exact hle k h q (by nlinarith) (by nlinarith) hqsq (Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩)
lemma no_three_tors {A B : ℤ} (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hq : ∀ r : ZMod q,
      3 * r ^ 4 + 6 * (A : ZMod q) * r ^ 2 + 12 * (B : ZMod q) * r - (A : ZMod q) ^ 2 ≠ 0) :
    ∀ P : Pt A B ℚ, (3 : ℤ) • P = 0 → P = 0 := by
  have : (sc A B ℚ).IsElliptic := sc_isEll hΔ
  intro P hP
  cases P with
  | zero => rfl
  | some x y h =>
    set Q : Pt A B ℚ := .some x y h
    have h2ne : (2 : ℕ) • Q ≠ 0 := by
      intro h2
      have hQ0 : Q = 0 := by
        have h3 : (3 : ℤ) • Q = (2 : ℤ) • Q + Q := by rw [← add_one_zsmul]; norm_num
        rw [h3, show (2 : ℤ) • Q = (2 : ℕ) • Q from rfl, h2, zero_add] at hP
        exact hP
      exact Point.some_ne_zero _ hQ0
    have hy0 : y ≠ 0 := by
      intro hy
      apply h2ne
      rw [two_nsmul, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [sc_negY, hy, neg_zero])]
    have hyn : y ≠ -y := fun h0 => hy0 (by linarith)
    have hxy : ¬(x = x ∧ y = (sc A B ℚ).negY x y) := fun ⟨_, hh⟩ => hyn (by rwa [sc_negY] at hh)
    have h2eq : (2 : ℕ) • Q = -Q := by
      have h3 : (3 : ℤ) • Q = (2 : ℤ) • Q + Q := by rw [← add_one_zsmul]; norm_num
      rw [h3] at hP
      exact eq_neg_of_add_eq_zero_left hP
    have hx_eq : (sc A B ℚ).addX x x ((sc A B ℚ).slope x x y y) = x := by
      have hx' := h2eq
      rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some hxy] at hx'
      change Point.some _ _ _ = Point.some x ((sc A B ℚ).negY x y) _ at hx'
      exact (WeierstrassCurve.Affine.Point.some.inj hx').1
    rw [sc_addX, sc_slope_self hyn] at hx_eq
    have heq := sc_eq.mp h.left
    have hpsiQ : 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0 := by
      have hmul : (3 * x ^ 2 + (A : ℚ)) ^ 2 = 3 * x * (4 * y ^ 2) := by
        field_simp [hy0] at hx_eq; linear_combination hx_eq
      rw [heq] at hmul; linarith
    have hd0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hpsiZ : 3 * x.num ^ 4 + 6 * A * x.num ^ 2 * (x.den : ℤ) ^ 2 +
        12 * B * x.num * (x.den : ℤ) ^ 3 - A ^ 2 * (x.den : ℤ) ^ 4 = 0 := by
      have hq' : (3 : ℚ) * x.num ^ 4 + 6 * A * x.num ^ 2 * (x.den : ℚ) ^ 2 +
          12 * B * x.num * (x.den : ℚ) ^ 3 - A ^ 2 * (x.den : ℚ) ^ 4 = 0 := by
        conv_lhs at hpsiQ => rw [← Rat.num_div_den x]
        field_simp [hd0] at hpsiQ; linear_combination hpsiQ
      exact_mod_cast hq'
    have hden_ne : (x.den : ZMod q) ≠ 0 := by
      intro hdZ
      have hqd : q ∣ x.den := (ZMod.natCast_eq_zero_iff x.den q).mp hdZ
      have hq3' : ¬ q ∣ 3 := by
        intro hdvd
        have := Nat.le_of_dvd (by decide) hdvd
        have := (Fact.out : q.Prime).two_le
        have hq23 : q = 2 ∨ q = 3 := by omega
        rcases hq23 with rfl | rfl
        · norm_num at hdvd
        · exact hq3 rfl
      have hq3num : (q : ℤ) ∣ 3 * x.num ^ 4 := by
        obtain ⟨kk, hkk⟩ := Int.natCast_dvd_natCast.mpr hqd
        refine ⟨-(6 * A * x.num ^ 2 * kk * (x.den : ℤ) + 12 * B * x.num * kk * (x.den : ℤ) ^ 2 - A ^ 2 * kk * (x.den : ℤ) ^ 3), ?_⟩
        linear_combination hpsiZ - (6 * A * x.num ^ 2 * (x.den : ℤ) + 12 * B * x.num * (x.den : ℤ) ^ 2 - A ^ 2 * (x.den : ℤ) ^ 3) * hkk
      have hqp : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : q.Prime))
      have hqnum4 : (q : ℤ) ∣ x.num ^ 4 :=
        (hqp.dvd_or_dvd hq3num).resolve_left (fun h3 => hq3' (Int.natCast_dvd_natCast.mp h3))
      have hqnum : q ∣ x.num.natAbs :=
        (Fact.out : q.Prime).dvd_of_dvd_pow (by simpa using Int.natCast_dvd.mp hqnum4)
      have hqg : q ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hqnum hqd
      rw [x.reduced] at hqg
      exact (Fact.out : q.Prime).not_dvd_one hqg
    let r : ZMod q := (x.num : ZMod q) * (x.den : ZMod q)⁻¹
    have hr : 3 * r ^ 4 + 6 * (A : ZMod q) * r ^ 2 + 12 * (B : ZMod q) * r - (A : ZMod q) ^ 2 = 0 := by
      have hm : (3 * (x.num : ZMod q) ^ 4 + 6 * (A : ZMod q) * (x.num : ZMod q) ^ 2 * (x.den : ZMod q) ^ 2 +
          12 * (B : ZMod q) * (x.num : ZMod q) * (x.den : ZMod q) ^ 3 - (A : ZMod q) ^ 2 * (x.den : ZMod q) ^ 4) = 0 := by
        have := congrArg (Int.cast (R := ZMod q)) hpsiZ; simpa using this
      dsimp only [r]; field_simp [hden_ne]; linear_combination hm
    exact (hq r hr).elim
abbrev scMod (a b : ZMod p) : WeierstrassCurve.Affine (ZMod p) := ⟨0, 0, 0, a, b⟩
lemma scMod_isEll {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (_hp3 : p ≠ 3) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (scMod a b).IsElliptic := by
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp (by simp [h0])
    have hp := (Fact.out : p.Prime)
    exact hp2 (Nat.le_antisymm (by have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using hd)); exact this) hp.two_le)
  refine ⟨Units.mk0 (scMod a b).Δ fun h0 => hΔ ?_, rfl⟩
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈] at h0
  have hfac : (-16 : ZMod p) * (4 * a ^ 3 + 27 * b ^ 2) = 0 := by linear_combination h0
  exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr h16)
lemma scMod_eq {p : ℕ} [Fact p.Prime] {a b x y : ZMod p} :
    (scMod a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp only [WeierstrassCurve.Affine.equation_iff, scMod]
  constructor <;> intro h <;> linear_combination h
lemma scMod_negY {p : ℕ} [Fact p.Prime] {a b : ZMod p} (x y : ZMod p) :
    (scMod a b).negY x y = -y := by simp [WeierstrassCurve.Affine.negY]
lemma scMod_addX {p : ℕ} [Fact p.Prime] {a b : ZMod p} (x₁ x₂ ℓ : ZMod p) :
    (scMod a b).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by simp [WeierstrassCurve.Affine.addX]
lemma scMod_addY {p : ℕ} [Fact p.Prime] {a b : ZMod p} (x₁ x₂ y₁ ℓ : ZMod p) :
    (scMod a b).addY x₁ x₂ y₁ ℓ = -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]
lemma val_add_eq_min {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : padicValRat p a ≠ padicValRat p b) :
    a + b ≠ 0 ∧ padicValRat p (a + b) = min (padicValRat p a) (padicValRat p b) := by
  have hsum : a + b ≠ 0 := fun h0 => hne (by
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, padicValRat.neg])
  refine ⟨hsum, le_antisymm ?_ (padicValRat.min_le_padicValRat_add hsum)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : min (padicValRat p (a + b)) (padicValRat p (-b)) ≤ padicValRat p ((a + b) + (-b)) :=
      padicValRat.min_le_padicValRat_add (by simpa using ha)
    simp only [add_neg_cancel_right, padicValRat.neg] at h1
    rw [min_eq_left hlt.le]; omega
  · have h1 : min (padicValRat p (a + b)) (padicValRat p (-a)) ≤ padicValRat p ((a + b) + (-a)) :=
      padicValRat.min_le_padicValRat_add (by simpa using hb)
    simp only [add_neg_cancel_comm, padicValRat.neg] at h1
    rw [min_eq_right hgt.le]; omega
lemma pInt_iff_padicValRat_nonneg {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    pInt p q ↔ 0 ≤ padicValRat p q := by
  have hp := (Fact.out : p.Prime)
  rw [pInt, padicValRat_def]
  have hden_ne : q.den ≠ 0 := q.den_nz
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  change (q.den : ZMod p) ≠ 0 ↔ 0 ≤ (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ)
  rw [sub_nonneg, Int.ofNat_le]
  constructor
  · intro h
    have hnd : ¬ p ∣ q.den := fun hd => h ((ZMod.natCast_eq_zero_iff q.den p).mpr hd)
    have : padicValNat p q.den = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  · intro h hd0
    have hpd : p ∣ q.den := (ZMod.natCast_eq_zero_iff q.den p).mp hd0
    have hdpos : 1 ≤ padicValNat p q.den := one_le_padicValNat_of_dvd hden_ne hpd
    have hn_le : 1 ≤ padicValNat p q.num.natAbs := by omega
    have hpn : p ∣ q.num.natAbs := dvd_of_one_le_padicValNat hn_le
    have hpg : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpn hpd
    rw [q.reduced] at hpg
    exact hp.not_dvd_one hpg
lemma pZero_iff_padicValRat_pos {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    (pInt p q ∧ redMod p q = 0) ↔ 0 < padicValRat p q := by
  have hden_ne : q.den ≠ 0 := q.den_nz
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  constructor
  · rintro ⟨hd, hr⟩
    have hnd : ¬ p ∣ q.den := fun h => hd ((ZMod.natCast_eq_zero_iff q.den p).mpr h)
    have hd0 : padicValNat p q.den = 0 := padicValNat.eq_zero_of_not_dvd hnd
    have hnz : (q.num : ZMod p) = 0 := by
      dsimp only [redMod] at hr
      exact (mul_eq_zero.mp hr).resolve_right (inv_ne_zero hd)
    have hpn : p ∣ q.num.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hnz)
    have hn_pos : 1 ≤ padicValNat p q.num.natAbs := one_le_padicValNat_of_dvd hnum_ne hpn
    rw [padicValRat_def]; change 0 < (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ)
    rw [hd0]; omega
  · intro hv
    have hd : pInt p q := (pInt_iff_padicValRat_nonneg hq).mpr hv.le
    refine ⟨hd, ?_⟩
    have hnd : ¬ p ∣ q.den := fun h => hd ((ZMod.natCast_eq_zero_iff q.den p).mpr h)
    have hd0 : padicValNat p q.den = 0 := padicValNat.eq_zero_of_not_dvd hnd
    rw [padicValRat_def] at hv
    change 0 < (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) at hv
    rw [hd0] at hv
    have hn_pos : 1 ≤ padicValNat p q.num.natAbs := by omega
    have hpn : p ∣ q.num.natAbs := dvd_of_one_le_padicValNat hn_pos
    have hnz : (q.num : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mpr (Int.natCast_dvd.mpr hpn)
    simp [redMod, hnz]
lemma redMod_eq_of_val_sub_pos {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (hb : pInt p b) (hsub : a - b = 0 ∨ 0 < padicValRat p (a - b)) :
    pInt p a ∧ redMod p a = redMod p b := by
  rcases hsub with h0 | hv
  · have : a = b := sub_eq_zero.mp h0; subst this; exact ⟨hb, rfl⟩
  · have hne : a - b ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hv; omega
    obtain ⟨hd, hr⟩ := (pZero_iff_padicValRat_pos hne).mpr hv
    have heq : a = (a - b) + b := by ring
    obtain ⟨ha, hra⟩ := pInt_add hd hb
    rw [← heq] at ha hra
    exact ⟨ha, by rw [hra, hr, zero_add]⟩
lemma pInt_y_of_pInt_x {p : ℕ} [Fact p.Prime] {A B : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) (hx : pInt p x) : pInt p y := by
  by_cases hy : y = 0
  · subst hy; exact pInt_zero
  · refine (pInt_iff_padicValRat_nonneg hy).mpr ?_
    have hrhs : pInt p (x ^ 3 + (A : ℚ) * x + (B : ℚ)) := by
      obtain ⟨h3, _⟩ := pInt_pow hx 3
      obtain ⟨hA, _⟩ := pInt_mul (pInt_int A) hx
      obtain ⟨h1, _⟩ := pInt_add h3 hA
      exact (pInt_add h1 (pInt_int B)).1
    have h2 : 0 ≤ padicValRat p (y ^ 2) := by
      rw [heq]; exact (pInt_iff_padicValRat_nonneg (by rw [← heq]; exact pow_ne_zero 2 hy)).mp hrhs
    rw [padicValRat.pow y] at h2
    omega
lemma val_inf_point {p : ℕ} [Fact p.Prime] {A B : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) (hx : ¬ pInt p x) :
    ∃ m : ℕ, 1 ≤ m ∧ padicValRat p x = -(2 * (m : ℤ)) ∧ padicValRat p y = -(3 * (m : ℤ)) ∧
      x ≠ 0 ∧ y ≠ 0 := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ pInt_zero)
  have hvx : padicValRat p x < 0 := by
    by_contra h; push Not at h; exact hx ((pInt_iff_padicValRat_nonneg hx0).mpr h)
  have hv3 : padicValRat p (x ^ 3) = 3 * padicValRat p x := by simp [padicValRat.pow]
  have hAx_lt : x ^ 3 + (A : ℚ) * x ≠ 0 ∧ padicValRat p (x ^ 3 + (A : ℚ) * x) = 3 * padicValRat p x := by
    by_cases hA : (A : ℚ) = 0
    · simp [hA, pow_ne_zero 3 hx0, hv3]
    · have hvA : 0 ≤ padicValRat p (A : ℚ) := by rw [padicValRat.of_int]; omega
      have hne : padicValRat p (x ^ 3) ≠ padicValRat p ((A : ℚ) * x) := by
        rw [hv3, padicValRat.mul hA hx0]; omega
      obtain ⟨hsum, hmin⟩ := val_add_eq_min (pow_ne_zero 3 hx0) (mul_ne_zero hA hx0) hne
      refine ⟨hsum, hmin.trans ?_⟩
      rw [hv3, padicValRat.mul hA hx0]; omega
  have hv_rhs : padicValRat p (x ^ 3 + (A : ℚ) * x + (B : ℚ)) = 3 * padicValRat p x := by
    by_cases hB0 : (B : ℚ) = 0
    · simp [hB0, hAx_lt.2]
    · have hBnn : 0 ≤ padicValRat p (B : ℚ) := by rw [padicValRat.of_int]; omega
      have hne : padicValRat p (x ^ 3 + (A : ℚ) * x) ≠ padicValRat p (B : ℚ) := by
        rw [hAx_lt.2]; omega
      rw [(val_add_eq_min hAx_lt.1 hB0 hne).2, hAx_lt.2]; omega
  have hy0 : y ≠ 0 := by
    intro h0
    have hr0 : x ^ 3 + (A : ℚ) * x + (B : ℚ) = 0 := by rw [← heq, h0]; ring
    rw [hr0, padicValRat.zero] at hv_rhs
    omega
  have h2y : 2 * padicValRat p y = 3 * padicValRat p x := by
    have hp2 : padicValRat p (y ^ 2) = 2 * padicValRat p y := by simp [padicValRat.pow]
    rw [← hp2, heq, hv_rhs]
  refine ⟨(-padicValRat p x / 2).toNat, by omega, by omega, by omega, hx0, hy0⟩
lemma val_inf_add_fin {p : ℕ} [Fact p.Prime] {A B : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + (A : ℚ) * x₁ + (B : ℚ))
    (h2 : y₂ ^ 2 = x₂ ^ 3 + (A : ℚ) * x₂ + (B : ℚ))
    (hx1 : ¬ pInt p x₁) (hx2 : pInt p x₂) :
    let ℓ := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := ℓ ^ 2 - x₁ - x₂
    let y₃ := -(ℓ * (x₃ - x₁) + y₁)
    pInt p x₃ ∧ redMod p x₃ = redMod p x₂ ∧ pInt p y₃ ∧ redMod p y₃ = redMod p y₂ := by
  intro ℓ x₃ y₃
  obtain ⟨m, hm, hvx1, hvy1, hx10, hy10⟩ := val_inf_point h1 hx1
  have hy2 : pInt p y₂ := pInt_y_of_pInt_x h2 hx2
  have hvx2 : ∀ {q : ℚ}, pInt p q → q = 0 ∨ 0 ≤ padicValRat p q := fun {q} hq =>
    if h0 : q = 0 then Or.inl h0 else Or.inr ((pInt_iff_padicValRat_nonneg h0).mp hq)
  have hdx_ne : x₁ - x₂ ≠ 0 := by
    intro h0; exact hx1 ((sub_eq_zero.mp h0) ▸ hx2)
  have hvdx : padicValRat p (x₁ - x₂) = -(2 * (m : ℤ)) := by
    by_cases hx20 : x₂ = 0
    · simp [hx20, hvx1]
    · have hv2 : 0 ≤ padicValRat p x₂ := (pInt_iff_padicValRat_nonneg hx20).mp hx2
      have hne : padicValRat p x₁ ≠ padicValRat p (-x₂) := by rw [padicValRat.neg, hvx1]; omega
      rw [sub_eq_add_neg, (val_add_eq_min hx10 (neg_ne_zero.mpr hx20) hne).2, padicValRat.neg, hvx1]; omega
  have hv_ge_add : ∀ {a b : ℚ} {c : ℤ}, (a = 0 ∨ c ≤ padicValRat p a) → (b = 0 ∨ c ≤ padicValRat p b) →
      a + b = 0 ∨ c ≤ padicValRat p (a + b) := fun {a b c} ha hb => by
    by_cases h0 : a + b = 0
    · exact Or.inl h0
    · by_cases ha0 : a = 0
      · subst ha0; simpa using hb
      · by_cases hb0 : b = 0
        · subst hb0; simpa using ha
        · right; exact (le_min (ha.resolve_left ha0) (hb.resolve_left hb0)).trans (padicValRat.min_le_padicValRat_add h0)
  have hv_ge_neg : ∀ {a : ℚ} {c : ℤ}, (a = 0 ∨ c ≤ padicValRat p a) → -a = 0 ∨ c ≤ padicValRat p (-a) :=
    fun ha => ha.elim (fun h => Or.inl (by simp [h])) (fun h => Or.inr (by simpa [padicValRat.neg] using h))
  have hv_ge_sub : ∀ {a b : ℚ} {c : ℤ}, (a = 0 ∨ c ≤ padicValRat p a) → (b = 0 ∨ c ≤ padicValRat p b) →
      a - b = 0 ∨ c ≤ padicValRat p (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact hv_ge_add ha (hv_ge_neg hb)
  have hv_ge_mul : ∀ {a b : ℚ} {c d : ℤ}, (a = 0 ∨ c ≤ padicValRat p a) → (b = 0 ∨ d ≤ padicValRat p b) →
      a * b = 0 ∨ c + d ≤ padicValRat p (a * b) := fun {a b c d} ha hb => by
    by_cases ha0 : a = 0
    · exact Or.inl (by simp [ha0])
    · by_cases hb0 : b = 0
      · exact Or.inl (by simp [hb0])
      · right; rw [padicValRat.mul ha0 hb0]; exact add_le_add (ha.resolve_left ha0) (hb.resolve_left hb0)
  have hv_mono : ∀ {a : ℚ} {c d : ℤ}, c ≤ d → (a = 0 ∨ d ≤ padicValRat p a) → a = 0 ∨ c ≤ padicValRat p a :=
    fun hcd ha => ha.elim Or.inl (fun h => Or.inr (hcd.trans h))
  have hv_int : ∀ (n : ℤ), (n : ℚ) = 0 ∨ 0 ≤ padicValRat p (n : ℚ) := fun n =>
    if h : n = 0 then Or.inl (by simp [h]) else Or.inr (by rw [padicValRat.of_int]; omega)
  have hvx1_ge : x₁ = 0 ∨ -(2 * (m : ℤ)) ≤ padicValRat p x₁ := Or.inr (by omega)
  have hvy1_ge : y₁ = 0 ∨ -(3 * (m : ℤ)) ≤ padicValRat p y₁ := Or.inr (by omega)
  have hvx2_ge : x₂ = 0 ∨ (0 : ℤ) ≤ padicValRat p x₂ := hvx2 hx2
  have hvy2_ge : y₂ = 0 ∨ (0 : ℤ) ≤ padicValRat p y₂ := hvx2 hy2
  have hvdx_ge : x₁ - x₂ = 0 ∨ -(2 * (m : ℤ)) ≤ padicValRat p (x₁ - x₂) := Or.inr (by omega)
  have hnumX : (x₁ - x₂) ^ 2 * (x₃ - x₂) =
      -(2 : ℚ) * y₁ * y₂ + 2 * y₂ ^ 2 + (x₁ - x₂) * (3 * x₂ ^ 2 + (A : ℚ)) := by
    dsimp only [x₃, ℓ]; field_simp [hdx_ne]
    linear_combination h1 - h2
  have hRHSX : (-(2 : ℚ) * y₁ * y₂ + 2 * y₂ ^ 2 + (x₁ - x₂) * (3 * x₂ ^ 2 + (A : ℚ))) = 0 ∨
      -(3 * (m : ℤ)) ≤ padicValRat p (-(2 : ℚ) * y₁ * y₂ + 2 * y₂ ^ 2 + (x₁ - x₂) * (3 * x₂ ^ 2 + (A : ℚ))) := by
    have t1 := hv_ge_mul (hv_ge_mul (hv_int (-2)) hvy1_ge) hvy2_ge
    have t2 := hv_mono (by omega : -(3 * (m : ℤ)) ≤ 0 + (0 + 0))
      (hv_ge_mul (hv_int 2) (hv_ge_mul hvy2_ge hvy2_ge))
    have t3a := hv_ge_add (hv_mono (by omega : (0 : ℤ) ≤ 0 + (0 + 0)) (hv_ge_mul (hv_int 3) (hv_ge_mul hvx2_ge hvx2_ge))) (hv_int A)
    have t3 := hv_mono (by omega : -(3 * (m : ℤ)) ≤ -(2 * (m : ℤ)) + 0) (hv_ge_mul hvdx_ge t3a)
    have t1' := hv_mono (by omega : -(3 * (m : ℤ)) ≤ 0 + -(3 * (m : ℤ)) + 0) t1
    simpa only [Int.cast_neg, Int.cast_ofNat, sq] using hv_ge_add (hv_ge_add t1' t2) t3
  have hx3_diff : x₃ - x₂ = 0 ∨ 0 < padicValRat p (x₃ - x₂) := by
    by_cases hne : x₃ - x₂ = 0
    · exact Or.inl hne
    · right
      have hv := hRHSX.resolve_left (by rw [← hnumX]; exact mul_ne_zero (pow_ne_zero 2 hdx_ne) hne)
      have hpd2 : padicValRat p ((x₁ - x₂) ^ 2) = 2 * padicValRat p (x₁ - x₂) := by
        simp [padicValRat.pow]
      rw [← hnumX, padicValRat.mul (pow_ne_zero 2 hdx_ne) hne, hpd2, hvdx] at hv
      omega
  obtain ⟨hx3, hrx3⟩ := redMod_eq_of_val_sub_pos hx2 hx3_diff
  have hnumY : (x₁ - x₂) ^ 3 * (y₃ - y₂) =
      2 * y₂ * (3 * x₂ * x₁ ^ 2 - 3 * x₂ ^ 2 * x₁ + (A : ℚ) * x₁ + ((B : ℚ) + x₂ ^ 3))
      - 2 * y₂ ^ 2 * (2 * y₁ - y₂)
      - (y₁ - y₂) * (x₁ - x₂) * (3 * x₂ ^ 2 + (A : ℚ)) := by
    have hy3_eq : y₃ - y₂ = -ℓ * (x₃ - x₂) - 2 * y₂ := by
      dsimp only [y₃, ℓ]; field_simp [hdx_ne]; ring
    rw [hy3_eq]
    have hm1 : (x₁ - x₂) ^ 3 * (-ℓ * (x₃ - x₂) - 2 * y₂) =
        -(y₁ - y₂) * ((x₁ - x₂) ^ 2 * (x₃ - x₂)) - 2 * y₂ * (x₁ - x₂) ^ 3 := by
      dsimp only [ℓ]; field_simp [hdx_ne]
    rw [hm1, hnumX]
    linear_combination 2 * y₂ * h1
  have hRHSY : (2 * y₂ * (3 * x₂ * x₁ ^ 2 - 3 * x₂ ^ 2 * x₁ + (A : ℚ) * x₁ + ((B : ℚ) + x₂ ^ 3))
      - 2 * y₂ ^ 2 * (2 * y₁ - y₂)
      - (y₁ - y₂) * (x₁ - x₂) * (3 * x₂ ^ 2 + (A : ℚ))) = 0 ∨
      -(5 * (m : ℤ)) ≤ padicValRat p (2 * y₂ * (3 * x₂ * x₁ ^ 2 - 3 * x₂ ^ 2 * x₁ + (A : ℚ) * x₁ + ((B : ℚ) + x₂ ^ 3))
      - 2 * y₂ ^ 2 * (2 * y₁ - y₂)
      - (y₁ - y₂) * (x₁ - x₂) * (3 * x₂ ^ 2 + (A : ℚ))) := by
    have p1a := hv_mono (by omega : -(4 * (m : ℤ)) ≤ 0 + 0 + (-(2 * (m : ℤ)) + -(2 * (m : ℤ))))
      (hv_ge_mul (hv_ge_mul (hv_int 3) hvx2_ge) (hv_ge_mul hvx1_ge hvx1_ge))
    have p1b := hv_mono (by omega : -(4 * (m : ℤ)) ≤ 0 + (0 + 0) + -(2 * (m : ℤ)))
      (hv_ge_mul (hv_ge_mul (hv_int 3) (hv_ge_mul hvx2_ge hvx2_ge)) hvx1_ge)
    have p1c := hv_mono (by omega : -(4 * (m : ℤ)) ≤ 0 + -(2 * (m : ℤ)))
      (hv_ge_mul (hv_int A) hvx1_ge)
    have p1d := hv_mono (by omega : -(4 * (m : ℤ)) ≤ 0)
      (hv_ge_add (hv_int B) (hv_mono (by omega : (0 : ℤ) ≤ 0 + (0 + 0)) (hv_ge_mul hvx2_ge (hv_ge_mul hvx2_ge hvx2_ge))))
    have p1 := hv_mono (by omega : -(5 * (m : ℤ)) ≤ (0 + 0) + -(4 * (m : ℤ)))
      (hv_ge_mul (hv_ge_mul (hv_int 2) hvy2_ge) (hv_ge_add (hv_ge_add (hv_ge_sub p1a p1b) p1c) p1d))
    have p2a := hv_ge_sub (hv_mono (by omega : -(3 * (m : ℤ)) ≤ 0 + -(3 * (m : ℤ))) (hv_ge_mul (hv_int 2) hvy1_ge)) (hv_mono (by omega : -(3 * (m : ℤ)) ≤ 0) hvy2_ge)
    have p2 := hv_mono (by omega : -(5 * (m : ℤ)) ≤ (0 + (0 + 0)) + -(3 * (m : ℤ)))
      (hv_ge_mul (hv_ge_mul (hv_int 2) (hv_ge_mul hvy2_ge hvy2_ge)) p2a)
    have p3a := hv_ge_sub hvy1_ge (hv_mono (by omega : -(3 * (m : ℤ)) ≤ 0) hvy2_ge)
    have p3b := hv_ge_add (hv_mono (by omega : (0 : ℤ) ≤ 0 + (0 + 0)) (hv_ge_mul (hv_int 3) (hv_ge_mul hvx2_ge hvx2_ge))) (hv_int A)
    have p3 := hv_mono (by omega : -(5 * (m : ℤ)) ≤ (-(3 * (m : ℤ)) + -(2 * (m : ℤ))) + 0)
      (hv_ge_mul (hv_ge_mul p3a hvdx_ge) p3b)
    have hpow3 : x₂ * (x₂ * x₂) = x₂ ^ 3 := by ring
    simpa only [Int.cast_ofNat, sq, hpow3] using hv_ge_sub (hv_ge_sub p1 p2) p3
  have hy3_diff : y₃ - y₂ = 0 ∨ 0 < padicValRat p (y₃ - y₂) := by
    by_cases hne : y₃ - y₂ = 0
    · exact Or.inl hne
    · right
      have hv := hRHSY.resolve_left (by rw [← hnumY]; exact mul_ne_zero (pow_ne_zero 3 hdx_ne) hne)
      have hpd3 : padicValRat p ((x₁ - x₂) ^ 3) = 3 * padicValRat p (x₁ - x₂) := by
        simp [padicValRat.pow]
      rw [← hnumY, padicValRat.mul (pow_ne_zero 3 hdx_ne) hne, hpd3, hvdx] at hv
      omega
  obtain ⟨hy3, hry3⟩ := redMod_eq_of_val_sub_pos hy2 hy3_diff
  exact ⟨hx3, hrx3, hy3, hry3⟩
lemma redPt_fn_ns {p : ℕ} [Fact p.Prime] {A B : ℤ} (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hΔp : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0)
    {x y : ℚ} (h : (sc A B ℚ).Nonsingular x y) (hx : pInt p x) :
    (scMod (A : ZMod p) (B : ZMod p)).Nonsingular (redMod p x) (redMod p y) := by
  have : (scMod (A : ZMod p) (B : ZMod p)).IsElliptic := scMod_isEll hp2 hp3 hΔp
  have heq := sc_eq.mp h.left
  have hy : pInt p y := pInt_y_of_pInt_x heq hx
  refine (scMod (A : ZMod p) (B : ZMod p)).equation_iff_nonsingular.mp (scMod_eq.mpr ?_)
  obtain ⟨hy2p, hry2⟩ := pInt_pow hy 2
  obtain ⟨hx3p, hrx3⟩ := pInt_pow hx 3
  obtain ⟨hAxp, hrAx⟩ := pInt_mul (pInt_int A) hx
  obtain ⟨h1p, hr1⟩ := pInt_add hx3p hAxp
  obtain ⟨h2p, hr2⟩ := pInt_add h1p (pInt_int B)
  have hrhs := congrArg (redMod p) heq
  rw [hry2, hr2, hr1, hrx3, hrAx, redMod_int, redMod_int] at hrhs
  exact hrhs
noncomputable def redPt {p : ℕ} [Fact p.Prime] {A B : ℤ} (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hΔp : 4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2 ≠ 0) :
    Pt A B ℚ →+ (scMod (A : ZMod p) (B : ZMod p)).Point := by
  have : (sc A B ℚ).IsElliptic := sc_isEll hΔ
  have : (scMod (A : ZMod p) (B : ZMod p)).IsElliptic := scMod_isEll hp2 hp3 hΔp
  let f : Pt A B ℚ → (scMod (A : ZMod p) (B : ZMod p)).Point := fun
    | .zero => .zero
    | .some x y h =>
      if hx : (x.den : ZMod p) ≠ 0 then .some (redMod p x) (redMod p y) (redPt_fn_ns hp2 hp3 hΔp h hx) else .zero
  have hf_some : ∀ {x y : ℚ} (h : (sc A B ℚ).Nonsingular x y) (hx : pInt p x),
      f (.some x y h) = .some (redMod p x) (redMod p y) (redPt_fn_ns hp2 hp3 hΔp h hx) :=
    fun h hx => by dsimp only [f]; exact dif_pos hx
  have hf_none : ∀ {x y : ℚ} (h : (sc A B ℚ).Nonsingular x y) (hx : ¬ pInt p x),
      f (.some x y h) = .zero :=
    fun h hx => by dsimp only [f]; exact dif_neg hx
  have hneg : ∀ P, f (-P) = -(f P) := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
      change f (.some x ((sc A B ℚ).negY x y) ((WeierstrassCurve.Affine.nonsingular_neg x y).mpr h)) = -(f (.some x y h))
      simp only [f, sc_negY]
      split_ifs with hx
      · have hy := pInt_y_of_pInt_x (sc_eq.mp h.left) hx
        change Point.some _ _ _ = Point.some _ ((scMod _ _).negY _ _) _
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, by rw [scMod_negY, (pInt_neg hy).2]⟩
      · rfl
  have hinf_fin : ∀ {x₁ y₁ x₂ y₂} (h₁ : (sc A B ℚ).Nonsingular x₁ y₁) (h₂ : (sc A B ℚ).Nonsingular x₂ y₂),
      ¬ pInt p x₁ → pInt p x₂ →
      f (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = f (.some x₂ y₂ h₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ hx1 hx2
    have hne : x₁ ≠ x₂ := fun he => hx1 (he ▸ hx2)
    have hxy : ¬(x₁ = x₂ ∧ y₁ = (sc A B ℚ).negY x₂ y₂) := fun ⟨a, _⟩ => hne a
    rw [WeierstrassCurve.Affine.Point.add_some hxy]
    have hsl : (sc A B ℚ).slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
      WeierstrassCurve.Affine.slope_of_X_ne hne
    obtain ⟨hx3, hrx3, _, hry3⟩ := val_inf_add_fin (sc_eq.mp h₁.left) (sc_eq.mp h₂.left) hx1 hx2
    have hX : (sc A B ℚ).addX x₁ x₂ ((sc A B ℚ).slope x₁ x₂ y₁ y₂) =
        ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by rw [sc_addX, hsl]
    have hY : (sc A B ℚ).addY x₁ x₂ y₁ ((sc A B ℚ).slope x₁ x₂ y₁ y₂) =
        -(((y₁ - y₂) / (x₁ - x₂)) * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) - x₁) + y₁) := by
      rw [sc_addY, hsl]
    have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
    rw [hf_some hns3 (by rw [hX]; exact hx3), hf_some h₂ hx2, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [hX]; exact hrx3, by rw [hY]; exact hry3⟩
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simp [h0]))
    have := (Fact.out : p.Prime).two_le
    exact hp2 (by omega)
  have hadd : ∀ P Q, f (P + Q) = f P + f Q := fun P Q => by
    cases P with
    | zero => rw [← Point.zero_def, zero_add]; exact (zero_add (f Q)).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rw [← Point.zero_def, add_zero]; exact (add_zero (f (.some x₁ y₁ h₁))).symm
      | some x₂ y₂ h₂ =>
        by_cases hx1 : pInt p x₁
        · by_cases hx2 : pInt p x₂
          · have he₁ := sc_eq.mp h₁.left; have he₂ := sc_eq.mp h₂.left
            have hy1 := pInt_y_of_pInt_x he₁ hx1; have hy2 := pInt_y_of_pInt_x he₂ hx2
            by_cases hxy : x₁ = x₂ ∧ y₁ = (sc A B ℚ).negY x₂ y₂
            · rcases hxy with ⟨rfl, hy⟩
              rw [sc_negY] at hy; subst hy
              rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [sc_negY])]
              change 0 = f (.some x₁ (-y₂) h₁) + f (.some x₁ y₂ h₂)
              have : Point.some x₁ (-y₂) h₁ = -(Point.some x₁ y₂ h₂) := by
                rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨rfl, (sc_negY x₁ y₂).symm⟩
              rw [this, hneg, neg_add_cancel]
            · rw [WeierstrassCurve.Affine.Point.add_some hxy]
              let ℓ := (sc A B ℚ).slope x₁ x₂ y₁ y₂
              let x₃ := (sc A B ℚ).addX x₁ x₂ ℓ
              let y₃ := (sc A B ℚ).addY x₁ x₂ y₁ ℓ
              by_cases hrx : redMod p x₁ = redMod p x₂
              · by_cases hry : redMod p y₁ = -redMod p y₂
                · -- f P + f Q = 0, need ¬ pInt p x₃
                  have hsum0 : f (.some x₁ y₁ h₁) + f (.some x₂ y₂ h₂) = 0 := by
                    rw [hf_some h₁ hx1, hf_some h₂ hx2]
                    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hrx (by rw [scMod_negY]; exact hry)
                  rw [hsum0]
                  have hℓ_neg : padicValRat p ℓ < 0 := by
                    by_cases hry0 : redMod p y₁ = 0
                    · have hder_ne : 3 * redMod p x₁ ^ 2 + (A : ZMod p) ≠ 0 := by
                        intro h0
                        have hcb : redMod p x₁ ^ 3 + (A : ZMod p) * redMod p x₁ + (B : ZMod p) = 0 := by
                          have := scMod_eq.mp (redPt_fn_ns hp2 hp3 hΔp h₁ hx1).left
                          rw [hry0] at this; linear_combination -this
                        have hAq : (A : ZMod p) = -3 * redMod p x₁ ^ 2 := by linear_combination h0
                        have hBq : (B : ZMod p) = 2 * redMod p x₁ ^ 3 := by linear_combination hcb - redMod p x₁ * hAq
                        exact hΔp (by rw [hAq, hBq]; ring)
                      by_cases hne_x : x₁ = x₂
                      · subst hne_x
                        have h12 : y₁ = y₂ := by
                          have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination he₁ - he₂
                          rcases mul_eq_zero.mp this with h | h
                          · linarith
                          · exact absurd ⟨rfl, by rw [sc_negY]; linarith⟩ hxy
                        subst h12
                        have hy1_ne : y₁ ≠ 0 := fun h => hxy ⟨rfl, by rw [sc_negY, h, neg_zero]⟩
                        have hyn : y₁ ≠ -y₁ := fun h => hy1_ne (by linarith)
                        have hℓ_eq : ℓ = (3 * x₁ ^ 2 + (A : ℚ)) / (2 * y₁) := sc_slope_self hyn
                        have hden_ne : 2 * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy1_ne
                        have hden_pos : 0 < padicValRat p (2 * y₁) :=
                          (pZero_iff_padicValRat_pos hden_ne).mp
                            ⟨(pInt_mul (pInt_nat 2) hy1).1, by change redMod p (((2 : ℕ) : ℚ) * y₁) = 0; rw [(pInt_mul (pInt_nat 2) hy1).2, redMod_nat, hry0, mul_zero]⟩
                        have hnum_pInt := (pInt_add (pInt_mul (pInt_nat 3) (pInt_pow hx1 2).1).1 (pInt_int A)).1
                        have hnum_red : redMod p (3 * x₁ ^ 2 + (A : ℚ)) = 3 * redMod p x₁ ^ 2 + (A : ZMod p) := by
                          change redMod p (((3 : ℕ) : ℚ) * x₁ ^ 2 + (A : ℚ)) = _; rw [(pInt_add (pInt_mul (pInt_nat 3) (pInt_pow hx1 2).1).1 (pInt_int A)).2, (pInt_mul (pInt_nat 3) (pInt_pow hx1 2).1).2, (pInt_pow hx1 2).2, redMod_nat, redMod_int]; push_cast; rfl
                        have hnum_ne : 3 * x₁ ^ 2 + (A : ℚ) ≠ 0 := ne_zero_of_redMod_ne_zero (hnum_red.symm ▸ hder_ne)
                        have hnum_val : padicValRat p (3 * x₁ ^ 2 + (A : ℚ)) = 0 := by
                          have hnn := (pInt_iff_padicValRat_nonneg hnum_ne).mp hnum_pInt
                          have hnpos : ¬ 0 < padicValRat p (3 * x₁ ^ 2 + (A : ℚ)) := fun hp' =>
                            hder_ne (hnum_red ▸ ((pZero_iff_padicValRat_pos hnum_ne).mpr hp').2)
                          omega
                        rw [hℓ_eq, padicValRat.div hnum_ne hden_ne, hnum_val]; omega
                      · have hfac_eq : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ)) = (y₁ - y₂) * (y₁ + y₂) := by
                          linear_combination he₂ - he₁
                        have hy12_ne : y₁ + y₂ ≠ 0 := by
                          intro h0
                          have hmul0 : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ)) = 0 := by rw [hfac_eq, h0, mul_zero]
                          have hfac0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne_x)
                          have hr12 := (pInt_add (pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).1 (pInt_int A)).2
                          have hr0 := congrArg (redMod p) hfac0
                          rw [redMod_zero, hr12] at hr0
                          apply hder_ne
                          rw [(pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).2,
                            (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).2, (pInt_pow hx1 2).2,
                            (pInt_mul hx1 hx2).2, (pInt_pow hx2 2).2, redMod_int, ← hrx] at hr0
                          linear_combination hr0
                        have hℓ_eq : ℓ = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ)) / (y₁ + y₂) := by
                          dsimp only [ℓ]; rw [WeierstrassCurve.Affine.slope_of_X_ne hne_x]
                          field_simp [sub_ne_zero.mpr hne_x, hy12_ne]; linear_combination -hfac_eq
                        have hy12_pos : 0 < padicValRat p (y₁ + y₂) :=
                          (pZero_iff_padicValRat_pos hy12_ne).mp
                            ⟨(pInt_add hy1 hy2).1, by rw [(pInt_add hy1 hy2).2, hry, neg_add_cancel]⟩
                        have hnum_pInt := (pInt_add (pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).1 (pInt_int A)).1
                        have hnum_red : redMod p (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ)) = 3 * redMod p x₁ ^ 2 + (A : ZMod p) := by
                          rw [(pInt_add (pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).1 (pInt_int A)).2,
                            (pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).2,
                            (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).2,
                            (pInt_pow hx1 2).2, (pInt_mul hx1 hx2).2, (pInt_pow hx2 2).2, redMod_int, ← hrx]; ring
                        have hnum_ne : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ) ≠ 0 :=
                          ne_zero_of_redMod_ne_zero (hnum_red.symm ▸ hder_ne)
                        have hnum_val : padicValRat p (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ)) = 0 := by
                          have hnn := (pInt_iff_padicValRat_nonneg hnum_ne).mp hnum_pInt
                          have hnpos : ¬ 0 < padicValRat p (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ)) := fun hp' =>
                            hder_ne (hnum_red ▸ ((pZero_iff_padicValRat_pos hnum_ne).mpr hp').2)
                          omega
                        rw [hℓ_eq, padicValRat.div hnum_ne hy12_ne, hnum_val]; omega
                    · have hdx_ne : x₁ ≠ x₂ := by
                        intro he; subst he
                        have h12 : y₁ = y₂ := by
                          have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination he₁ - he₂
                          rcases mul_eq_zero.mp this with h | h
                          · linarith
                          · exact absurd ⟨rfl, by rw [sc_negY]; linarith⟩ hxy
                        subst h12
                        exact hry0 (mul_left_cancel₀ htwo_ne (by linear_combination hry))
                      have hℓ_eq : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hdx_ne
                      have hdy_red : redMod p (y₁ - y₂) = 2 * redMod p y₁ := by
                        rw [(pInt_sub hy1 hy2).2, show redMod p y₂ = -redMod p y₁ by linear_combination hry]; ring
                      have hdy_ne_z : redMod p (y₁ - y₂) ≠ 0 := hdy_red.symm ▸ mul_ne_zero htwo_ne hry0
                      have hdy_ne : y₁ - y₂ ≠ 0 := ne_zero_of_redMod_ne_zero hdy_ne_z
                      have hdy_val : padicValRat p (y₁ - y₂) = 0 := by
                        have hnn := (pInt_iff_padicValRat_nonneg hdy_ne).mp (pInt_sub hy1 hy2).1
                        have hnpos : ¬ 0 < padicValRat p (y₁ - y₂) := fun hp' =>
                          hdy_ne_z ((pZero_iff_padicValRat_pos hdy_ne).mpr hp').2
                        omega
                      have hdx_pos : 0 < padicValRat p (x₁ - x₂) :=
                        (pZero_iff_padicValRat_pos (sub_ne_zero.mpr hdx_ne)).mp
                          ⟨(pInt_sub hx1 hx2).1, by rw [(pInt_sub hx1 hx2).2, hrx, sub_self]⟩
                      rw [hℓ_eq, padicValRat.div hdy_ne (sub_ne_zero.mpr hdx_ne), hdy_val]; omega
                  have hℓ0 : ℓ ≠ 0 := fun h0 => by rw [h0, padicValRat.zero] at hℓ_neg; omega
                  have hx3_neg : ¬ pInt p x₃ := by
                    intro hx3p
                    have h12 : pInt p (x₁ + x₂) := (pInt_add hx1 hx2).1
                    have hℓ2_val : padicValRat p (ℓ ^ 2) = 2 * padicValRat p ℓ := by simp [padicValRat.pow]
                    have hℓ2_eq : ℓ ^ 2 = x₃ + (x₁ + x₂) := by dsimp only [x₃]; rw [sc_addX]; ring
                    have hℓ2_p : pInt p (ℓ ^ 2) := hℓ2_eq ▸ (pInt_add hx3p h12).1
                    have := (pInt_iff_padicValRat_nonneg (pow_ne_zero 2 hℓ0)).mp hℓ2_p
                    omega
                  exact hf_none (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy) hx3_neg
                · -- Same x mod p, same nonzero y mod p -> tangent slope
                  have h12_eq : redMod p y₁ = redMod p y₂ := by
                    have hsq : redMod p y₁ ^ 2 = redMod p y₂ ^ 2 := by
                      have e1 := scMod_eq.mp (redPt_fn_ns hp2 hp3 hΔp h₁ hx1).left
                      have e2 := scMod_eq.mp (redPt_fn_ns hp2 hp3 hΔp h₂ hx2).left
                      rw [e1, e2, hrx]
                    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right hry
                  have hy10 : redMod p y₁ ≠ 0 := fun h0 => hry (by rw [← h12_eq, h0, neg_zero])
                  have hy12_ne : y₁ + y₂ ≠ 0 := ne_zero_of_redMod_ne_zero (by
                    rw [(pInt_add hy1 hy2).2, ← h12_eq, ← two_mul]; exact mul_ne_zero htwo_ne hy10)
                  have hℓ_eq : ℓ = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (A : ℚ)) / (y₁ + y₂) := by
                    by_cases hdx : x₁ = x₂
                    · subst hdx
                      have h12 : y₁ = y₂ := by
                        have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination he₁ - he₂
                        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hy12_ne)
                      subst h12
                      have hyn : y₁ ≠ -y₁ := fun h => hy12_ne (by linarith)
                      dsimp only [ℓ]; rw [sc_slope_self hyn]; ring
                    · dsimp only [ℓ]; rw [WeierstrassCurve.Affine.slope_of_X_ne hdx]
                      field_simp [sub_ne_zero.mpr hdx, hy12_ne]; linear_combination he₁ - he₂
                  have hnum_p := (pInt_add (pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).1 (pInt_int A)).1
                  have hden_p := (pInt_add hy1 hy2).1
                  have hden_r : redMod p (y₁ + y₂) = 2 * redMod p y₁ := by rw [(pInt_add hy1 hy2).2, ← h12_eq]; ring
                  have hden_ne : redMod p (y₁ + y₂) ≠ 0 := hden_r.symm ▸ mul_ne_zero htwo_ne hy10
                  obtain ⟨hℓp, hℓr⟩ := hℓ_eq ▸ pInt_div hnum_p hden_p hden_ne
                  have hℓr' : redMod p ℓ = (scMod (A : ZMod p) (B : ZMod p)).slope
                      (redMod p x₁) (redMod p x₂) (redMod p y₁) (redMod p y₂) := by
                    rw [WeierstrassCurve.Affine.slope_of_Y_ne hrx (by rw [scMod_negY]; exact fun h => mul_ne_zero htwo_ne hy10 (by rw [← h12_eq] at h; linear_combination h)), scMod_negY]
                    rw [hℓr, (pInt_add (pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).1 (pInt_int A)).2,
                      (pInt_add (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).1 (pInt_pow hx2 2).1).2,
                      (pInt_add (pInt_pow hx1 2).1 (pInt_mul hx1 hx2).1).2,
                      (pInt_pow hx1 2).2, (pInt_mul hx1 hx2).2, (pInt_pow hx2 2).2, redMod_int, hden_r]
                    have ha1 : (scMod (A : ZMod p) (B : ZMod p)).a₁ = 0 := rfl
                    have ha2 : (scMod (A : ZMod p) (B : ZMod p)).a₂ = 0 := rfl
                    have ha4 : (scMod (A : ZMod p) (B : ZMod p)).a₄ = (A : ZMod p) := rfl
                    rw [ha1, ha2, ha4, ← hrx]; ring
                  have hx3p : pInt p x₃ := by
                    dsimp only [x₃]; rw [sc_addX]
                    exact (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).1
                  have hx3r : redMod p x₃ = (scMod (A : ZMod p) (B : ZMod p)).addX
                      (redMod p x₁) (redMod p x₂) (redMod p ℓ) := by
                    dsimp only [x₃]; rw [sc_addX, scMod_addX,
                      (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).2,
                      (pInt_sub (pInt_pow hℓp 2).1 hx1).2, (pInt_pow hℓp 2).2]
                  have hy3r : redMod p y₃ = (scMod (A : ZMod p) (B : ZMod p)).addY
                      (redMod p x₁) (redMod p x₂) (redMod p y₁) (redMod p ℓ) := by
                    have hx3_sub : pInt p (ℓ ^ 2 - x₁ - x₂ - x₁) :=
                      (pInt_sub (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).1 hx1).1
                    dsimp only [y₃]; rw [sc_addY, scMod_addY,
                      (pInt_neg (pInt_add (pInt_mul hℓp hx3_sub).1 hy1).1).2,
                      (pInt_add (pInt_mul hℓp hx3_sub).1 hy1).2, (pInt_mul hℓp hx3_sub).2,
                      (pInt_sub (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).1 hx1).2,
                      (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).2,
                      (pInt_sub (pInt_pow hℓp 2).1 hx1).2, (pInt_pow hℓp 2).2]
                  have hxy_m : ¬(redMod p x₁ = redMod p x₂ ∧ redMod p y₁ = (scMod (A : ZMod p) (B : ZMod p)).negY (redMod p x₂) (redMod p y₂)) :=
                    fun ⟨_, hh⟩ => hry (by rwa [scMod_negY] at hh)
                  have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                  rw [hf_some hns3 hx3p, hf_some h₁ hx1, hf_some h₂ hx2,
                    WeierstrassCurve.Affine.Point.add_some hxy_m, WeierstrassCurve.Affine.Point.some.injEq]
                  exact ⟨by rw [hx3r, hℓr'], by rw [hy3r, hℓr']⟩
              · -- Different x mod p -> secant slope
                have hdx_ne : x₁ ≠ x₂ := fun he => hrx (congrArg (redMod p) he)
                have hdx_z : redMod p (x₁ - x₂) ≠ 0 := by rw [(pInt_sub hx1 hx2).2]; exact sub_ne_zero.mpr hrx
                have hℓ_eq : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hdx_ne
                obtain ⟨hℓp, hℓr⟩ := hℓ_eq ▸ pInt_div (pInt_sub hy1 hy2).1 (pInt_sub hx1 hx2).1 hdx_z
                have hℓr' : redMod p ℓ = (scMod (A : ZMod p) (B : ZMod p)).slope
                    (redMod p x₁) (redMod p x₂) (redMod p y₁) (redMod p y₂) := by
                  rw [hℓr, (pInt_sub hy1 hy2).2, (pInt_sub hx1 hx2).2,
                    WeierstrassCurve.Affine.slope_of_X_ne hrx]
                have hx3p : pInt p x₃ := by
                  dsimp only [x₃]; rw [sc_addX]
                  exact (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).1
                have hx3r : redMod p x₃ = (scMod (A : ZMod p) (B : ZMod p)).addX
                    (redMod p x₁) (redMod p x₂) (redMod p ℓ) := by
                  dsimp only [x₃]; rw [sc_addX, scMod_addX,
                    (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).2,
                    (pInt_sub (pInt_pow hℓp 2).1 hx1).2, (pInt_pow hℓp 2).2]
                have hy3r : redMod p y₃ = (scMod (A : ZMod p) (B : ZMod p)).addY
                    (redMod p x₁) (redMod p x₂) (redMod p y₁) (redMod p ℓ) := by
                  have hx3_sub : pInt p (ℓ ^ 2 - x₁ - x₂ - x₁) :=
                    (pInt_sub (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).1 hx1).1
                  dsimp only [y₃]; rw [sc_addY, scMod_addY,
                    (pInt_neg (pInt_add (pInt_mul hℓp hx3_sub).1 hy1).1).2,
                    (pInt_add (pInt_mul hℓp hx3_sub).1 hy1).2, (pInt_mul hℓp hx3_sub).2,
                    (pInt_sub (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).1 hx1).2,
                    (pInt_sub (pInt_sub (pInt_pow hℓp 2).1 hx1).1 hx2).2,
                    (pInt_sub (pInt_pow hℓp 2).1 hx1).2, (pInt_pow hℓp 2).2]
                have hxy_m : ¬(redMod p x₁ = redMod p x₂ ∧ redMod p y₁ = (scMod (A : ZMod p) (B : ZMod p)).negY (redMod p x₂) (redMod p y₂)) :=
                  fun ⟨a, _⟩ => hrx a
                have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                rw [hf_some hns3 hx3p, hf_some h₁ hx1, hf_some h₂ hx2,
                  WeierstrassCurve.Affine.Point.add_some hxy_m, WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨by rw [hx3r, hℓr'], by rw [hy3r, hℓr']⟩
          · -- P finite, Q infinite
            rw [add_comm, hinf_fin h₂ h₁ hx2 hx1, hf_none h₂ hx2, ← Point.zero_def, add_zero]
        · by_cases hx2 : pInt p x₂
          · -- P infinite, Q finite
            rw [hinf_fin h₁ h₂ hx1 hx2, hf_none h₁ hx1, ← Point.zero_def, zero_add]
          · -- Both P and Q infinite
            set P : Pt A B ℚ := .some x₁ y₁ h₁
            set Q : Pt A B ℚ := .some x₂ y₂ h₂
            have hfP : f P = 0 := hf_none h₁ hx1
            have hfQ : f Q = 0 := hf_none h₂ hx2
            rw [hfP, hfQ, zero_add]
            cases hPQ : P + Q with
            | zero => rfl
            | some x₃ y₃ h₃ =>
              by_contra hne
              have hx3 : pInt p x₃ := by
                by_contra hn; exact hne (hf_none h₃ hn)
              have hstep : f ((-P) + (P + Q)) = f (P + Q) := by
                rw [hPQ]
                exact hinf_fin ((WeierstrassCurve.Affine.nonsingular_neg x₁ y₁).mpr h₁) h₃ hx1 hx3
              have hPQ_eq : (-P) + (P + Q) = Q := by abel
              rw [hPQ_eq, hfQ, hPQ] at hstep
              exact hne hstep.symm
  exact ⟨⟨f, rfl⟩, hadd⟩
def checkChunk (p a b g : ℕ) : ℕ → List ℕ → Option ℕ
  | _, [] => some 0
  | x, w :: ws =>
    let rhs := (x * x * x + a * x + b) % p
    let c? :=
      if rhs == 0 then some 1
      else
        let ww := (w * w) % p
        if ww == rhs then some 2
        else if ww == (g * rhs) % p then some 0
        else none
    match c?, checkChunk p a b g (x + 1) ws with
    | some c, some s => some (c + s)
    | _, _ => none
def checkChunks (p a b g : ℕ) : ℕ → List (List ℕ) → Option (ℕ × ℕ)
  | x, [] => some (x, 0)
  | x, ch :: chs =>
    match checkChunk p a b g x ch, checkChunks p a b g (x + ch.length) chs with
    | some c, some (x', s) => some (x', c + s)
    | _, _ => none
def checkCardWit (p a b g N : ℕ) (chunks : List (List ℕ)) : Bool :=
  match checkChunks p a b g 0 chunks with
  | some (x, s) => (x == p) && (1 + s == N)
  | none => false
lemma checkChunk_sound {p a b g : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2)
    (hgnr : ¬ IsSquare (g : ZMod p)) (x : ℕ) (ws : List ℕ) (s : ℕ)
    (h : checkChunk p a b g x ws = some s) :
    s = ∑ i ∈ Finset.range ws.length,
      (let rhs : ZMod p := ((x + i : ℕ) : ZMod p) ^ 3 + (a : ZMod p) * ((x + i : ℕ) : ZMod p) + (b : ZMod p)
       if rhs = 0 then 1 else if IsSquare rhs then 2 else 0) := by
  induction ws generalizing x s with
  | nil => simp [checkChunk] at h; simp [← h]
  | cons w ws ih =>
    dsimp only [checkChunk] at h
    set rhsN := (x * x * x + a * x + b) % p
    set rhsZ : ZMod p := (x : ZMod p) ^ 3 + (a : ZMod p) * (x : ZMod p) + (b : ZMod p)
    have hrhs_eq : (rhsN : ZMod p) = rhsZ := by
      dsimp only [rhsN, rhsZ]; rw [ZMod.natCast_mod]; push_cast; ring
    have hrhs_lt : rhsN < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hstep : ∃ c s',
        checkChunk p a b g (x + 1) ws = some s' ∧
        s = c + s' ∧
        c = (if rhsZ = 0 then 1 else if IsSquare rhsZ then 2 else 0) := by
      by_cases h0 : rhsN = 0
      · have hz0 : rhsZ = 0 := by rw [← hrhs_eq, h0, Nat.cast_zero]
        cases hws : checkChunk p a b g (x + 1) ws with
        | none => simp [h0, hws] at h
        | some s' =>
          simp only [h0, beq_self_eq_true, if_true, hws, Option.some.injEq] at h
          exact ⟨1, s', rfl, h.symm, by simp [hz0]⟩
      · have hz0 : rhsZ ≠ 0 := fun hz => h0 (by
          have := congrArg ZMod.val (hrhs_eq.trans hz)
          rwa [ZMod.val_natCast_of_lt hrhs_lt, ZMod.val_zero] at this)
        by_cases hsq_b : (w * w) % p = rhsN
        · have hsq : IsSquare rhsZ := by
            refine ⟨(w : ZMod p), ?_⟩
            have hm := congrArg (Nat.cast (R := ZMod p)) hsq_b
            rw [hrhs_eq, ZMod.natCast_mod, Nat.cast_mul] at hm; exact hm.symm
          cases hws : checkChunk p a b g (x + 1) ws with
          | none => simp [h0, hsq_b, hws] at h
          | some s' =>
            simp only [show (rhsN == 0) = false from by simp [h0], Bool.false_eq_true, if_false,
              show ((w * w) % p == rhsN) = true from beq_iff_eq.mpr hsq_b, if_true, hws, Option.some.injEq] at h
            exact ⟨2, s', rfl, h.symm, by simp [hz0, hsq]⟩
        · by_cases hnsq_b : (w * w) % p = (g * rhsN) % p
          · have hnsq : ¬ IsSquare rhsZ := by
              rintro ⟨r, hr⟩
              have hr0 : r ≠ 0 := fun h' => hz0 (by rw [hr, h', mul_zero])
              apply hgnr
              have hm := congrArg (Nat.cast (R := ZMod p)) hnsq_b
              rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hrhs_eq, hr] at hm
              refine ⟨(w : ZMod p) * r⁻¹, ?_⟩
              field_simp [hr0]; linear_combination -hm
            cases hws : checkChunk p a b g (x + 1) ws with
            | none => simp [h0, hnsq_b, hws] at h
            | some s' =>
              simp only [show (rhsN == 0) = false from by simp [h0], Bool.false_eq_true, if_false,
                show ((w * w) % p == rhsN) = false from by simp [hsq_b],
                show ((w * w) % p == (g * rhsN) % p) = true from beq_iff_eq.mpr hnsq_b, if_true, hws, Option.some.injEq] at h
              exact ⟨0, s', rfl, h.symm, by simp [hz0, hnsq]⟩
          · simp [h0, hsq_b, hnsq_b] at h
    obtain ⟨c, s', hws, rfl, rfl⟩ := hstep
    rw [ih (x + 1) s' hws, List.length_cons, Finset.sum_range_succ']
    rw [add_comm]
    simp only [Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show x + 1 + i = x + (i + 1) by omega]
lemma checkChunks_sound {p a b g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hgnr : ¬ IsSquare (g : ZMod p)) (x : ℕ) (chs : List (List ℕ)) (x' s : ℕ)
    (h : checkChunks p a b g x chs = some (x', s)) :
    s = ∑ i ∈ Finset.range (x' - x),
      (let rhs : ZMod p := ((x + i : ℕ) : ZMod p) ^ 3 + (a : ZMod p) * ((x + i : ℕ) : ZMod p) + (b : ZMod p)
       if rhs = 0 then 1 else if IsSquare rhs then 2 else 0) ∧ x ≤ x' := by
  induction chs generalizing x x' s with
  | nil => simp [checkChunks] at h; rcases h with ⟨rfl, rfl⟩; simp
  | cons ch chs ih =>
    dsimp only [checkChunks] at h
    cases hc : checkChunk p a b g x ch with
    | none => simp [hc] at h
    | some c =>
      cases hcs : checkChunks p a b g (x + ch.length) chs with
      | none => simp [hc, hcs] at h
      | some p' =>
        rcases p' with ⟨x1, s1⟩
        simp only [hc, hcs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hs1, hle⟩ := ih (x + ch.length) x1 s1 hcs
        have hc_eq := checkChunk_sound hp2 hgnr x ch c hc
        refine ⟨?_, by omega⟩
        rw [hc_eq, hs1]
        have hsplit : Finset.range (x1 - x) = Finset.range ch.length ∪ (Finset.range (x1 - (x + ch.length))).image (fun i => ch.length + i) := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hi
            by_cases hlt : i < ch.length
            · exact Or.inl hlt
            · exact Or.inr ⟨i - ch.length, by omega, by omega⟩
          · rintro (hi | ⟨j, hj, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.range ch.length) ((Finset.range (x1 - (x + ch.length))).image (fun i => ch.length + i)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_range, Finset.mem_image] at h1 h2
          obtain ⟨j, _, rfl⟩ := h2; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ he => by omega)]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [show x + (ch.length + i) = x + ch.length + i by omega]
lemma finite_scMod {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Finite (scMod a b).Point := by
  let g : (scMod a b).Point → Option (ZMod p × ZMod p) := fun
    | .zero => none
    | .some x y _ => some (x, y)
  refine Finite.of_injective g fun P Q h => ?_
  cases P with
  | zero => cases Q with | zero => rfl | some _ _ _ => simp [g] at h
  | some x1 y1 _ => cases Q with | zero => simp [g] at h | some x2 y2 _ =>
    simp only [g, Option.some.injEq, Prod.mk.injEq] at h
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr h
lemma card_scMod_eq_of_wit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hp_lt : p < 2048) (a b g N : ℕ) (wits : List (List ℕ))
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0)
    (hgnr_b : modPow g ((p - 1) / 2) p 11 = p - 1)
    (hwit : checkCardWit p a b g N wits = true) :
    Nat.card (scMod (a : ZMod p) (b : ZMod p)).Point = N := by
  classical
  have hpP : p.Prime := Fact.out
  have : (scMod (a : ZMod p) (b : ZMod p)).IsElliptic := scMod_isEll hp2 hp3 hΔ
  have : Finite (scMod (a : ZMod p) (b : ZMod p)).Point := finite_scMod _ _
  have : Fintype (scMod (a : ZMod p) (b : ZMod p)).Point := Fintype.ofFinite _
  let W := scMod (a : ZMod p) (b : ZMod p)
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    have := hpP.eq_two_or_odd.resolve_left hp2; omega
  have hgnr : ¬ IsSquare (g : ZMod p) := by
    rintro ⟨r, hr⟩
    have hpow : (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
      have hm := modPow_cast g ((p - 1) / 2) p 11 (by omega)
      rw [hgnr_b] at hm
      rw [← hm, Nat.cast_sub (by have := hpP.pos; omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hr0 : r ≠ 0 := by
      intro h0
      have hg0 : (g : ZMod p) = 0 := by rw [hr, h0, mul_zero]
      have hpos : (p - 1) / 2 ≠ 0 := by
        have := hpP.two_le; have := hpP.eq_two_or_odd.resolve_left hp2; omega
      rw [hg0, zero_pow hpos] at hpow
      exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) hpow.symm
    have h1 : (g : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hr, ← sq, ← pow_mul, hodd]
      exact ZMod.pow_card_sub_one_eq_one hr0
    have h1m : (1 : ZMod p) = -1 := h1.symm.trans hpow
    have h2 : (2 : ZMod p) = 0 := by linear_combination h1m
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2))
    have := hpP.two_le; exact hp2 (by omega)
  have hsum_eq : ∃ s, checkChunks p a b g 0 wits = some (p, s) ∧ 1 + s = N := by
    unfold checkCardWit at hwit
    cases hch : checkChunks p a b g 0 wits with
    | none => simp [hch] at hwit
    | some p' =>
      rcases p' with ⟨x, s⟩
      simp only [hch, Bool.and_eq_true, beq_iff_eq] at hwit
      exact ⟨s, by rw [hwit.1], hwit.2⟩
  obtain ⟨s, hchs, hNs⟩ := hsum_eq
  have hs_eq := (checkChunks_sound hp2 hgnr 0 wits p s hchs).1
  simp only [Nat.sub_zero, zero_add] at hs_eq
  let fiber (x : ZMod p) : Finset W.Point :=
    (Finset.univ.filter fun y : ZMod p => W.Nonsingular x y).image fun y =>
      if h : W.Nonsingular x y then .some x y h else .zero
  have hfiber_card : ∀ x : ZMod p, (fiber x).card =
      let rhs : ZMod p := x ^ 3 + (a : ZMod p) * x + (b : ZMod p)
      if rhs = 0 then 1 else if IsSquare rhs then 2 else 0 := by
    intro x
    set rhsZ : ZMod p := x ^ 3 + (a : ZMod p) * x + (b : ZMod p)
    have hinj : Set.InjOn (fun y : ZMod p => if h : W.Nonsingular x y then Point.some x y h else .zero)
        ↑(Finset.univ.filter fun y : ZMod p => W.Nonsingular x y) := by
      intro y1 h1 y2 h2 he
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      simp only [dif_pos h1', dif_pos h2', WeierstrassCurve.Affine.Point.some.injEq] at he
      exact he.2
    rw [Finset.card_image_of_injOn hinj]
    have hns_iff : ∀ y : ZMod p, W.Nonsingular x y ↔ y ^ 2 = rhsZ := fun y => by
      rw [← W.equation_iff_nonsingular, scMod_eq]
    by_cases h0 : rhsZ = 0
    · have hfilt : (Finset.univ.filter fun y : ZMod p => W.Nonsingular x y) = {0} := by
        ext y; simp [hns_iff, h0]
      simp [hfilt, h0]
    · by_cases hsq : IsSquare rhsZ
      · obtain ⟨r, hr⟩ := hsq
        have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
        have hrne : r ≠ -r := fun h => by
          have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
          have h2 : (2 : ZMod p) = 0 := (mul_eq_zero.mp h2r).resolve_right hr0
          have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2))
          have := hpP.two_le; exact hp2 (by omega)
        have hfilt : (Finset.univ.filter fun y : ZMod p => W.Nonsingular x y) = {r, -r} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hns_iff, Finset.mem_insert,
            Finset.mem_singleton, hr, ← sq]
          exact sq_eq_sq_iff_eq_or_eq_neg
        simp [hfilt, h0, show IsSquare rhsZ from ⟨r, hr⟩, hrne]
      · have hfilt : (Finset.univ.filter fun y : ZMod p => W.Nonsingular x y) = ∅ := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hns_iff, Finset.notMem_empty, iff_false]
          intro hy; exact hsq ⟨y, by rw [← sq, hy]⟩
        simp [hfilt, h0, hsq]
  let S : Finset W.Point := insert .zero (Finset.univ.biUnion fiber)
  have hS : (S : Set W.Point) = Set.univ := by
    ext P; simp only [Set.mem_univ, iff_true, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and, fiber, Finset.mem_image, Finset.mem_filter]
    cases P with
    | zero => exact Or.inl rfl
    | some x y h => exact Or.inr ⟨x, y, h, by simp [dif_pos h]⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod p))) fiber := by
    intro x1 _ x2 _ hne
    refine Finset.disjoint_left.mpr fun P h1 h2 => hne ?_
    simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨y1, hy1, rfl⟩ := h1; obtain ⟨y2, hy2, he⟩ := h2
    simp only [dif_pos hy1, dif_pos hy2, WeierstrassCurve.Affine.Point.some.injEq] at he
    exact he.1.symm
  have hz_not : (Point.zero : W.Point) ∉ Finset.univ.biUnion fiber := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_image, Finset.mem_filter]
    rintro ⟨x, y, hy, he⟩; simp [dif_pos hy] at he
  have hcard_eq : Nat.card W.Point = S.card := by
    have heq : S = Finset.univ := by
      ext P; have := Set.ext_iff.mp hS P; simpa using this
    rw [heq, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [hcard_eq, Finset.card_insert_of_notMem hz_not, Finset.card_biUnion hdisj, add_comm, ← hNs, hs_eq]
  congr 1
  have hbij : (∑ x : ZMod p, (fiber x).card) =
      ∑ x : Fin p,
        (let rhs : ZMod p := (x.val : ZMod p) ^ 3 + (a : ZMod p) * (x.val : ZMod p) + (b : ZMod p)
         if rhs = 0 then 1 else if IsSquare rhs then 2 else 0) := by
    refine Finset.sum_bij (fun (x : ZMod p) _ => (⟨x.val, ZMod.val_lt x⟩ : Fin p))
      (fun _ _ => Finset.mem_univ _)
      (fun x1 _ x2 _ h => ZMod.val_injective p (congrArg Fin.val h))
      (fun i _ => ⟨(i.val : ZMod p), Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩)
      (fun x _ => by rw [hfiber_card x]; dsimp only; rw [ZMod.natCast_zmod_val])
  rw [hbij, Fin.sum_univ_eq_sum_range (fun x =>
    let rhs : ZMod p := (x : ZMod p) ^ 3 + (a : ZMod p) * (x : ZMod p) + (b : ZMod p)
    if rhs = 0 then 1 else if IsSquare rhs then 2 else 0) p]
lemma exists_zmod3_proj {M : Type*} [AddCommGroup M] [Finite M]
    (h3 : 3 ∣ Nat.card M) (h9 : ¬ 9 ∣ Nat.card M)
    (G : M) (hG0 : G ≠ 0) (hG3 : (3 : ℕ) • G = 0) :
    ∃ φ : M →+ ZMod 3, ∀ Q : M, ((φ Q).val : ℕ) • G = (Nat.card M / 3) • Q := by
  classical
  have : Fintype M := Fintype.ofFinite M
  have hcard : Fintype.card M = Nat.card M := (Nat.card_eq_fintype_card).symm
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hG20 : (2 : ℕ) • G ≠ 0 := fun h => hG0 (by
    calc G = (2 : ℕ) • G + G := by rw [h, zero_add]
      _ = (3 : ℕ) • G := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
      _ = 0 := hG3)
  have hG2G : (2 : ℕ) • G ≠ G := fun h => hG0 (by
    have := congrArg (fun X => X - G) h; simpa [two_nsmul] using this)
  have hgen : ∀ H : M, (3 : ℕ) • H = 0 → H = 0 ∨ H = G ∨ H = (2 : ℕ) • G := by
    intro H hH3
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hH0, hHG, hH2G⟩
    have hsmul : ∀ (a b : ZMod 3) (X : M), (3 : ℕ) • X = 0 →
        (a + b).val • X = a.val • X + b.val • X := fun a b X hX3 => by
      fin_cases a <;> fin_cases b
      · change (0 : ZMod 3).val • X = (0 : ZMod 3).val • X + (0 : ZMod 3).val • X; simp only [hv0, zero_nsmul, add_zero]
      · change (1 : ZMod 3).val • X = (0 : ZMod 3).val • X + (1 : ZMod 3).val • X; simp [hv0, hv1]
      · change (2 : ZMod 3).val • X = (0 : ZMod 3).val • X + (2 : ZMod 3).val • X; simp [hv0, hv2]
      · change (1 : ZMod 3).val • X = (1 : ZMod 3).val • X + (0 : ZMod 3).val • X; simp [hv0, hv1]
      · change (2 : ZMod 3).val • X = (1 : ZMod 3).val • X + (1 : ZMod 3).val • X; simp [hv1, hv2, two_nsmul]
      · change (0 : ZMod 3).val • X = (1 : ZMod 3).val • X + (2 : ZMod 3).val • X
        rw [hv0, hv1, hv2, zero_nsmul, ← add_nsmul, show (1 : ℕ) + 2 = 3 from rfl, hX3]
      · change (2 : ZMod 3).val • X = (2 : ZMod 3).val • X + (0 : ZMod 3).val • X; simp [hv0, hv2]
      · change (0 : ZMod 3).val • X = (2 : ZMod 3).val • X + (1 : ZMod 3).val • X
        rw [hv0, hv1, hv2, zero_nsmul, ← add_nsmul, show (2 : ℕ) + 1 = 3 from rfl, hX3]
      · change (1 : ZMod 3).val • X = (2 : ZMod 3).val • X + (2 : ZMod 3).val • X
        rw [hv1, hv2, ← add_nsmul, show (2 : ℕ) + 2 = 3 + 1 from rfl, add_nsmul, hX3, zero_add]
    let f : ZMod 3 × ZMod 3 →+ M :=
      { toFun ab := ab.1.val • G + ab.2.val • H
        map_zero' := by simp [hv0]
        map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
          change (a1 + a2).val • G + (b1 + b2).val • H =
            (a1.val • G + b1.val • H) + (a2.val • G + b2.val • H)
          rw [hsmul a1 a2 G hG3, hsmul b1 b2 H hH3]; abel }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      change a.val • G + b.val • H = 0 at hab
      fin_cases a <;> fin_cases b
      · rfl
      · change (0 : ZMod 3).val • G + (1 : ZMod 3).val • H = 0 at hab
        exact (hH0 (by simpa [hv0, hv1] using hab)).elim
      · change (0 : ZMod 3).val • G + (2 : ZMod 3).val • H = 0 at hab
        have h2H : (2 : ℕ) • H = 0 := by simpa [hv0, hv2] using hab
        exact (hH0 (by
          calc H = (2 : ℕ) • H + H := by rw [h2H, zero_add]
            _ = (3 : ℕ) • H := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
            _ = 0 := hH3)).elim
      · change (1 : ZMod 3).val • G + (0 : ZMod 3).val • H = 0 at hab
        exact (hG0 (by simpa [hv0, hv1] using hab)).elim
      · change (1 : ZMod 3).val • G + (1 : ZMod 3).val • H = 0 at hab
        have h1 : G + H = 0 := by simpa [hv1] using hab
        exact (hH2G (by
          have hnegH : H = -G := eq_neg_of_add_eq_zero_right h1
          calc H = -G := hnegH
            _ = (3 : ℕ) • G - G := by rw [hG3, zero_sub]
            _ = (2 : ℕ) • G := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; abel)).elim
      · change (1 : ZMod 3).val • G + (2 : ZMod 3).val • H = 0 at hab
        have h1 : G + (2 : ℕ) • H = 0 := by simpa [hv1, hv2] using hab
        exact (hHG (by
          calc H = H + (G + (2 : ℕ) • H) := by rw [h1, add_zero]
            _ = G + (3 : ℕ) • H := by rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]; abel
            _ = G := by rw [hH3, add_zero])).elim
      · change (2 : ZMod 3).val • G + (0 : ZMod 3).val • H = 0 at hab
        have h2G : (2 : ℕ) • G = 0 := by simpa [hv0, hv2] using hab
        exact (hG20 h2G).elim
      · change (2 : ZMod 3).val • G + (1 : ZMod 3).val • H = 0 at hab
        have h1 : (2 : ℕ) • G + H = 0 := by simpa [hv1, hv2] using hab
        exact (hHG (by
          have hnegH : H = -((2 : ℕ) • G) := eq_neg_of_add_eq_zero_right h1
          calc H = -((2 : ℕ) • G) := hnegH
            _ = (3 : ℕ) • G - (2 : ℕ) • G := by rw [hG3, zero_sub]
            _ = G := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; abel)).elim
      · change (2 : ZMod 3).val • G + (2 : ZMod 3).val • H = 0 at hab
        have h1 : (2 : ℕ) • G + (2 : ℕ) • H = 0 := by simpa [hv2] using hab
        exact (hH2G (by
          calc H = (2 : ℕ) • G + (2 : ℕ) • H + H := by rw [h1, zero_add]
            _ = (2 : ℕ) • G + (3 : ℕ) • H := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; abel
            _ = (2 : ℕ) • G := by rw [hH3, add_zero])).elim
    have hcard_range : Nat.card f.range = 9 := by
      have e : ZMod 3 × ZMod 3 ≃ f.range := Equiv.ofBijective (fun x => ⟨f x, ⟨x, rfl⟩⟩)
        ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
      rw [← Nat.card_congr e]; simp
    have hdvd : Nat.card f.range ∣ Nat.card M := by
      let S : Subgroup (Multiplicative M) := AddSubgroup.toSubgroup f.range
      have h1 : Nat.card S ∣ Nat.card (Multiplicative M) := Subgroup.card_subgroup_dvd_card S
      have h2 : Nat.card S = Nat.card f.range :=
        Nat.card_congr (Equiv.ofBijective (fun x => ⟨Multiplicative.toAdd x.1, x.2⟩)
          ⟨fun _ _ h => Subtype.ext (Multiplicative.toAdd.injective (congrArg Subtype.val h)),
           fun ⟨x, hx⟩ => ⟨⟨Multiplicative.ofAdd x, hx⟩, rfl⟩⟩)
      rwa [h2] at h1
    rw [hcard_range] at hdvd
    exact h9 hdvd
  let ψ : M → ZMod 3 := fun Q =>
    let H := (Nat.card M / 3) • Q
    if H = 0 then 0 else if H = G then 1 else 2
  have hspec : ∀ Q : M, (ψ Q).val • G = (Nat.card M / 3) • Q := fun Q => by
    have hQ3 : (3 : ℕ) • ((Nat.card M / 3) • Q) = 0 := by
      rw [← mul_nsmul, Nat.div_mul_cancel h3, ← hcard]
      exact card_nsmul_eq_zero
    rcases hgen _ hQ3 with h0 | h1 | h2
    · dsimp only [ψ]; rw [if_pos h0, hv0, zero_nsmul, h0]
    · dsimp only [ψ]; rw [if_neg (h1.symm ▸ hG0), if_pos h1, hv1, one_nsmul, h1]
    · dsimp only [ψ]; rw [if_neg (h2.symm ▸ hG20), if_neg (h2.symm ▸ hG2G), hv2, h2]
  have hz3_inj : ∀ a b : ZMod 3, a.val • G = b.val • G → a = b := fun a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hG0 (by change (0 : ZMod 3).val • G = (1 : ZMod 3).val • G at hab; simpa [hv0, hv1] using hab.symm)).elim
    · exact (hG20 (by change (0 : ZMod 3).val • G = (2 : ZMod 3).val • G at hab; simpa [hv0, hv2] using hab.symm)).elim
    · exact (hG0 (by change (1 : ZMod 3).val • G = (0 : ZMod 3).val • G at hab; simpa [hv0, hv1] using hab)).elim
    · rfl
    · exact (hG2G (by change (1 : ZMod 3).val • G = (2 : ZMod 3).val • G at hab; simpa [hv1, hv2] using hab.symm)).elim
    · exact (hG20 (by change (2 : ZMod 3).val • G = (0 : ZMod 3).val • G at hab; simpa [hv0, hv2] using hab)).elim
    · exact (hG2G (by change (2 : ZMod 3).val • G = (1 : ZMod 3).val • G at hab; simpa [hv1, hv2] using hab)).elim
    · rfl
  refine ⟨⟨⟨ψ, by simp [ψ]⟩, fun P Q => ?_⟩, hspec⟩
  apply hz3_inj
  rw [hspec (P + Q), nsmul_add, ← hspec P, ← hspec Q]
  have hadd_z3 : ∀ a b : ZMod 3, (a + b).val • G = a.val • G + b.val • G := fun a b => by
    have : ∀ x y : Fin 3, ((x : ZMod 3) + (y : ZMod 3)).val • G = (x : ZMod 3).val • G + (y : ZMod 3).val • G := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      interval_cases x <;> interval_cases y
      · change (0 : ZMod 3).val • G = (0 : ZMod 3).val • G + (0 : ZMod 3).val • G; simp [hv0]
      · change (1 : ZMod 3).val • G = (0 : ZMod 3).val • G + (1 : ZMod 3).val • G; simp [hv0, hv1]
      · change (2 : ZMod 3).val • G = (0 : ZMod 3).val • G + (2 : ZMod 3).val • G; simp [hv0, hv2]
      · change (1 : ZMod 3).val • G = (1 : ZMod 3).val • G + (0 : ZMod 3).val • G; simp [hv0, hv1]
      · change (2 : ZMod 3).val • G = (1 : ZMod 3).val • G + (1 : ZMod 3).val • G; simp [hv1, hv2, two_nsmul]
      · change (0 : ZMod 3).val • G = (1 : ZMod 3).val • G + (2 : ZMod 3).val • G; rw [hv0, hv1, hv2, zero_nsmul, ← add_nsmul, show (1 : ℕ) + 2 = 3 from rfl, hG3]
      · change (2 : ZMod 3).val • G = (2 : ZMod 3).val • G + (0 : ZMod 3).val • G; simp [hv0, hv2]
      · change (0 : ZMod 3).val • G = (2 : ZMod 3).val • G + (1 : ZMod 3).val • G; rw [hv0, hv1, hv2, zero_nsmul, ← add_nsmul, show (2 : ℕ) + 1 = 3 from rfl, hG3]
      · change (1 : ZMod 3).val • G = (2 : ZMod 3).val • G + (2 : ZMod 3).val • G
        rw [hv1, hv2, ← add_nsmul, show (2 : ℕ) + 2 = 3 + 1 from rfl, add_nsmul, hG3, zero_add]
    exact this a b
  exact (hadd_z3 (ψ P) (ψ Q)).symm
def ecNegMod (p : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (x, y) => some (x % p, (p - y % p) % p)
def ecAddMod (p a : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, Q => Q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    let x1 := x1 % p; let y1 := y1 % p; let x2 := x2 % p; let y2 := y2 % p
    if x1 == x2 then
      if (y1 + y2) % p == 0 then none
      else
        let num := (3 * x1 * x1 + a) % p
        let den := (2 * y1) % p
        let lam := (num * modInv den p) % p
        let x3 := (lam * lam + 2 * p - x1 - x2) % p
        let y3 := (lam * (x1 + p - x3) + p - y1) % p
        some (x3, y3)
    else
      let num := (y1 + p - y2) % p
      let den := (x1 + p - x2) % p
      let lam := (num * modInv den p) % p
      let x3 := (lam * lam + 2 * p - x1 - x2) % p
      let y3 := (lam * (x1 + p - x3) + p - y1) % p
      some (x3, y3)
def ecSmulModAux (p a : ℕ) (P : Option (ℕ × ℕ)) (n : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | k + 1 =>
    if n == 0 then none
    else if n == 1 then P
    else
      let half := ecSmulModAux p a P (n / 2) k
      let dbl := ecAddMod p a half half
      if n % 2 == 1 then ecAddMod p a P dbl else dbl
def ecSmulMod (p a n : ℕ) (P : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  ecSmulModAux p a P n 11
def onCurveMod (p a b : ℕ) : Option (ℕ × ℕ) → Bool
  | none => true
  | some (x, y) => (y * y) % p == (x * x * x + a * x + b) % p
lemma onCurveMod_toZMod {p a b : ℕ} [Fact p.Prime] {x y : ℕ}
    (h : onCurveMod p a b (some (x, y)) = true) :
    (scMod (a : ZMod p) (b : ZMod p)).Equation (x : ZMod p) (y : ZMod p) := by
  simp only [onCurveMod, beq_iff_eq] at h
  rw [scMod_eq]
  have hm := congrArg (Nat.cast (R := ZMod p)) h
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add] at hm
  linear_combination hm
noncomputable def toPtMod {p a b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0) :
    (o : Option (ℕ × ℕ)) → onCurveMod p a b o = true → (scMod (a : ZMod p) (b : ZMod p)).Point
  | none, _ => .zero
  | some (x, y), h =>
    have : (scMod (a : ZMod p) (b : ZMod p)).IsElliptic := scMod_isEll hp2 hp3 hΔ
    .some (x : ZMod p) (y : ZMod p)
      ((scMod (a : ZMod p) (b : ZMod p)).equation_iff_nonsingular.mp (onCurveMod_toZMod h))
lemma toPtMod_congr {p a b : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hp3 : p ≠ 3}
    {hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0}
    {o1 o2 : Option (ℕ × ℕ)} (ho : o1 = o2)
    (h1 : onCurveMod p a b o1 = true) (h2 : onCurveMod p a b o2 = true) :
    toPtMod hp2 hp3 hΔ o1 h1 = toPtMod hp2 hp3 hΔ o2 h2 := by
  subst ho; rfl
lemma ecAddMod_sound {p a b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp_lt : p < 2048)
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0)
    (P Q : Option (ℕ × ℕ)) (hP : onCurveMod p a b P = true) (hQ : onCurveMod p a b Q = true) :
    ∃ hR : onCurveMod p a b (ecAddMod p a P Q) = true,
      toPtMod hp2 hp3 hΔ (ecAddMod p a P Q) hR = toPtMod hp2 hp3 hΔ P hP + toPtMod hp2 hp3 hΔ Q hQ := by
  have : (scMod (a : ZMod p) (b : ZMod p)).IsElliptic := scMod_isEll hp2 hp3 hΔ
  have : Finite (scMod (a : ZMod p) (b : ZMod p)).Point := finite_scMod _ _
  have : Fintype (scMod (a : ZMod p) (b : ZMod p)).Point := Fintype.ofFinite _
  cases P with
  | none =>
    refine ⟨hQ, ?_⟩; simp [ecAddMod, toPtMod]; exact (zero_add _).symm
  | some p1 =>
    rcases p1 with ⟨x1, y1⟩
    cases Q with
    | none =>
      refine ⟨hP, ?_⟩; simp [ecAddMod, toPtMod]; exact (add_zero _).symm
    | some p2 =>
      rcases p2 with ⟨x2, y2⟩
      have h1ns := (scMod (a : ZMod p) (b : ZMod p)).equation_iff_nonsingular.mp (onCurveMod_toZMod hP)
      have h2ns := (scMod (a : ZMod p) (b : ZMod p)).equation_iff_nonsingular.mp (onCurveMod_toZMod hQ)
      set x1m := x1 % p; set y1m := y1 % p; set x2m := x2 % p; set y2m := y2 % p
      have hx1c : (x1m : ZMod p) = (x1 : ZMod p) := by simp [x1m]
      have hy1c : (y1m : ZMod p) = (y1 : ZMod p) := by simp [y1m]
      have hx2c : (x2m : ZMod p) = (x2 : ZMod p) := by simp [x2m]
      have hy2c : (y2m : ZMod p) = (y2 : ZMod p) := by simp [y2m]
      have hx1lt : x1m < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
      have hy1lt : y1m < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
      have hx2lt : x2m < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
      have hy2lt : y2m < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
      have hmk_pt : ∀ (x3 y3 : ℕ) (hlam : ZMod p)
          (hx3c : (x3 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).addX (x1 : ZMod p) (x2 : ZMod p) hlam)
          (hy3c : (y3 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).addY (x1 : ZMod p) (x2 : ZMod p) (y1 : ZMod p) hlam)
          (hlam_eq : hlam = (scMod (a : ZMod p) (b : ZMod p)).slope (x1 : ZMod p) (x2 : ZMod p) (y1 : ZMod p) (y2 : ZMod p))
          (hxy : ¬((x1 : ZMod p) = (x2 : ZMod p) ∧ (y1 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).negY (x2 : ZMod p) (y2 : ZMod p))),
          ∃ hR : onCurveMod p a b (some (x3, y3)) = true,
            toPtMod hp2 hp3 hΔ (some (x3, y3)) hR =
              toPtMod hp2 hp3 hΔ (some (x1, y1)) hP + toPtMod hp2 hp3 hΔ (some (x2, y2)) hQ := by
        intro x3 y3 hlam hx3c hy3c hlam_eq hxy
        have hns3 := WeierstrassCurve.Affine.nonsingular_add h1ns h2ns hxy
        rw [← hlam_eq] at hns3
        have heq3 : (y3 : ZMod p) ^ 2 = (x3 : ZMod p) ^ 3 + (a : ZMod p) * (x3 : ZMod p) + (b : ZMod p) := by
          rw [hx3c, hy3c]; exact scMod_eq.mp hns3.left
        have hR : onCurveMod p a b (some (x3, y3)) = true := by
          simp only [onCurveMod, beq_iff_eq]
          have hzn : (((y3 * y3) % p : ℕ) : ZMod p) = (((x3 * x3 * x3 + a * x3 + b) % p : ℕ) : ZMod p) := by
            simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]; linear_combination heq3
          have := congrArg ZMod.val hzn
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Fact.out : p.Prime).pos),
            ZMod.val_natCast_of_lt (Nat.mod_lt _ (Fact.out : p.Prime).pos)] at this
        refine ⟨hR, ?_⟩
        simp only [toPtMod, WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.some.injEq]
        rw [← hlam_eq]; exact ⟨hx3c, hy3c⟩
      dsimp only [ecAddMod]
      by_cases hxeq : x1m = x2m
      · have hxZ : (x1 : ZMod p) = (x2 : ZMod p) := by rw [← hx1c, ← hx2c, hxeq]
        by_cases hyeq : (y1m + y2m) % p = 0
        · have hyZ : (y1 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).negY (x2 : ZMod p) (y2 : ZMod p) := by
            rw [scMod_negY, ← hy1c, ← hy2c]
            have : ((y1m + y2m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hyeq)
            push_cast at this; linear_combination this
          rw [if_pos (beq_iff_eq.mpr hxeq), if_pos (beq_iff_eq.mpr hyeq)]
          refine ⟨rfl, ?_⟩
          simp only [toPtMod]
          exact (WeierstrassCurve.Affine.Point.add_of_Y_eq hxZ hyZ).symm
        · rw [if_pos (beq_iff_eq.mpr hxeq), if_neg (by rw [beq_iff_eq]; exact hyeq)]
          have hy12 : (y1 : ZMod p) = (y2 : ZMod p) := by
            have e1 := scMod_eq.mp h1ns.left; have e2 := scMod_eq.mp h2ns.left
            rw [hxZ] at e1
            have : ((y1 : ZMod p) - y2) * (y1 + y2) = 0 := by linear_combination e1 - e2
            have hsum_ne : (y1 : ZMod p) + y2 ≠ 0 := by
              rw [← hy1c, ← hy2c]; intro h
              exact hyeq (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact h)))
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsum_ne)
          have hden_ne : (((2 * y1m) % p : ℕ) : ZMod p) ≠ 0 := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hy1c]
            intro h
            have h2y : (y1 : ZMod p) + y2 = 0 := by rw [← hy12]; linear_combination h
            exact hyeq (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; rw [hy1c, hy2c]; exact h2y)))
          have hxy : ¬((x1 : ZMod p) = (x2 : ZMod p) ∧ (y1 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).negY (x2 : ZMod p) (y2 : ZMod p)) := by
            rintro ⟨_, h⟩; rw [scMod_negY, ← hy12] at h
            exact hden_ne (by rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hy1c]; linear_combination h)
          set lam := ((3 * x1m * x1m + a) % p * modInv ((2 * y1m) % p) p) % p
          have hlam_c : (lam : ZMod p) = (3 * (x1 : ZMod p) ^ 2 + (a : ZMod p)) / (2 * (y1 : ZMod p)) := by
            dsimp only [lam]; rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
              modInv_cast hp_lt hden_ne, ZMod.natCast_mod]
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hx1c, hy1c]; ring
          have hlam_eq : (lam : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).slope (x1 : ZMod p) (x2 : ZMod p) (y1 : ZMod p) (y2 : ZMod p) := by
            rw [hlam_c, WeierstrassCurve.Affine.slope_of_Y_ne hxZ (fun h => hxy ⟨hxZ, h⟩), scMod_negY]
            have h0 : (scMod (a : ZMod p) (b : ZMod p)).a₁ = 0 := rfl
            have h1 : (scMod (a : ZMod p) (b : ZMod p)).a₂ = 0 := rfl
            have h2 : (scMod (a : ZMod p) (b : ZMod p)).a₄ = (a : ZMod p) := rfl
            rw [h0, h1, h2]; ring
          set x3 := (lam * lam + 2 * p - x1m - x2m) % p
          set y3 := (lam * (x1m + p - x3) + p - y1m) % p
          have hx3c : (x3 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).addX (x1 : ZMod p) (x2 : ZMod p) (lam : ZMod p) := by
            have hle1 : x1m ≤ lam * lam + 2 * p := by omega
            have hle2 : x2m ≤ lam * lam + 2 * p - x1m := by omega
            dsimp only [x3]; rw [ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_sub hle1, scMod_addX]
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, hx1c, hx2c]; ring
          have hy3c : (y3 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).addY (x1 : ZMod p) (x2 : ZMod p) (y1 : ZMod p) (lam : ZMod p) := by
            have hx3lt : x3 < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
            have hle1 : x3 ≤ x1m + p := by omega
            have hle2 : y1m ≤ lam * (x1m + p - x3) + p := by omega
            dsimp only [y3]; rw [ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_mul,
              Nat.cast_sub hle1, scMod_addY, ← scMod_addX, ← hx3c]
            simp only [Nat.cast_add, ZMod.natCast_self, hx1c, hy1c]; ring
          exact hmk_pt x3 y3 (lam : ZMod p) hx3c hy3c hlam_eq hxy
      · have hxZ : (x1 : ZMod p) ≠ (x2 : ZMod p) := by
          rw [← hx1c, ← hx2c]; intro h; apply hxeq
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hx1lt, ZMod.val_natCast_of_lt hx2lt] at this
        rw [if_neg (by rw [beq_iff_eq]; exact hxeq)]
        have hden_ne : (((x1m + p - x2m) % p : ℕ) : ZMod p) ≠ 0 := by
          have hle : x2m ≤ x1m + p := by omega
          rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, hx1c, hx2c]
          exact sub_ne_zero.mpr hxZ
        have hxy : ¬((x1 : ZMod p) = (x2 : ZMod p) ∧ (y1 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).negY (x2 : ZMod p) (y2 : ZMod p)) :=
          fun ⟨h, _⟩ => hxZ h
        set lam := ((y1m + p - y2m) % p * modInv ((x1m + p - x2m) % p) p) % p
        have hlam_c : (lam : ZMod p) = ((y1 : ZMod p) - y2) / ((x1 : ZMod p) - x2) := by
          have hleN : y2m ≤ y1m + p := by omega
          have hleD : x2m ≤ x1m + p := by omega
          dsimp only [lam]; rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
            modInv_cast hp_lt hden_ne, ZMod.natCast_mod, Nat.cast_sub hleN, Nat.cast_sub hleD]
          simp only [Nat.cast_add, ZMod.natCast_self, add_zero, hx1c, hx2c, hy1c, hy2c]; ring
        have hlam_eq : (lam : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).slope (x1 : ZMod p) (x2 : ZMod p) (y1 : ZMod p) (y2 : ZMod p) := by
          rw [hlam_c, WeierstrassCurve.Affine.slope_of_X_ne hxZ]
        set x3 := (lam * lam + 2 * p - x1m - x2m) % p
        set y3 := (lam * (x1m + p - x3) + p - y1m) % p
        have hx3c : (x3 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).addX (x1 : ZMod p) (x2 : ZMod p) (lam : ZMod p) := by
          have hle1 : x1m ≤ lam * lam + 2 * p := by omega
          have hle2 : x2m ≤ lam * lam + 2 * p - x1m := by omega
          dsimp only [x3]; rw [ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_sub hle1, scMod_addX]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, hx1c, hx2c]; ring
        have hy3c : (y3 : ZMod p) = (scMod (a : ZMod p) (b : ZMod p)).addY (x1 : ZMod p) (x2 : ZMod p) (y1 : ZMod p) (lam : ZMod p) := by
          have hx3lt : x3 < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
          have hle1 : x3 ≤ x1m + p := by omega
          have hle2 : y1m ≤ lam * (x1m + p - x3) + p := by omega
          dsimp only [y3]; rw [ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_mul,
            Nat.cast_sub hle1, scMod_addY, ← scMod_addX, ← hx3c]
          simp only [Nat.cast_add, ZMod.natCast_self, hx1c, hy1c]; ring
        exact hmk_pt x3 y3 (lam : ZMod p) hx3c hy3c hlam_eq hxy
lemma ecSmulModAux_sound {p a b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp_lt : p < 2048)
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0)
    (P : Option (ℕ × ℕ)) (hP : onCurveMod p a b P = true) (k n : ℕ) (hn : n < 2 ^ k) :
    ∃ hR : onCurveMod p a b (ecSmulModAux p a P n k) = true,
      toPtMod hp2 hp3 hΔ (ecSmulModAux p a P n k) hR = n • toPtMod hp2 hp3 hΔ P hP := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨rfl, ?_⟩
    simp only [ecSmulModAux, toPtMod]; rfl
  | succ k ih =>
    by_cases h0 : n = 0
    · subst h0
      refine ⟨by simp [ecSmulModAux]; rfl, ?_⟩
      simp only [ecSmulModAux, toPtMod]; rfl
    · by_cases h1 : n = 1
      · subst h1
        have heq : ecSmulModAux p a P 1 (k + 1) = P := by dsimp only [ecSmulModAux]; rfl
        refine ⟨by rw [heq]; exact hP, ?_⟩
        rw [toPtMod_congr heq _ hP, one_smul]
      · have h2 : n / 2 < 2 ^ k := by omega
        obtain ⟨hh, hheq⟩ := ih (n / 2) h2
        obtain ⟨hd, hdeq⟩ := ecAddMod_sound hp2 hp3 hp_lt hΔ _ _ hh hh
        have hd_eq : toPtMod hp2 hp3 hΔ _ hd = (2 * (n / 2)) • toPtMod hp2 hp3 hΔ P hP := by
          rw [hdeq, hheq, two_mul, add_nsmul]
        by_cases hodd : n % 2 = 1
        · have heq : ecSmulModAux p a P n (k + 1) =
              ecAddMod p a P (ecAddMod p a (ecSmulModAux p a P (n / 2) k) (ecSmulModAux p a P (n / 2) k)) := by
            dsimp only [ecSmulModAux]; rw [if_neg (by rw [beq_iff_eq]; exact h0), if_neg (by rw [beq_iff_eq]; exact h1), if_pos (beq_iff_eq.mpr hodd)]
          obtain ⟨hr, hreq⟩ := ecAddMod_sound hp2 hp3 hp_lt hΔ P _ hP hd
          refine ⟨by rw [heq]; exact hr, ?_⟩
          rw [toPtMod_congr heq _ hr, hreq, hd_eq]
          conv_rhs => rw [show n = 1 + 2 * (n / 2) by omega, add_nsmul, one_nsmul]
        · have heq : ecSmulModAux p a P n (k + 1) =
              ecAddMod p a (ecSmulModAux p a P (n / 2) k) (ecSmulModAux p a P (n / 2) k) := by
            dsimp only [ecSmulModAux]; rw [if_neg (by rw [beq_iff_eq]; exact h0), if_neg (by rw [beq_iff_eq]; exact h1), if_neg (by rw [beq_iff_eq]; exact hodd)]
          refine ⟨by rw [heq]; exact hd, ?_⟩
          rw [toPtMod_congr heq _ hd, hd_eq]
          conv_rhs => rw [show n = 2 * (n / 2) by omega]
lemma ecSmulMod_sound {p a b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp_lt : p < 2048)
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0)
    (n : ℕ) (hn : n < 2048) (P : Option (ℕ × ℕ)) (hP : onCurveMod p a b P = true) :
    ∃ hR : onCurveMod p a b (ecSmulMod p a n P) = true,
      toPtMod hp2 hp3 hΔ (ecSmulMod p a n P) hR = n • toPtMod hp2 hp3 hΔ P hP :=
  ecSmulModAux_sound hp2 hp3 hp_lt hΔ P hP 11 n (by omega)
lemma linearIndependent_of_zmod3_inv {G : Type*} [AddCommGroup G]
    (h3 : ∀ P : G, (3 : ℤ) • P = 0 → P = 0)
    {k : ℕ} (P : Fin k → G) (χ : Fin k → (G →+ ZMod 3))
    (B : Fin k → Fin k → ZMod 3)
    (hinv : ∀ i j : Fin k, ∑ t : Fin k, χ t (P i) * B t j = if i = j then 1 else 0) :
    LinearIndependent ℤ P := by
  rw [Fintype.linearIndependent_iff]
  suffices ∀ n : ℕ, ∀ c : Fin k → ℤ, (∑ i, (c i).natAbs) = n → (∑ i, c i • P i) = 0 → ∀ i, c i = 0 from
    fun c hc => this _ c rfl hc
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hn hsum
    by_cases h0 : ∀ i, c i = 0
    · exact h0
    · have hmod3 : ∀ i, (c i : ZMod 3) = 0 := fun i => by
        have hcol : ∀ t : Fin k, ∑ a : Fin k, (c a : ZMod 3) * χ t (P a) = 0 := fun t => by
          have h := congrArg (χ t) hsum
          rw [map_sum, map_zero] at h
          simpa [map_zsmul, zsmul_eq_mul] using h
        have h1 : ∑ t : Fin k, (∑ a : Fin k, (c a : ZMod 3) * χ t (P a)) * B t i = 0 := by simp [hcol]
        have h2' : ∑ t : Fin k, (∑ a : Fin k, (c a : ZMod 3) * χ t (P a)) * B t i = (c i : ZMod 3) := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp [← Finset.mul_sum, hinv]
        exact h2'.symm.trans h1
      have hdvd : ∀ i, (3 : ℤ) ∣ c i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 3).mp (hmod3 i)
      let d : Fin k → ℤ := fun i => c i / 3
      have hcd : ∀ i, c i = 3 * d i := fun i => (Int.mul_ediv_cancel' (hdvd i)).symm
      have hdsum : ∑ i, d i • P i = 0 := h3 _ (by
        rw [Finset.smul_sum]; convert hsum using 2 with i; rw [hcd i, mul_smul])
      have hnpos : 0 < n := by
        push Not at h0; obtain ⟨i, hi⟩ := h0
        rw [← hn]; exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt' (Int.natAbs_pos.mpr hi)
      have hdn : ∑ i, (d i).natAbs < n := by
        have h3d : 3 * ∑ i, (d i).natAbs = n := by
          rw [← hn, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcd i, Int.natAbs_mul]; rfl
        omega
      have hd0 := ih _ hdn d rfl hdsum
      exact fun i => by rw [hcd i, hd0 i, mul_zero]
structure Ell3Prime where
  p : ℕ
  a : ℕ
  b : ℕ
  N : ℕ
  gx : ℕ
  gy : ℕ
  g : ℕ
  wits : List (List ℕ)
deriving DecidableEq
def checkEll3Prime (k : ℕ) (e : Ell3Prime) (xs ys cs : List ℕ) : Bool :=
  let p := e.p
  decide (4 ≤ p) && noDivAux p 46 && p < 2048 && e.N / 3 < 2048 &&
  e.a < p && e.b < p && e.gx < p && e.gy < p && e.g < p &&
  ((4 * e.a * e.a * e.a + 27 * e.b * e.b) % p != 0) &&
  (modPow e.g ((p - 1) / 2) p 11 == p - 1) &&
  checkCardWit p e.a e.b e.g e.N e.wits &&
  (e.N % 3 == 0) && (e.N % 9 != 0) &&
  onCurveMod p e.a e.b (some (e.gx, e.gy)) &&
  (ecSmulMod p e.a 3 (some (e.gx, e.gy)) == none) &&
  (xs.length == k) && (ys.length == k) && (cs.length == k) &&
  (List.finRange k).all fun i =>
    let x := xs.getD i.val 0
    let y := ys.getD i.val 0
    let c := cs.getD i.val 0
    x < p && y < p && c < 3 &&
    onCurveMod p e.a e.b (some (x, y)) &&
    (ecSmulMod p e.a (e.N / 3) (some (x, y)) == ecSmulMod p e.a c (some (e.gx, e.gy)))
def checkEll3Primes (prms : List Ell3Prime) (xP yP mat : List (List ℕ)) : Bool :=
  (List.finRange prms.length).all fun j =>
    checkEll3Prime xP.length prms[j]
      (xP.map fun r => r.getD j.val 0)
      (yP.map fun r => r.getD j.val 0)
      (mat.getD j.val [])
def checkInv3 (k : ℕ) (mat inv : List (List ℕ)) : Bool :=
  (List.finRange k).all fun i =>
    (List.finRange k).all fun j =>
      ((List.finRange k).foldl (fun acc t =>
        acc + (mat.getD t.val []).getD i.val 0 * (inv.getD t.val []).getD j.val 0) 0) % 3 ==
        if i == j then 1 else 0
lemma exists_ratEllipticCurve_rank_eq_scaled {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ (E : EllipticCurveRank.RatEllipticCurve) (u : ℕ),
      0 < u ∧ E.A * (u : ℤ) ^ 4 = A ∧ E.B * (u : ℤ) ^ 6 = B ∧
      E.rank = Module.finrank ℤ (OMA_MWRat.Pt A B ℚ) := by
  suffices ∀ n : ℕ, ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      (4 * A ^ 3 + 27 * B ^ 2).natAbs = n →
      ∃ (E : EllipticCurveRank.RatEllipticCurve) (u : ℕ),
        0 < u ∧ E.A * (u : ℤ) ^ 4 = A ∧ E.B * (u : ℤ) ^ 6 = B ∧
        Nonempty (E.toWeierstrass.Point ≃+ Pt A B ℚ) by
    obtain ⟨E, u, hu, hA, hB, ⟨e⟩⟩ := this _ A B hΔ rfl
    exact ⟨E, u, hu, hA, hB, LinearEquiv.finrank_eq e.toIntLinearEquiv⟩
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A B hΔ hn
    by_cases hred : ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
    · have heq : (EllipticCurveRank.RatEllipticCurve.mk A B hred hΔ).toWeierstrass = OMA_MWRat.sc A B ℚ := by
        ext <;> simp [EllipticCurveRank.RatEllipticCurve.toWeierstrass, OMA_MWRat.sc, WeierstrassCurve.baseChange]
      exact ⟨⟨A, B, hred, hΔ⟩, 1, zero_lt_one, by simp, by simp, ⟨by rw [heq]⟩⟩
    · push Not at hred
      obtain ⟨p, hp, ⟨A', hA'⟩, ⟨B', hB'⟩⟩ := hred
      have hΔeq : 4 * A ^ 3 + 27 * B ^ 2 = (p : ℤ) ^ 12 * (4 * A' ^ 3 + 27 * B' ^ 2) := by
        rw [hA', hB']; ring
      have hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 := fun h0 => hΔ (by rw [hΔeq, h0, mul_zero])
      have hlt : (4 * A' ^ 3 + 27 * B' ^ 2).natAbs < n := by
        rw [← hn, hΔeq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hp1 : 1 < p ^ 12 := one_lt_pow₀ hp.one_lt (by decide)
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hΔ') hp1
      obtain ⟨E, u', hu', hEA', hEB', ⟨e⟩⟩ := ih _ hlt A' B' hΔ' rfl
      have : (OMA_MWRat.sc A B ℚ).IsElliptic := OMA_MWRat.sc_isEll hΔ
      let C : WeierstrassCurve.VariableChange ℚ :=
        ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero), 0, 0, 0⟩
      have hCE : (C • OMA_MWRat.sc A B ℚ).toAffine = OMA_MWRat.sc A' B' ℚ := by
        have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        ext <;> simp only [C, OMA_MWRat.sc, WeierstrassCurve.baseChange,
          WeierstrassCurve.map, WeierstrassCurve.variableChange_def,
          Units.val_mk0, Units.val_inv_eq_inv_val, eq_intCast]
        · ring
        · ring
        · ring
        · rw [hA']; push_cast; field_simp [hpQ]; ring
        · rw [hB']; push_cast; field_simp [hpQ]; ring
      have e1 : OMA_MWRat.Pt A' B' ℚ ≃+ OMA_MWRat.Pt A B ℚ := by
        have e0 := OMA_MWRat.vcAddEquiv C (OMA_MWRat.sc A B ℚ); rwa [hCE] at e0
      refine ⟨E, p * u', Nat.mul_pos hp.pos hu', ?_, ?_, ⟨e.trans e1⟩⟩
      · push_cast; rw [hA', ← hEA']; ring
      · push_cast; rw [hB', ← hEB']; ring
lemma vc_iso_symm_eq {F : Type*} [Field F] [DecidableEq F] (C : VariableChange F)
    (W1 W2 : WeierstrassCurve.Affine F) [W1.IsElliptic] [W2.IsElliptic]
    (hC : (C • W1).toAffine = W2) (hr : C.r = 0) (hs : C.s = 0) (ht : C.t = 0)
    (x1 y1 x2 y2 : F) (h1 : W1.Nonsingular x1 y1) (h2 : W2.Nonsingular x2 y2)
    (hx : x1 = x2 * (C.u : F) ^ 2) (hy : y1 = y2 * (C.u : F) ^ 3) :
    (by have e0 := (vcAddEquiv C W1).symm; rwa [hC] at e0 : W1.Point ≃+ W2.Point)
      (.some x1 y1 h1) = .some x2 y2 h2 := by
  subst hC
  exact (vcAddEquiv C W1).symm_apply_eq.mpr <| by
    change Point.some x1 y1 h1 = Point.some (x2 * (C.u : F) ^ 2 + C.r) (y2 * (C.u : F) ^ 3 + x2 * C.s * (C.u : F) ^ 2 + C.t) _
    rw [WeierstrassCurve.Affine.Point.some.injEq, hr, hs, ht]; exact ⟨by rw [hx]; ring, by rw [hy]; ring⟩
lemma exists_reduced_rank_ge_of_ell3_cert {A_q B_q : ℚ} {k q : ℕ}
    (pts : Fin k → ℚ × ℚ)
    (hpts_eq : ∀ i : Fin k, (pts i).2 ^ 2 = (pts i).1 ^ 3 + A_q * (pts i).1 + B_q)
    (hqP : Nat.Prime q) (hq3 : q ≠ 3)
    (hqA : pInt q A_q) (hqB : pInt q B_q)
    (aQ bQ : ℕ) (haQ : redMod q A_q = (aQ : ZMod q)) (hbQ : redMod q B_q = (bQ : ZMod q))
    (hqΔ : (4 * aQ ^ 3 + 27 * bQ ^ 2) % q ≠ 0)
    (hqR : (List.range q).all (fun r => ((3 * r ^ 4 + 6 * aQ * r ^ 2 + 12 * bQ * r + q * aQ ^ 2 - aQ ^ 2) % q) != 0) = true)
    (prms : List Ell3Prime) (xP yP mat inv : List (List ℕ))
    (hlP : prms.length = k)
    (hPrms : ∀ j : Fin k,
      checkEll3Prime k (prms[j.cast hlP.symm])
        (xP.map fun r => r.getD j.val 0)
        (yP.map fun r => r.getD j.val 0)
        (mat.getD j.val []) = true)
    (hInv : checkInv3 k mat inv = true)
    (hMatch : ∀ j : Fin k,
      let e := prms[j.cast hlP.symm]
      pInt e.p A_q ∧ pInt e.p B_q ∧
      redMod e.p A_q = (e.a : ZMod e.p) ∧
      redMod e.p B_q = (e.b : ZMod e.p) ∧
      ∀ i : Fin k, pInt e.p (pts i).1 ∧
        redMod e.p (pts i).1 = ((xP.getD i.val []).getD j.val 0 : ZMod e.p) ∧
        redMod e.p (pts i).2 = ((yP.getD i.val []).getD j.val 0 : ZMod e.p)) :
    let d : ℕ := A_q.den * B_q.den
    ∃ (E : EllipticCurveRank.RatEllipticCurve) (u : ℕ), 0 < u ∧
      (E.A : ℚ) * (u : ℚ) ^ 4 = (d : ℚ) ^ 4 * A_q ∧
      (E.B : ℚ) * (u : ℚ) ^ 6 = (d : ℚ) ^ 6 * B_q ∧
      k ≤ E.rank ∧
      E.naiveHeight ≤ 27 * (ratH A_q) ^ 12 * (ratH B_q) ^ 12 := by
  intro d
  let AZ : ℤ := A_q.num * (A_q.den : ℤ) ^ 3 * (B_q.den : ℤ) ^ 4
  let BZ : ℤ := B_q.num * (A_q.den : ℤ) ^ 6 * (B_q.den : ℤ) ^ 5
  have hAZq : (AZ : ℚ) = (d : ℚ) ^ 4 * A_q := by
    have ha0 : (A_q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A_q.den_nz
    conv_rhs => rw [← Rat.num_div_den A_q]
    dsimp only [AZ, d]; push_cast; field_simp [ha0]
  have hBZq : (BZ : ℚ) = (d : ℚ) ^ 6 * B_q := by
    have hb0 : (B_q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B_q.den_nz
    conv_rhs => rw [← Rat.num_div_den B_q]
    dsimp only [BZ, d]; push_cast; field_simp [hb0]
  have hΔ : 4 * AZ ^ 3 + 27 * BZ ^ 2 ≠ 0 := by
    have : Fact q.Prime := ⟨hqP⟩
    have hdq : (d : ZMod q) ≠ 0 := by dsimp only [d]; push_cast; exact mul_ne_zero hqA hqB
    intro h0
    have hmod : (4 * (AZ : ZMod q) ^ 3 + 27 * (BZ : ZMod q) ^ 2) = 0 := by
      have := congrArg (Int.cast (R := ZMod q)) h0; simpa using this
    have hAZm : (AZ : ZMod q) = (d : ZMod q) ^ 4 * (aQ : ZMod q) := by
      rw [← haQ, ← redMod_int, hAZq]
      obtain ⟨hdp, hdr⟩ := pInt_pow (pInt_nat (p := q) d) 4
      rw [(pInt_mul hdp hqA).2, hdr, redMod_nat]
    have hBZm : (BZ : ZMod q) = (d : ZMod q) ^ 6 * (bQ : ZMod q) := by
      rw [← hbQ, ← redMod_int, hBZq]
      obtain ⟨hdp, hdr⟩ := pInt_pow (pInt_nat (p := q) d) 6
      rw [(pInt_mul hdp hqB).2, hdr, redMod_nat]
    rw [hAZm, hBZm] at hmod
    have hfac : (d : ZMod q) ^ 12 * (4 * (aQ : ZMod q) ^ 3 + 27 * (bQ : ZMod q) ^ 2) = 0 := by
      linear_combination hmod
    have hzero := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 12 hdq)
    exact hqΔ (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; exact hzero)))
  have hno3 : ∀ P : Pt AZ BZ ℚ, (3 : ℤ) • P = 0 → P = 0 := by
    have : Fact q.Prime := ⟨hqP⟩
    have hdq : (d : ZMod q) ≠ 0 := by dsimp only [d]; push_cast; exact mul_ne_zero hqA hqB
    have hAZm : (AZ : ZMod q) = (d : ZMod q) ^ 4 * (aQ : ZMod q) := by
      rw [← haQ, ← redMod_int, hAZq]
      obtain ⟨hdp, hdr⟩ := pInt_pow (pInt_nat (p := q) d) 4
      rw [(pInt_mul hdp hqA).2, hdr, redMod_nat]
    have hBZm : (BZ : ZMod q) = (d : ZMod q) ^ 6 * (bQ : ZMod q) := by
      rw [← hbQ, ← redMod_int, hBZq]
      obtain ⟨hdp, hdr⟩ := pInt_pow (pInt_nat (p := q) d) 6
      rw [(pInt_mul hdp hqB).2, hdr, redMod_nat]
    exact no_three_tors q hq3 hΔ fun r hr => by
      let r' : ZMod q := r * ((d : ZMod q)⁻¹) ^ 2
      have hr' : 3 * r' ^ 4 + 6 * (aQ : ZMod q) * r' ^ 2 + 12 * (bQ : ZMod q) * r' - (aQ : ZMod q) ^ 2 = 0 := by
        rw [hAZm, hBZm] at hr
        dsimp only [r']; field_simp [hdq]; linear_combination hr
      have hall := List.all_eq_true.mp hqR r'.val (List.mem_range.mpr (ZMod.val_lt r'))
      simp only [bne_iff_ne, ne_eq] at hall
      apply hall
      have hle : aQ ^ 2 ≤ q * aQ ^ 2 := Nat.le_mul_of_pos_left _ hqP.pos
      have hzm : (((3 * r'.val ^ 4 + 6 * aQ * r'.val ^ 2 + 12 * bQ * r'.val + q * aQ ^ 2 - aQ ^ 2 : ℕ) : ZMod q)) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; simp; linear_combination hr'
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ q).mp hzm)
  have : (sc AZ BZ ℚ).IsElliptic := sc_isEll hΔ
  have hpt_ns : ∀ i : Fin k, (sc AZ BZ ℚ).Nonsingular ((d : ℚ) ^ 2 * (pts i).1) ((d : ℚ) ^ 3 * (pts i).2) := fun i => by
    refine (sc AZ BZ ℚ).equation_iff_nonsingular.mp (sc_eq.mpr ?_)
    rw [hAZq, hBZq]; linear_combination (d : ℚ) ^ 6 * (hpts_eq i)
  let P : Fin k → Pt AZ BZ ℚ := fun i => .some ((d : ℚ) ^ 2 * (pts i).1) ((d : ℚ) ^ 3 * (pts i).2) (hpt_ns i)
  have hchi_ex : ∀ j : Fin k, ∃ χ : Pt AZ BZ ℚ →+ ZMod 3,
      ∀ i : Fin k, χ (P i) = ((mat.getD j.val []).getD i.val 0 : ZMod 3) := fun j => by
    have hj := hPrms j
    dsimp only [checkEll3Prime] at hj
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hj
    rcases hj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp4, hpnd⟩, hp2048⟩, hN3lt⟩, ha_lt⟩, hb_lt⟩, hgx_lt⟩, hgy_lt⟩, hg_lt⟩, hΔj⟩, hgnr_b⟩, hwit⟩, hN3⟩, hN9⟩, hGoc⟩, hG3b⟩, hxs_l⟩, hys_l⟩, hcs_l⟩, hpts_ok⟩
    set e := prms[j.cast hlP.symm]
    have hpP : Nat.Prime e.p := prime_of_noDiv (by omega) (by omega) hpnd
    have : Fact e.p.Prime := ⟨hpP⟩
    have hp2 : e.p ≠ 2 := by omega
    have hp3 : e.p ≠ 3 := by omega
    have hΔe : 4 * (e.a : ZMod e.p) ^ 3 + 27 * (e.b : ZMod e.p) ^ 2 ≠ 0 := by
      intro h0
      exact hΔj (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ e.p).mp (by push_cast; linear_combination h0)))
    obtain ⟨hpAq, hpBq, hrAq, hrBq, hpts_m⟩ := hMatch j
    have hdp : (d : ZMod e.p) ≠ 0 := by dsimp only [d]; push_cast; exact mul_ne_zero hpAq hpBq
    have hAZm : (AZ : ZMod e.p) = (d : ZMod e.p) ^ 4 * (e.a : ZMod e.p) := by
      rw [← hrAq, ← redMod_int, hAZq]
      obtain ⟨hpow, hrpow⟩ := pInt_pow (pInt_nat (p := e.p) d) 4
      rw [(pInt_mul hpow hpAq).2, hrpow, redMod_nat]
    have hBZm : (BZ : ZMod e.p) = (d : ZMod e.p) ^ 6 * (e.b : ZMod e.p) := by
      rw [← hrBq, ← redMod_int, hBZq]
      obtain ⟨hpow, hrpow⟩ := pInt_pow (pInt_nat (p := e.p) d) 6
      rw [(pInt_mul hpow hpBq).2, hrpow, redMod_nat]
    have hΔAZ : 4 * (AZ : ZMod e.p) ^ 3 + 27 * (BZ : ZMod e.p) ^ 2 ≠ 0 := by
      rw [hAZm, hBZm]
      have : 4 * ((d : ZMod e.p) ^ 4 * e.a) ^ 3 + 27 * ((d : ZMod e.p) ^ 6 * e.b) ^ 2 =
          (d : ZMod e.p) ^ 12 * (4 * (e.a : ZMod e.p) ^ 3 + 27 * (e.b : ZMod e.p) ^ 2) := by ring
      rw [this]; exact mul_ne_zero (pow_ne_zero 12 hdp) hΔe
    have : (scMod (AZ : ZMod e.p) (BZ : ZMod e.p)).IsElliptic := scMod_isEll hp2 hp3 hΔAZ
    have : (scMod (e.a : ZMod e.p) (e.b : ZMod e.p)).IsElliptic := scMod_isEll hp2 hp3 hΔe
    let C : WeierstrassCurve.VariableChange (ZMod e.p) := ⟨Units.mk0 (d : ZMod e.p) hdp, 0, 0, 0⟩
    have hCeq : (C • scMod (AZ : ZMod e.p) (BZ : ZMod e.p)).toAffine = scMod (e.a : ZMod e.p) (e.b : ZMod e.p) := by
      ext <;> simp only [C, scMod, WeierstrassCurve.variableChange_def,
        Units.val_mk0, Units.val_inv_eq_inv_val]
      · ring
      · ring
      · ring
      · rw [hAZm]; field_simp [hdp]; ring
      · rw [hBZm]; field_simp [hdp]; ring
    let iso : (scMod (AZ : ZMod e.p) (BZ : ZMod e.p)).Point ≃+ (scMod (e.a : ZMod e.p) (e.b : ZMod e.p)).Point := by
      have e0 := (vcAddEquiv C (scMod (AZ : ZMod e.p) (BZ : ZMod e.p))).symm; rwa [hCeq] at e0
    let G := toPtMod hp2 hp3 hΔe (some (e.gx, e.gy)) hGoc
    have hG0 : G ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
    have hG3 : (3 : ℕ) • G = 0 := by
      obtain ⟨h3r, h3eq⟩ := ecSmulMod_sound hp2 hp3 hp2048 hΔe 3 (by decide) (some (e.gx, e.gy)) hGoc
      rw [← h3eq, toPtMod_congr hG3b h3r rfl]; rfl
    have hcard_eq : Nat.card (scMod (e.a : ZMod e.p) (e.b : ZMod e.p)).Point = e.N := by
      exact card_scMod_eq_of_wit hp2 hp3 hp2048 e.a e.b e.g e.N e.wits hΔe hgnr_b hwit
    have h3dvd : 3 ∣ Nat.card (scMod (e.a : ZMod e.p) (e.b : ZMod e.p)).Point := by
      rw [hcard_eq]; exact Nat.dvd_of_mod_eq_zero hN3
    have h9ndvd : ¬ 9 ∣ Nat.card (scMod (e.a : ZMod e.p) (e.b : ZMod e.p)).Point := by
      rw [hcard_eq]; intro hd; exact hN9 (Nat.mod_eq_zero_of_dvd hd)
    have : Finite (scMod (e.a : ZMod e.p) (e.b : ZMod e.p)).Point := finite_scMod _ _
    obtain ⟨φ, hφ⟩ := exists_zmod3_proj h3dvd h9ndvd G hG0 hG3
    let χ : Pt AZ BZ ℚ →+ ZMod 3 :=
      φ.comp (iso.toAddMonoidHom.comp (redPt hp2 hp3 hΔ hΔAZ))
    refine ⟨χ, fun i => ?_⟩
    have hij := List.all_eq_true.mp hpts_ok i (List.mem_finRange _)
    simp only [Bool.and_eq_true, beq_iff_eq] at hij
    rcases hij with ⟨⟨⟨⟨_, _⟩, hc_lt⟩, hPoc⟩, hsmul_eq⟩
    have hmap_getD : ∀ (L : List (List ℕ)), (L.map fun r => r.getD j.val 0).getD i.val 0 = (L.getD i.val []).getD j.val 0 := fun L => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases L[i.val]? <;> simp
    rw [hmap_getD xP, hmap_getD yP] at hPoc hsmul_eq
    set xN := (xP.getD i.val []).getD j.val 0
    set yN := (yP.getD i.val []).getD j.val 0
    set cN := (mat.getD j.val []).getD i.val 0
    obtain ⟨hpxi, hrxi, hryi⟩ := hpts_m i
    have hpyi : pInt e.p (pts i).2 := by
      by_cases hy : (pts i).2 = 0
      · rw [hy]; exact pInt_zero
      · refine (pInt_iff_padicValRat_nonneg hy).mpr ?_
        have hrhs : pInt e.p ((pts i).1 ^ 3 + A_q * (pts i).1 + B_q) :=
          (pInt_add (pInt_add (pInt_pow hpxi 3).1 (pInt_mul hpAq hpxi).1).1 hpBq).1
        have h2 : 0 ≤ padicValRat e.p ((pts i).2 ^ 2) := by
          rw [hpts_eq i]; exact (pInt_iff_padicValRat_nonneg (by rw [← hpts_eq i]; exact pow_ne_zero 2 hy)).mp hrhs
        rw [show padicValRat e.p ((pts i).2 ^ 2) = 2 * padicValRat e.p (pts i).2 by simp [padicValRat.pow]] at h2
        omega
    obtain ⟨hd2p, hdr2⟩ := pInt_pow (pInt_nat (p := e.p) d) 2
    obtain ⟨hd3p, hdr3⟩ := pInt_pow (pInt_nat (p := e.p) d) 3
    obtain ⟨hXp, hXr⟩ := pInt_mul hd2p hpxi
    obtain ⟨_, hYr⟩ := pInt_mul hd3p hpyi
    have hiso_P : iso (redPt hp2 hp3 hΔ hΔAZ (P i)) = toPtMod hp2 hp3 hΔe (some (xN, yN)) hPoc := by
      dsimp only [iso, P, redPt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hXp' : (((d : ℚ) ^ 2 * (pts i).1).den : ZMod e.p) ≠ 0 := hXp
      rw [dif_pos hXp']
      exact vc_iso_symm_eq C (scMod (AZ : ZMod e.p) (BZ : ZMod e.p)) (scMod (e.a : ZMod e.p) (e.b : ZMod e.p))
        hCeq rfl rfl rfl _ _ (xN : ZMod e.p) (yN : ZMod e.p) _ _
        (by rw [hXr, hdr2, redMod_nat, hrxi]; simp [C, xN]; ring)
        (by rw [hYr, hdr3, redMod_nat, hryi]; simp [C, yN]; ring)
    have hsmul_Z : (e.N / 3) • toPtMod hp2 hp3 hΔe (some (xN, yN)) hPoc = cN • G := by
      obtain ⟨hL, hLeq⟩ := ecSmulMod_sound hp2 hp3 hp2048 hΔe (e.N / 3) hN3lt (some (xN, yN)) hPoc
      obtain ⟨hR, hReq⟩ := ecSmulMod_sound hp2 hp3 hp2048 hΔe cN (Nat.lt_trans (by simpa [cN] using of_decide_eq_true hc_lt) (by decide : 3 < 2048)) (some (e.gx, e.gy)) hGoc
      rw [← hLeq, ← hReq]
      exact toPtMod_congr hsmul_eq hL hR
    have hval_eq : (χ (P i)).val • G = cN • G := by
      dsimp only [χ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [hφ, hcard_eq, hiso_P, hsmul_Z]
    have hval_c : (χ (P i)) = (cN : ZMod 3) := by
      have hG20 : (2 : ℕ) • G ≠ 0 := fun h => hG0 (by
        calc G = (2 : ℕ) • G + G := by rw [h, zero_add]
          _ = (3 : ℕ) • G := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
          _ = 0 := hG3)
      have hG2G : (2 : ℕ) • G ≠ G := fun h => hG0 (by
        have := congrArg (fun X => X - G) h; simpa [two_nsmul] using this)
      have hv0 : (0 : ZMod 3).val = 0 := rfl
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      have hv2 : (2 : ZMod 3).val = 2 := rfl
      have hc_cases : cN = 0 ∨ cN = 1 ∨ cN = 2 := by
        have : cN < 3 := of_decide_eq_true hc_lt; omega
      generalize hcv : χ (P i) = z
      rw [hcv] at hval_eq
      have hfinish : ∀ c : ℕ, c = 0 ∨ c = 1 ∨ c = 2 → ∀ w : ZMod 3, w.val • G = c • G → w = (c : ZMod 3) := by
        intro c hc w hw
        have hwv : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by have := ZMod.val_lt w; omega
        have heq_val : w.val = c := by
          rcases hwv with h1 | h1 | h1 <;> rcases hc with rfl | rfl | rfl <;> rw [h1] at hw ⊢ <;>
            first
            | rfl
            | (exfalso; rw [zero_nsmul, one_nsmul] at hw; exact hG0 hw.symm)
            | (exfalso; rw [zero_nsmul] at hw; exact hG20 hw.symm)
            | (exfalso; rw [one_nsmul, zero_nsmul] at hw; exact hG0 hw)
            | (exfalso; rw [one_nsmul] at hw; exact hG2G hw.symm)
            | (exfalso; rw [zero_nsmul] at hw; exact hG20 hw)
            | (exfalso; rw [one_nsmul] at hw; exact hG2G hw)
        rw [← ZMod.natCast_zmod_val w, heq_val]
      exact hfinish cN hc_cases z hval_eq
    exact hval_c
  choose χ hχ using hchi_ex
  have hli : LinearIndependent ℤ P := linearIndependent_of_zmod3_inv hno3 P χ
    (fun t j => ((inv.getD t.val []).getD j.val 0 : ZMod 3)) fun i j => by
    have hij := List.all_eq_true.mp (List.all_eq_true.mp hInv i (List.mem_finRange _)) j (List.mem_finRange _)
    simp only [beq_iff_eq] at hij
    have hfold : ∀ (l : List (Fin k)) (acc : ℕ),
        ((l.foldl (fun a t => a + (mat.getD t.val []).getD i.val 0 * (inv.getD t.val []).getD j.val 0) acc : ℕ) : ZMod 3) =
        (acc : ZMod 3) + (l.map fun t => ((mat.getD t.val []).getD i.val 0 : ZMod 3) * ((inv.getD t.val []).getD j.val 0 : ZMod 3)).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; push_cast; ring
    have hsumZ : ∑ t : Fin k, χ t (P i) * ((inv.getD t.val []).getD j.val 0 : ZMod 3) =
        (((List.finRange k).foldl (fun a t => a + (mat.getD t.val []).getD i.val 0 * (inv.getD t.val []).getD j.val 0) 0 : ℕ) : ZMod 3) := by
      rw [hfold, Nat.cast_zero, zero_add]; simp_rw [hχ, Fin.sum_univ_def]
    rw [hsumZ, ← ZMod.natCast_mod, hij]
    split_ifs <;> simp
  have : Module.Finite ℤ (Pt AZ BZ ℚ) := mordell_weil_short hΔ
  have hrank : k ≤ Module.finrank ℤ (Pt AZ BZ ℚ) := by simpa using hli.fintype_card_le_finrank
  obtain ⟨E, u, hu, hEA, hEB, hErk⟩ := exists_ratEllipticCurve_rank_eq_scaled hΔ
  refine ⟨E, u, hu, ?_, ?_, hErk ▸ hrank, ?_⟩
  · have := congrArg (Int.cast (R := ℚ)) hEA; push_cast at this; linarith [hAZq]
  · have := congrArg (Int.cast (R := ℚ)) hEB; push_cast at this; linarith [hBZq]
  · have hAle : E.A.natAbs ≤ AZ.natAbs := by
      rw [← hEA, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (pow_pos hu 4)
    have hBle : E.B.natAbs ≤ BZ.natAbs := by
      rw [← hEB, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (pow_pos hu 6)
    have hAZb : AZ.natAbs ≤ ratH A_q ^ 4 * ratH B_q ^ 4 := by
      dsimp only [AZ]; simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      calc A_q.num.natAbs * A_q.den ^ 3 * B_q.den ^ 4
          ≤ ratH A_q * ratH A_q ^ 3 * ratH B_q ^ 4 := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _; exact le_max_right _ _
        _ = ratH A_q ^ 4 * ratH B_q ^ 4 := by ring
    have hBZb : BZ.natAbs ≤ ratH A_q ^ 6 * ratH B_q ^ 6 := by
      dsimp only [BZ]; simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      calc B_q.num.natAbs * A_q.den ^ 6 * B_q.den ^ 5
          ≤ ratH B_q * ratH A_q ^ 6 * ratH B_q ^ 5 := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _; exact le_max_right _ _
        _ = ratH A_q ^ 6 * ratH B_q ^ 6 := by ring
    refine max_le ?_ ?_
    · calc 4 * E.A.natAbs ^ 3 ≤ 4 * (ratH A_q ^ 4 * ratH B_q ^ 4) ^ 3 := by gcongr; exact hAle.trans hAZb
        _ = 4 * ratH A_q ^ 12 * ratH B_q ^ 12 := by ring
        _ ≤ 27 * ratH A_q ^ 12 * ratH B_q ^ 12 := by gcongr; decide
    · calc 27 * E.B.natAbs ^ 2 ≤ 27 * (ratH A_q ^ 6 * ratH B_q ^ 6) ^ 2 := by gcongr; exact hBle.trans hBZb
        _ = 27 * ratH A_q ^ 12 * ratH B_q ^ 12 := by ring
def ratJ (E : EllipticCurveRank.RatEllipticCurve) : ℚ :=
  4 * (E.A : ℚ) ^ 3 / (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)
lemma ratJ_eq_of_scaled {E : EllipticCurveRank.RatEllipticCurve} {u : ℕ} {d : ℕ} {A_q B_q : ℚ}
    (hu : 0 < u) (hd : 0 < d)
    (hA : (E.A : ℚ) * (u : ℚ) ^ 4 = (d : ℚ) ^ 4 * A_q)
    (hB : (E.B : ℚ) * (u : ℚ) ^ 6 = (d : ℚ) ^ 6 * B_q) :
    ratJ E = 4 * A_q ^ 3 / (4 * A_q ^ 3 + 27 * B_q ^ 2) := by
  have hΔE : 4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2 ≠ 0 := by exact_mod_cast E.Δ_ne_zero
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hΔeq' : (4 * ((E.A : ℚ) * (u : ℚ) ^ 4) ^ 3 + 27 * ((E.B : ℚ) * (u : ℚ) ^ 6) ^ 2) =
      4 * ((d : ℚ) ^ 4 * A_q) ^ 3 + 27 * ((d : ℚ) ^ 6 * B_q) ^ 2 := by rw [hA, hB]
  have hΔq : 4 * A_q ^ 3 + 27 * B_q ^ 2 ≠ 0 := by
    intro h0
    have hl : (u : ℚ) ^ 12 * (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2) = 0 := by
      have : (4 * ((E.A : ℚ) * (u : ℚ) ^ 4) ^ 3 + 27 * ((E.B : ℚ) * (u : ℚ) ^ 6) ^ 2) = 0 := by
        rw [hΔeq']; linear_combination (d : ℚ) ^ 12 * h0
      linear_combination this
    exact mul_ne_zero (pow_ne_zero 12 hu0) hΔE hl
  dsimp only [ratJ]; field_simp [hΔE, hΔq]
  have hnum : ((E.A : ℚ) * (u : ℚ) ^ 4) ^ 3 = ((d : ℚ) ^ 4 * A_q) ^ 3 := by rw [hA]
  have hden : (4 * ((E.A : ℚ) * (u : ℚ) ^ 4) ^ 3 + 27 * ((E.B : ℚ) * (u : ℚ) ^ 6) ^ 2) =
      4 * ((d : ℚ) ^ 4 * A_q) ^ 3 + 27 * ((d : ℚ) ^ 6 * B_q) ^ 2 := hΔeq'
  have hcross : (u : ℚ) ^ 12 * (d : ℚ) ^ 12 *
      (4 * (E.A : ℚ) ^ 3 * (4 * A_q ^ 3 + 27 * B_q ^ 2) - 4 * A_q ^ 3 * (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)) = 0 := by
    linear_combination 4 * (4 * ((d : ℚ) ^ 4 * A_q) ^ 3 + 27 * ((d : ℚ) ^ 6 * B_q) ^ 2) * hnum
      - 4 * ((d : ℚ) ^ 4 * A_q) ^ 3 * hden
  have h0 := (mul_eq_zero.mp hcross).resolve_left (mul_ne_zero (pow_ne_zero 12 hu0) (pow_ne_zero 12 hd0))
  linarith
lemma fiber_card_le_of_polyFrac [DecidableEq EllipticCurveRank.RatEllipticCurve]
    {E : ℕ → EllipticCurveRank.RatEllipticCurve}
    (num den : Polynomial ℚ) (degJ : ℕ)
    (hdeg : num.natDegree ≤ degJ ∧ den.natDegree ≤ degJ)
    (t : ℕ → ℚ) (ht : Function.Injective t)
    (J : ℕ → ℚ)
    (hJ : ∀ k, den.eval (t k) ≠ 0 ∧ J k = num.eval (t k) / den.eval (t k))
    (hne : ∃ k1 k2, J k1 ≠ J k2)
    (hinv : ∀ k1 k2, E k1 = E k2 → J k1 = J k2) :
    ∀ K : ℕ, K ≤ max degJ 1 * ((Finset.range K).image E).card := by
  classical
  intro K
  let D := max degJ 1
  have hfib : ∀ e : EllipticCurveRank.RatEllipticCurve,
      ((Finset.range K).filter (fun k => E k = e)).card ≤ D := by
    intro e
    by_cases hneE : ∃ k₀, E k₀ = e
    · obtain ⟨k₀, hk₀⟩ := hneE
      let c : ℚ := J k₀
      let P : Polynomial ℚ := num - Polynomial.C c * den
      have hPne : P ≠ 0 := by
        intro hP0
        obtain ⟨k1, k2, h12⟩ := hne
        have hev : ∀ k, J k = c := fun k => by
          have hk : P.eval (t k) = 0 := by rw [hP0, Polynomial.eval_zero]
          simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hk
          rw [(hJ k).2, div_eq_iff (hJ k).1]; linarith
        exact h12 ((hev k1).trans (hev k2).symm)
      have hPdeg : P.natDegree ≤ D :=
        (Polynomial.natDegree_sub_le _ _).trans <| max_le
          (hdeg.1.trans (le_max_left _ _))
          ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg.2.trans (le_max_left _ _)))
      have hsub : ((Finset.range K).filter (fun k => E k = e)).image t ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        have hEk : E k = e := (Finset.mem_filter.mp hk).2
        have hJk : J k = c := hinv k k₀ (hEk.trans hk₀.symm)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        have := (hJ k).2; rw [hJk] at this
        have := (eq_div_iff (hJ k).1).mp this; linarith
      calc ((Finset.range K).filter (fun k => E k = e)).card
          = (((Finset.range K).filter (fun k => E k = e)).image t).card := (Finset.card_image_of_injective _ ht).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ D := hPdeg
    · have : (Finset.range K).filter (fun k => E k = e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _ hEk; exact hneE ⟨k, hEk⟩
      simp [this]
  calc K = (Finset.range K).card := (Finset.card_range K).symm
    _ = ∑ e ∈ (Finset.range K).image E, ((Finset.range K).filter (fun k => E k = e)).card :=
        Finset.card_eq_sum_card_image E (Finset.range K)
    _ ≤ ∑ _e ∈ (Finset.range K).image E, D := Finset.sum_le_sum fun e _ => hfib e
    _ = D * ((Finset.range K).image E).card := by simp [mul_comm]
lemma heightLE_finite (H : ℕ) : (EllipticCurveRank.RatEllipticCurve.heightLE H).Finite := by
  let box : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Set.Icc (-(H : ℤ)) (H : ℤ)
  have hfin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hinj : Function.Injective (fun E : EllipticCurveRank.RatEllipticCurve => (E.A, E.B)) := by
    intro E1 E2 h
    have hA : E1.A = E2.A := congrArg Prod.fst h
    have hB : E1.B = E2.B := congrArg Prod.snd h
    cases E1; cases E2; simp_all
  refine (hfin.preimage hinj.injOn).subset fun E hE => ?_
  change max (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2) ≤ H at hE
  have hA : E.A.natAbs ≤ H := by
    have h1 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have h2 : E.A.natAbs ≤ E.A.natAbs ^ 3 := Nat.le_self_pow (by decide) _
    omega
  have hB : E.B.natAbs ≤ H := by
    have h1 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have h2 : E.B.natAbs ≤ E.B.natAbs ^ 2 := Nat.le_self_pow (by decide) _
    omega
  simp only [box, Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
lemma not_asymptotic_of_family [DecidableEq EllipticCurveRank.RatEllipticCurve]
    (E : ℕ → EllipticCurveRank.RatEllipticCurve)
    (hrank : ∀ k, 22 ≤ (E k).rank)
    (hheight : ∃ C D, 1 ≤ C ∧ 1 ≤ D ∧ ∀ k, (E k).naiveHeight ≤ C * (k + 1) ^ D)
    (hfiber : ∃ degJ, 1 ≤ degJ ∧ ∀ K, K ≤ degJ * ((Finset.range K).image E).card) :
    ¬ (type_of% @EllipticCurveRank.RatEllipticCurve.twentyone_le_rank_height_count_asymptotic) := by
  rintro ⟨f, hf, hbound⟩
  obtain ⟨C, D, hC, hD, hh⟩ := hheight
  obtain ⟨degJ, hdegJ, hcard⟩ := hfiber
  let ε : ℝ := 1 / (2 * (D : ℝ))
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ H : ℕ in Filter.atTop, f H ≤ ε :=
    (Filter.Tendsto.eventually hf (Iic_mem_nhds hεpos))
  obtain ⟨H0, hH0⟩ := Filter.eventually_atTop.mp hev
  let m : ℕ := max (max H0 2) (degJ ^ (2 * D) * C + 1)
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmH0 : H0 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmbig : degJ ^ (2 * D) * C + 1 ≤ m := le_max_right _ _
  let K : ℕ := m ^ 2
  let HK : ℕ := C * K ^ D
  have hHK_ge : m ≤ HK := calc
    m ≤ m ^ 2 := by nlinarith
    _ = K := rfl
    _ ≤ K ^ D := Nat.le_self_pow (by omega) K
    _ ≤ C * K ^ D := Nat.le_mul_of_pos_left _ (by omega)
  have hHK_gt1 : 1 < HK := by omega
  have hHK_f : f HK ≤ ε := hH0 HK (hmH0.trans hHK_ge)
  have hsub : ((Finset.range K).image E : Set EllipticCurveRank.RatEllipticCurve) ⊆
      {e ∈ EllipticCurveRank.RatEllipticCurve.heightLE HK | 21 ≤ e.rank} := by
    intro e he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨k, hk, rfl⟩
    have hklt : k < K := Finset.mem_range.mp hk
    refine ⟨?_, le_trans (by decide : 21 ≤ 22) (hrank k)⟩
    change (E k).naiveHeight ≤ HK
    exact (hh k).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hklt D))
  have hfinHK : {e ∈ EllipticCurveRank.RatEllipticCurve.heightLE HK | 21 ≤ e.rank}.Finite :=
    (heightLE_finite HK).subset (fun _ h => h.1)
  have hncard_ge : ((Finset.range K).image E).card ≤
      {e ∈ EllipticCurveRank.RatEllipticCurve.heightLE HK | 21 ≤ e.rank}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfinHK
  have hK_nat : K ≤ degJ * {e ∈ EllipticCurveRank.RatEllipticCurve.heightLE HK | 21 ≤ e.rank}.ncard :=
    (hcard K).trans (Nat.mul_le_mul_left degJ hncard_ge)
  have hK_real : (K : ℝ) ≤ (degJ : ℝ) * (HK : ℝ) ^ ε := by
    have h1 : (K : ℝ) ≤ (degJ : ℝ) * ({e ∈ EllipticCurveRank.RatEllipticCurve.heightLE HK | 21 ≤ e.rank}.ncard : ℝ) := by
      exact_mod_cast hK_nat
    have h2 := hbound HK hHK_gt1
    have h3 : (HK : ℝ) ^ f HK ≤ (HK : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ HK)) hHK_f
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg degJ))
  have hpow : (K : ℝ) ^ (2 * D) ≤ ((degJ : ℝ) * (HK : ℝ) ^ ε) ^ (2 * D) :=
    pow_le_pow_left₀ (Nat.cast_nonneg K) hK_real (2 * D)
  have hrhs : ((degJ : ℝ) * (HK : ℝ) ^ ε) ^ (2 * D) = (degJ : ℝ) ^ (2 * D) * (HK : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((HK : ℝ) ^ ε) (2 * D), ← Real.rpow_mul (Nat.cast_nonneg HK)]
    have hmul : ε * ((2 * D : ℕ) : ℝ) = 1 := by
      dsimp only [ε]; push_cast; field_simp [hDpos.ne']
    rw [hmul, Real.rpow_one]
  rw [hrhs] at hpow
  have hnat : K ^ (2 * D) ≤ degJ ^ (2 * D) * HK := by exact_mod_cast hpow
  have hcancel : K ^ D * K ^ D ≤ K ^ D * (degJ ^ (2 * D) * C) := by
    dsimp only [HK] at hnat
    calc K ^ D * K ^ D = K ^ (2 * D) := by rw [← pow_add, two_mul]
      _ ≤ degJ ^ (2 * D) * (C * K ^ D) := hnat
      _ = K ^ D * (degJ ^ (2 * D) * C) := by ring
  have hKD : K ^ D ≤ degJ ^ (2 * D) * C := Nat.le_of_mul_le_mul_left hcancel (pow_pos (by dsimp [K]; nlinarith) D)
  have hm_le : m ≤ degJ ^ (2 * D) * C := by
    have : m ≤ K ^ D := by
      calc m ≤ m ^ 2 := by nlinarith
        _ = K := rfl
        _ ≤ K ^ D := Nat.le_self_pow (by omega) K
    exact this.trans hKD
  omega
end OMA_ParamRank

namespace ThreefoldIdentities
section Definitions
variable {K : Type*} [Field K]
def parameters (t : K) : K × K × K :=
  let m := 2 * t / (1 - t ^ 2) - 1
  let n := m / (1 + m)
  (m, n, (m ^ 2 - 1) * (n ^ 2 - 1))
def phi (C x y : K) : K × K :=
  ((y / (x + 1)) ^ 2, y * (1 - (1 - C) / (x + 1) ^ 2))
def psi (C z w : K) : K × K :=
  ((w / (2 * z)) ^ 2 - 1, w * (1 - C ^ 2 / z ^ 2) / 8)
def abscissa (C x other slope : K) : K :=
  slope ^ 2 - (1 + C) - x - other
def products (t x y z w : K) : K × K × K × K × K × K × K :=
  let (m, n, C) := parameters t
  let N := n ^ 2 - 1
  let (p, v) := psi C z w
  let tangent := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
  let X := abscissa C x x tangent
  let Y := tangent * (x - X) - y
  let slope := (Y - m * n * N) / (X - N)
  let sx := abscissa C X N slope
  let sy := slope * (N - sx) - m * n * N
  let chord := (v + sy) / (p - sx)
  let q := abscissa C p sx chord
  let ordinate := chord * (p - q) - v
  let ratio (k : K) : K :=
    (v - chord * (p + k)) * (y / (x + k) - tangent) / (m * n * N - slope * (N + k))
  let a := ratio 0
  let r := w / (2 * z)
  let g := n * ratio 1 / r
  (p, q, a, r, g, ordinate / (q * g), v / (p * r))
def derivative (i j k v partner : K) : K :=
  let s := i + j + k + v
  let c := i * j * k + (i * j + i * k + j * k) * v
  let d := i * j * k * v
  2 * (s + partner * (1 - d)) * (1 - d) - 4 * (s + c)
def lastMark (i j k partner v ell root marks : K) : K :=
  derivative i j k v partner / (4 * marks * root * (v * root + ell))
structure Marks (K : Type*) where
  m01 : K
  m02 : K
  m03 : K
  m04 : K
  m05 : K
  m12 : K
  m13 : K
  m14 : K
  m15 : K
  m23 : K
  m24 : K
  m25 : K
  m34 : K
  m35 : K
  m45 : K
def sextuple (t x y z w : K) : (K × K × K × K × K × K) × Marks K :=
  let (m, n, _) := parameters t
  let (p, q, a, r, g, u, v) := products t x y z w
  let b := (m ^ 2 - 1) / a
  let c := p / a
  let d := q / a
  let ell := (a + b - c - d) / (2 * (m - n))
  let total := a + b - 2 * m * ell
  let delta := r * g * u * v / (m * n)
  let e := (total + delta) / 2
  let f := (total - delta) / 2
  let mk : Marks K :=
    { m01 := m
      m02 := r
      m03 := g
      m04 := lastMark a c d b e ell n (r * g)
      m05 := lastMark a c d b f ell n (r * g)
      m12 := u
      m13 := v
      m14 := lastMark b c d a e ell n (u * v)
      m15 := lastMark b c d a f ell n (u * v)
      m23 := n
      m24 := lastMark c a b d e ell m (r * u)
      m25 := lastMark c a b d f ell m (r * u)
      m34 := lastMark d a b c e ell m (g * v)
      m35 := lastMark d a b c f ell m (g * v)
      m45 := ell }
  ((a, b, c, d, e, f), mk)
def sym4 (a b c d : K) : K × K × K × K :=
  (a + b + c + d,
   a * b + a * c + a * d + b * c + b * d + c * d,
   a * b * c + a * b * d + a * c * d + b * c * d,
   a * b * c * d)
def sym5 (a b c d e : K) : K × K × K × K × K :=
  (a + b + c + d + e,
   a * b + a * c + a * d + a * e + b * c + b * d + b * e + c * d + c * e + d * e,
   a * b * c + a * b * d + a * b * e + a * c * d + a * c * e + a * d * e
     + b * c * d + b * c * e + b * d * e + c * d * e,
   a * b * c * d + a * b * c * e + a * b * d * e + a * c * d * e + b * c * d * e,
   a * b * c * d * e)
def sym6 (a b c d e f : K) : K × K × K × K × K × K :=
  (a + b + c + d + e + f,
   a * b + a * c + a * d + a * e + a * f + b * c + b * d + b * e + b * f
     + c * d + c * e + c * f + d * e + d * f + e * f,
   a * b * c + a * b * d + a * b * e + a * b * f + a * c * d + a * c * e + a * c * f
     + a * d * e + a * d * f + a * e * f + b * c * d + b * c * e + b * c * f
     + b * d * e + b * d * f + b * e * f + c * d * e + c * d * f + c * e * f + d * e * f,
   a * b * c * d + a * b * c * e + a * b * c * f + a * b * d * e + a * b * d * f
     + a * b * e * f + a * c * d * e + a * c * d * f + a * c * e * f + a * d * e * f
     + b * c * d * e + b * c * d * f + b * c * e * f + b * d * e * f + c * d * e * f,
   a * b * c * d * e + a * b * c * d * f + a * b * c * e * f
     + a * b * d * e * f + a * c * d * e * f + b * c * d * e * f,
   a * b * c * d * e * f)
def coefficients (s : K × K × K × K × K × K) : K × K × K × K :=
  let (a, b, c, d, e, f) := s
  let u := a * a - 4 * b
  let X := 3 * (-u * u + 56 * a * a - 128 * b + 64 * d + 128 * f - 256) / 32
  let Y := 27 * (-3 * a * u * u + 16 * a ^ 3 - 32 * u * c - 128 * a * b
    - 64 * a * d + 256 * a + 512 * c + 256 * e) / 128
  let r := a * u + 8 * c
  let H := 81 * (r * r + 8 * e * r - u * u * f + 64 * f * (d + f)) / 4
  let m := -3 * a / 2
  let A := (m ^ 4 - 6 * X * m ^ 2 + 8 * Y * m - 3 * X ^ 2 - H) / 4
  let B := Y ^ 2 - X * (X ^ 2 + A)
  (A, B, X, Y)
def qEval (F : K × K × K × K × K) (u : K) : K :=
  F.1 + F.2.1 * u + F.2.2.1 * u ^ 2 + F.2.2.2.1 * u ^ 3 + F.2.2.2.2 * u ^ 4
def qDeriv1 (F : K × K × K × K × K) (u : K) : K :=
  F.2.1 + 2 * F.2.2.1 * u + 3 * F.2.2.2.1 * u ^ 2 + 4 * F.2.2.2.2 * u ^ 3
def qDeriv2 (F : K × K × K × K × K) (u : K) : K :=
  2 * F.2.2.1 + 6 * F.2.2.2.1 * u + 12 * F.2.2.2.2 * u ^ 2
def qDeriv3 (F : K × K × K × K × K) (u : K) : K :=
  6 * F.2.2.2.1 + 24 * F.2.2.2.2 * u
def qShift (F : K × K × K × K × K) (a : K) : K × K × K × K × K :=
  let (c0, c1, c2, c3, c4) := F
  (c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3 + c4 * a ^ 4,
   c1 + 2 * c2 * a + 3 * c3 * a ^ 2 + 4 * c4 * a ^ 3,
   c2 + 3 * c3 * a + 6 * c4 * a ^ 2,
   c3 + 4 * c4 * a,
   c4)
def qInvariants (F : K × K × K × K × K) : K × K :=
  let (e, d, c, b, a) := F
  let I := 12 * a * e - 3 * b * d + c * c
  let J := 72 * a * c * e + 9 * b * c * d - 27 * a * d * d - 27 * b * b * e - 2 * c ^ 3
  (-27 * I, -27 * J)
def quartic (a b : K) (rest : K × K × K × K) : K × K × K × K × K :=
  let (s, j, v, p) := rest
  let q0 := a ^ 2 / 4 - b
  let q1 := -a / 2
  let q2 : K := 1 / 4
  let g0 := (s - a) * (-a - s) / 4 + j - b
  let g1 := (s - a) / 2
  let c0 := q0 * (g0 ^ 2 - 4 * p) + 4 * p * q0 ^ 2
  let c1 := 4 * v - 2 * s * g0 + q0 * (2 * g0 * g1 - 4 * v) + q1 * (g0 ^ 2 - 4 * p) + 8 * p * q0 * q1
  let c2 := 4 * (1 + j) - 2 * (g0 + s * g1) + q0 * g1 ^ 2 + q1 * (2 * g0 * g1 - 4 * v)
    + q2 * (g0 ^ 2 - 4 * p) + 4 * p * (q1 ^ 2 + 2 * q0 * q2)
  let c3 := -2 * g1 + q1 * g1 ^ 2 + q2 * (2 * g0 * g1 - 4 * v) + 8 * p * q1 * q2
  let c4 := q2 * g1 ^ 2 + 4 * p * q2 ^ 2
  (c0, c1, c2, c3, c4)
def difference (F : K × K × K × K × K) (z v : K) (scale : K := 1) : K × K :=
  let f := qEval F z
  let g := qDeriv1 F z
  let h := qDeriv2 F z
  let j := qDeriv3 F z
  let x := 9 * g * g / (4 * f) - 3 * h
  let y := 3 * v * (9 * g * (2 * h * f - g * g) / (4 * f * f) - 3 * j) / 2
  (x / scale ^ 2, y / scale ^ 3)
def pair (F : K × K × K × K × K) (a : K) (rest : K × K × K × K) (mark : K) : K × K :=
  let (s, j, _, _) := rest
  let r := 2 * mark
  let d := r * r
  let h0 := (3 * (a * a + d) - 2 * a * s - s * s) / 4 + 1 + j
  let h1 := (3 * a - s) / 2
  let g := qShift F a
  let g2 := g.2.2.1
  let g3 := g.2.2.2.1
  let g4 := g.2.2.2.2
  let x := 9 * h0 ^ 2 / d - 6 * g2
  let y := 27 * (h0 ^ 3 - g2 * h0 * d + (g3 * h1 - 2 * g4 * h0) * d * d) / r ^ 3
  (x, y)
def quintuple (s : K × K × K × K × K) (f : K) : K × K :=
  let (a, b, c, _, e) := s
  let g := -2 * a ^ 3 + a * a * e + a * a * f + 2 * a * e * f - 3 * e * f * f + f ^ 3
    + 8 * a * b - 4 * b * e - 4 * b * f - 16 * c - 24 * e - 8 * f
  (3 * (f - a + 2 * e) / 2, 9 * g / 4)
def extraInput (t h a : K) : K :=
  let (m, _, _) := parameters t
  let b := (m * m - 1) / a
  let u := h * h + 2 * m * h + 1
  t * ((t * h * h + 2 * m * h + 1) * a + 2 * (t - 1) * h * (m * h + 1)
    - (h * h + 2 * m * t * h + t) * b) / ((t - 1) * u)
def eval1 {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | c :: cs => (c : R) + x * eval1 x cs
def eval2 {R : Type*} [Ring R] (t h : R) : List (List ℤ) → R
  | [] => 0
  | row :: rows => eval1 t row + h * eval2 t h rows
def eval3 {R : Type*} [Ring R] (t h a : R) : List (List (List ℤ)) → R
  | [] => 0
  | mat :: mats => eval2 t h mat + a * eval3 t h a mats
def extraRootGrid : List (List (List ℤ)) :=
[[[0,0,0,0,0,0,0,-192,960,-704,-3200,4160,4800,-7040,-5056,5696,4224,-2112,-2240,64,512,128],[0,0,0,0,0,0,128,-256,-2816,10240,-2304,-26752,14720,35840,-12160,-34176,-2816,19584,8704,-3840,-3456,-640],[0,0,0,0,0,256,-2432,8576,-10112,-14016,46272,-15936,-46976,16448,27840,21120,-9920,-34496,-7936,12864,7360,1088],[0,0,0,0,-128,768,768,-17024,51712,-55296,-20096,91904,-54912,-24192,49152,-30080,-12544,31232,3968,-13056,-5632,-640],[0,0,0,-64,960,-5824,17920,-25408,-3776,62592,-60352,-29376,67712,-11584,-18112,16320,-10752,-11904,5504,5248,896],[0,0,0,0,0,128,-768,640,3840,-5888,-8192,14848,11008,-17664,-11008,9984,7168,-1664,-2048,-384],[0,0,0,0,0,-64,320,-192,-1280,1600,2112,-3328,-1984,3264,1280,-1600,-576,320,128]],[[0,0,0,0,0,-32,320,-960,32,4352,-4288,-7712,11200,7648,-13472,-5376,8864,3136,-3072,-1312,384,256,32],[0,0,0,0,-128,960,-2976,4608,-32,-17600,28608,13568,-64608,7232,71232,-12800,-47328,1728,18112,3840,-2592,-1536,-288],[0,0,0,96,-608,352,6880,-23200,20256,38816,-93344,11264,129472,-69952,-100224,60384,56864,-14176,-24096,-7584,3936,4000,864],[0,0,64,-896,5120,-14208,12800,32000,-93696,37248,144192,-152832,-84096,145024,23104,-37632,-18688,-25472,13440,22144,-1152,-5376,-1088],[0,0,-32,416,-3008,12896,-28384,15584,56128,-104992,22752,90752,-90592,31104,38848,-85920,17024,56672,-15232,-19808,2016,3296,480],[0,0,-32,448,-2208,4736,-2368,-9728,22560,-15680,-21696,55936,-19808,-58048,48576,29696,-35616,-9408,12384,2496,-1792,-448],[0,0,0,0,-64,416,-608,-1344,3968,576,-8896,3040,10400,-5600,-7136,4224,3008,-1536,-768,224,96]],[[0,0,0,32,-208,240,1008,-2144,-1968,6400,2048,-10464,-1536,10592,1424,-6816,-1392,2688,864,-576,-272,48,32],[0,0,-16,32,528,-2224,448,9680,-8064,-20384,18272,30336,-17248,-36000,3904,30848,6656,-16288,-6480,4384,2256,-368,-256,-16],[0,-16,176,-688,400,4416,-10128,-2768,26656,-8608,-25248,-3168,4944,49408,11024,-74656,-16512,49200,13136,-14064,-4992,832,544,112],[0,0,64,-288,-96,1824,-352,-8576,14560,-992,-38880,59168,27296,-117984,12000,106656,-18016,-49184,32,8192,3904,1472,-512,-288],[0,48,-592,2480,-2944,-8352,29632,-18704,-54080,102464,-4528,-147168,106992,80288,-116160,5216,43936,-27760,1760,15024,-4560,-3840,544,304],[0,-32,400,-1984,4720,-3472,-10272,30576,-22688,-35680,82048,-26560,-80320,87840,15712,-77504,24224,34368,-18320,-8896,4944,1456,-448,-112],[0,0,16,-160,592,-592,-2032,5792,-592,-14176,12048,15840,-23744,-7680,23008,-288,-12688,1888,4032,-704,-688,80,48]],[[0,0,-8,72,-160,-232,1096,16,-2992,816,4768,-1184,-5104,288,3840,752,-1936,-816,552,344,-48,-56,-8],[0,8,-16,-264,1168,-552,-4624,5576,8448,-12080,-12576,12144,19232,-5456,-22304,-1072,15488,3240,-5584,-2024,720,504,48,-24],[8,-104,328,464,-3912,3728,10344,-17352,-13472,30720,17280,-32176,-27264,21488,32128,-4384,-23336,-6936,9592,6240,-1656,-1792,-40,104],[-24,240,-608,-1232,7776,-5840,-23712,38384,26216,-77216,-2112,66656,-13184,-6816,-2240,-36768,17080,33968,-12128,-13712,3104,2416,-160,-80,-8],[24,-240,776,-120,-4608,8136,4040,-23088,15256,13616,-31648,33664,6128,-66848,35488,49680,-40456,-16576,18008,1400,-2992,472,-40,-96,24],[-8,88,-416,1064,-1360,-792,8032,-14856,-456,39664,-40384,-32432,76576,-10032,-62016,35632,21608,-25544,96,8456,-2128,-1336,480,88,-24],[0,8,-88,368,-504,-1088,4408,-2248,-10344,14720,8672,-28560,4032,28784,-14784,-16192,13472,4728,-6216,-480,1528,-48,-184,8,8]],[[0,0,-4,16,20,-124,-44,440,76,-936,-156,1304,292,-1216,-380,744,324,-280,-176,56,56,-4,-8],[-4,36,-68,-172,540,324,-1492,-732,1992,2656,-1128,-6240,-440,8416,1400,-6784,-1348,3292,748,-916,-228,124,28,-4],[20,-180,472,188,-2524,2020,4396,-5584,-2064,2720,-3420,9488,6956,-19824,-6916,18136,4648,-9100,-1932,2356,384,-212,-24,-8,4],[-24,200,-512,40,1600,-1616,-8,-608,-5280,15104,7872,-36608,-4192,44816,304,-30800,-504,10552,1408,-680,-800,-448,152,48,-16],[4,-4,-88,-32,1808,-3200,-5636,17848,2376,-39104,14164,42024,-25260,-19384,14540,-2920,1656,7492,-5516,-3176,2252,440,-312,16,12],[4,-60,300,-500,-620,3124,-2220,-4548,8192,-2464,-6600,13392,-7432,-13824,18632,4016,-15180,2748,5788,-2556,-844,748,-28,-76,8],[0,-4,48,-192,136,1012,-2232,-1212,7700,-2896,-12900,11368,11452,-16800,-4228,13808,-1308,-6668,2020,1816,-820,-244,140,12,-8]],[[0,0,2,-14,10,98,-136,-296,504,504,-980,-532,1148,364,-840,-168,376,56,-94,-14,10,2],[-2,12,-20,16,-18,-260,808,480,-3172,184,6088,-1664,-6932,2424,4928,-1760,-2138,700,492,-144,-26,12,-8],[4,-26,64,-100,42,680,-1754,-518,5824,-2508,-9256,6736,8444,-7464,-4492,4220,1164,-1002,56,-92,-118,80,22,-6],[4,-48,140,168,-1232,464,4108,-3480,-7140,7584,6936,-7472,-3616,1824,888,3216,-228,-3440,220,1416,-80,-240,-4,8,4],[-6,54,-132,-80,624,-240,-766,-322,-80,4676,-224,-11384,3320,13592,-5732,-9100,4306,3382,-1420,-616,40,40,82,-2,-12],[0,12,-96,184,366,-1508,116,4376,-2930,-6408,6672,4816,-6916,-1288,2968,-432,684,124,-1360,248,598,-148,-108,24,6],[0,0,-6,38,-32,-246,472,588,-1902,-408,4044,-924,-5208,2604,4200,-3024,-2052,1992,522,-762,-24,154,-16,-12,2]],[[0,0,1,-4,-5,32,4,-112,28,224,-98,-280,154,224,-140,-112,76,32,-23,-4,3],[0,0,-4,22,-8,-142,176,376,-672,-504,1288,308,-1456,28,1008,-168,-416,104,92,-26,-8,2],[-1,6,1,-64,80,202,-416,-192,866,-260,-818,832,148,-876,380,448,-329,-98,89,0,4,2,-4],[2,-14,22,46,-130,-38,178,134,180,-796,-804,1820,988,-2044,-540,1148,42,-214,110,-74,-58,34,10,-2],[0,-6,36,-22,-228,318,611,-1062,-919,1636,916,-1036,-756,-420,602,1252,-386,-958,144,354,-16,-58,-5,2,1],[0,0,6,-26,-22,210,-34,-744,342,1512,-852,-1932,1092,1596,-756,-840,204,264,78,-42,-78,2,22,0,-2],[0,0,0,-2,5,16,-45,-54,180,96,-420,-84,630,0,-630,84,420,-96,-180,54,45,-16,-5,2]]]
def extraRoot (t h a : K) : K :=
  let U := (1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h
  eval3 t h a extraRootGrid / (8 * t ^ 2 * (t - 1) ^ 8 * (t + 1) ^ 5 * a ^ 3 * U ^ 3)
def allSections (t x y z w : K) : K × K × (Fin 22 → K × K) :=
  let ((a, b, c, d, e, f), mk) := sextuple t x y z w
  let (A, B, X, Y) := coefficients (sym6 a b c d e f)
  let F01 := quartic (a + b) (a * b) (sym4 c d e f)
  let F02 := quartic (a + c) (a * c) (sym4 b d e f)
  let F03 := quartic (a + d) (a * d) (sym4 b c e f)
  let F04 := quartic (a + e) (a * e) (sym4 b c d f)
  let F05 := quartic (a + f) (a * f) (sym4 b c d e)
  let F12 := quartic (b + c) (b * c) (sym4 a d e f)
  let F13 := quartic (b + d) (b * d) (sym4 a c e f)
  let F14 := quartic (b + e) (b * e) (sym4 a c d f)
  let F15 := quartic (b + f) (b * f) (sym4 a c d e)
  let F23 := quartic (c + d) (c * d) (sym4 a b e f)
  let F24 := quartic (c + e) (c * e) (sym4 a b d f)
  let F25 := quartic (c + f) (c * f) (sym4 a b d e)
  let F34 := quartic (d + e) (d * e) (sym4 a b c f)
  let F35 := quartic (d + f) (d * f) (sym4 a b c e)
  let F45 := quartic (e + f) (e * f) (sym4 a b c d)
  let chart : K × K × K × K × K := (-(3 * X ^ 2 + 4 * A), 8 * Y, -6 * X, 0, 1)
  let (z4, v4) := quintuple (sym5 a b c d f) e
  let (z5, v5) := quintuple (sym5 a b c d e) f
  let v01 := (a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2
  let v23 := (c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2
  let h1 := e / (mk.m45 + 1)
  let h2 := f / (mk.m45 + 1)
  let pts : Fin 22 → K × K := fun i =>
    match i.val with
    | 0 => (X, Y)
    | 1 => pair F01 (a + b) (sym4 c d e f) mk.m01
    | 2 => pair F02 (a + c) (sym4 b d e f) mk.m02
    | 3 => pair F03 (a + d) (sym4 b c e f) mk.m03
    | 4 => pair F04 (a + e) (sym4 b c d f) mk.m04
    | 5 => pair F05 (a + f) (sym4 b c d e) mk.m05
    | 6 => pair F12 (b + c) (sym4 a d e f) mk.m12
    | 7 => pair F13 (b + d) (sym4 a c e f) mk.m13
    | 8 => pair F14 (b + e) (sym4 a c d f) mk.m14
    | 9 => pair F15 (b + f) (sym4 a c d e) mk.m15
    | 10 => pair F23 (c + d) (sym4 a b e f) mk.m23
    | 11 => pair F24 (c + e) (sym4 a b d f) mk.m24
    | 12 => pair F25 (c + f) (sym4 a b d e) mk.m25
    | 13 => pair F34 (d + e) (sym4 a b c f) mk.m34
    | 14 => pair F35 (d + f) (sym4 a b c e) mk.m35
    | 15 => pair F45 (e + f) (sym4 a b c d) mk.m45
    | 16 => difference F01 0 v01
    | 17 => difference F23 0 v23
    | 18 => difference chart z4 v4 6
    | 19 => difference chart z5 v5 6
    | 20 => difference F04 (extraInput t h1 a) (extraRoot t h1 a)
    | _ => difference F05 (extraInput t h2 a) (extraRoot t h2 a)
  (A, B, pts)
def ThreefoldValid (t x y z w : K) : Prop :=
  let (m, n, C) := parameters t
  let N := n ^ 2 - 1
  let (p, v) := psi C z w
  let tangent := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
  let X := abscissa C x x tangent
  let Y := tangent * (x - X) - y
  let slope := (Y - m * n * N) / (X - N)
  let sx := abscissa C X N slope
  let sy := slope * (N - sx) - m * n * N
  let chord := (v + sy) / (p - sx)
  let q := abscissa C p sx chord
  let (_, _, a, r, g, u, vk) := products t x y z w
  let ((_, b, c, d, e, f), mk) := sextuple t x y z w
  let ell := mk.m45
  let h1 := e / (ell + 1)
  let h2 := f / (ell + 1)
  let U1 := (1 - t ^ 2) * (h1 ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h1
  let U2 := (1 - t ^ 2) * (h2 ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h2
  let v01 := (a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2
  let v23 := (c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2
  let (_, v4) := quintuple (sym5 a b c d f) e
  let (_, v5) := quintuple (sym5 a b c d e) f
  (1 - t ^ 2 ≠ 0) ∧ (t ≠ 0) ∧ (m ≠ 0) ∧
  (z ≠ 0) ∧ (y ≠ 0) ∧ (X - N ≠ 0) ∧ (p - sx ≠ 0) ∧
  (x ≠ 0) ∧ (x + 1 ≠ 0) ∧
  (m * n * N - slope * N ≠ 0) ∧ (m * n * N - slope * (N + 1) ≠ 0) ∧
  (r ≠ 0) ∧ (q ≠ 0) ∧ (p ≠ 0) ∧ (g ≠ 0) ∧ (a ≠ 0) ∧ (u ≠ 0) ∧ (vk ≠ 0) ∧
  (ell ≠ 0) ∧ (ell + 1 ≠ 0) ∧ (ell - 1 ≠ 0) ∧
  (e * n + ell ≠ 0) ∧ (f * n + ell ≠ 0) ∧
  (e * m + ell ≠ 0) ∧ (f * m + ell ≠ 0) ∧
  (mk.m04 ≠ 0) ∧ (mk.m05 ≠ 0) ∧ (mk.m14 ≠ 0) ∧ (mk.m15 ≠ 0) ∧
  (mk.m24 ≠ 0) ∧ (mk.m25 ≠ 0) ∧ (mk.m34 ≠ 0) ∧ (mk.m35 ≠ 0) ∧
  (v01 ≠ 0) ∧ (v23 ≠ 0) ∧ (v4 ≠ 0) ∧ (v5 ≠ 0) ∧
  (U1 ≠ 0) ∧ (U2 ≠ 0) ∧
  (extraRoot t h1 a ≠ 0) ∧ (extraRoot t h2 a ≠ 0)
end Definitions
section Kronecker
private noncomputable def l1Norm (p : MvPolynomial (Fin 3) ℤ) : ℕ :=
  ∑ m ∈ p.support, (MvPolynomial.coeff m p).natAbs
private lemma l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm]
private lemma l1Norm_monomial_le (m : Fin 3 →₀ ℕ) (c : ℤ) :
    l1Norm (MvPolynomial.monomial m c) ≤ c.natAbs := by
  unfold l1Norm
  have hsub : (MvPolynomial.monomial m c).support ⊆ {m} := MvPolynomial.support_monomial_subset
  calc ∑ x ∈ (MvPolynomial.monomial m c).support,
          (MvPolynomial.coeff x (MvPolynomial.monomial m c)).natAbs
      ≤ ∑ x ∈ ({m} : Finset (Fin 3 →₀ ℕ)),
          (MvPolynomial.coeff x (MvPolynomial.monomial m c)).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = c.natAbs := by simp [MvPolynomial.coeff_monomial]
private lemma l1Norm_C (c : ℤ) : l1Norm (MvPolynomial.C c) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact l1Norm_monomial_le 0 c
private lemma l1Norm_X (i : Fin 3) : l1Norm (MvPolynomial.X i) ≤ 1 := by
  rw [MvPolynomial.X]
  exact l1Norm_monomial_le (Finsupp.single i 1) 1
private lemma l1Norm_neg (p : MvPolynomial (Fin 3) ℤ) : l1Norm (-p) = l1Norm p := by
  unfold l1Norm
  simp [MvPolynomial.support_neg]
private lemma l1Norm_add_le (p q : MvPolynomial (Fin 3) ℤ) :
    l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  unfold l1Norm
  calc ∑ m ∈ (p + q).support, (MvPolynomial.coeff m (p + q)).natAbs
      ≤ ∑ m ∈ p.support ∪ q.support, (MvPolynomial.coeff m (p + q)).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ m ∈ p.support ∪ q.support,
          ((MvPolynomial.coeff m p).natAbs + (MvPolynomial.coeff m q).natAbs) := by
        apply Finset.sum_le_sum
        intro m _
        rw [MvPolynomial.coeff_add]
        exact Int.natAbs_add_le _ _
    _ = (∑ m ∈ p.support ∪ q.support, (MvPolynomial.coeff m p).natAbs)
          + ∑ m ∈ p.support ∪ q.support, (MvPolynomial.coeff m q).natAbs :=
        Finset.sum_add_distrib
    _ = (∑ m ∈ p.support, (MvPolynomial.coeff m p).natAbs)
          + ∑ m ∈ q.support, (MvPolynomial.coeff m q).natAbs := by
        congr 1
        · symm; apply Finset.sum_subset Finset.subset_union_left
          intro m _ hm; simp [MvPolynomial.notMem_support_iff.mp hm]
        · symm; apply Finset.sum_subset Finset.subset_union_right
          intro m _ hm; simp [MvPolynomial.notMem_support_iff.mp hm]
private lemma l1Norm_sub_le (p q : MvPolynomial (Fin 3) ℤ) :
    l1Norm (p - q) ≤ l1Norm p + l1Norm q := by
  rw [sub_eq_add_neg, ← l1Norm_neg q]
  exact l1Norm_add_le p (-q)
private lemma l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℤ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)
private lemma mv_mul_eq_sum (p q : MvPolynomial (Fin 3) ℤ) :
    p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q) := by
  have hp : p = ∑ a ∈ p.support, MvPolynomial.monomial a (MvPolynomial.coeff a p) :=
    (MvPolynomial.as_sum p)
  have hq : q = ∑ b ∈ q.support, MvPolynomial.monomial b (MvPolynomial.coeff b q) :=
    (MvPolynomial.as_sum q)
  conv_lhs => rw [hp, hq]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact MvPolynomial.monomial_mul
private lemma l1Norm_mul_le (p q : MvPolynomial (Fin 3) ℤ) :
    l1Norm (p * q) ≤ l1Norm p * l1Norm q := by
  rw [mv_mul_eq_sum]
  calc l1Norm (∑ a ∈ p.support, ∑ b ∈ q.support,
          MvPolynomial.monomial (a + b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q))
      ≤ ∑ a ∈ p.support, l1Norm (∑ b ∈ q.support,
          MvPolynomial.monomial (a + b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q)) :=
        l1Norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          l1Norm (MvPolynomial.monomial (a + b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q)) :=
        Finset.sum_le_sum fun a _ => l1Norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          (MvPolynomial.coeff a p).natAbs * (MvPolynomial.coeff b q).natAbs := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        simpa [Int.natAbs_mul] using
          l1Norm_monomial_le (a + b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q)
    _ = l1Norm p * l1Norm q := by
        unfold l1Norm; rw [Finset.sum_mul_sum]
private lemma support_mul_le (p q : MvPolynomial (Fin 3) ℤ) (i : Fin 3) (dp dq : ℕ)
    (hp : ∀ m ∈ p.support, m i ≤ dp) (hq : ∀ m ∈ q.support, m i ≤ dq) :
    ∀ m ∈ (p * q).support, m i ≤ dp + dq := by
  intro m hm
  rw [mv_mul_eq_sum] at hm
  have h1 := MvPolynomial.support_sum hm
  obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp h1
  have h3 := MvPolynomial.support_sum h2
  obtain ⟨b, hb, h4⟩ := Finset.mem_biUnion.mp h3
  have h5 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4)
  rw [h5, Finsupp.add_apply]
  exact Nat.add_le_add (hp a ha) (hq b hb)
private lemma coeff_natAbs_le_l1Norm (p : MvPolynomial (Fin 3) ℤ) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.coeff m p).natAbs ≤ l1Norm p := by
  unfold l1Norm
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun x => (MvPolynomial.coeff x p).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  · simp [MvPolynomial.notMem_support_iff.mp hm]
private structure BPoly where
  p : MvPolynomial (Fin 3) ℤ
  l1 : ℕ
  dt : ℕ
  dh : ℕ
  da : ℕ
  hl1 : l1Norm p ≤ l1
  hdt : ∀ m ∈ p.support, m 0 ≤ dt
  hdh : ∀ m ∈ p.support, m 1 ≤ dh
  hda : ∀ m ∈ p.support, m 2 ≤ da
private noncomputable def BPoly.const (c : ℤ) : BPoly where
  p := MvPolynomial.C c
  l1 := c.natAbs
  dt := 0
  dh := 0
  da := 0
  hl1 := l1Norm_C c
  hdt := by
    intro m hm; rw [MvPolynomial.C_apply] at hm
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  hdh := by
    intro m hm; rw [MvPolynomial.C_apply] at hm
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  hda := by
    intro m hm; rw [MvPolynomial.C_apply] at hm
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
private noncomputable def BPoly.var (i : Fin 3) (dt dh da : ℕ)
    (h0 : i = 0 → 1 ≤ dt) (h1 : i = 1 → 1 ≤ dh) (h2 : i = 2 → 1 ≤ da) : BPoly where
  p := MvPolynomial.X i
  l1 := 1
  dt := dt
  dh := dh
  da := da
  hl1 := l1Norm_X i
  hdt := by
    intro m hm
    rw [MvPolynomial.X] at hm
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst this
    by_cases h : i = 0
    · subst h; simpa using h0 rfl
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  hdh := by
    intro m hm
    rw [MvPolynomial.X] at hm
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst this
    by_cases h : i = 1
    · subst h; simpa using h1 rfl
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  hda := by
    intro m hm
    rw [MvPolynomial.X] at hm
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst this
    by_cases h : i = 2
    · subst h; simpa using h2 rfl
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
private noncomputable def BPoly.varT : BPoly :=
  BPoly.var 0 1 0 0 (fun _ => le_rfl) (by decide) (by decide)
private noncomputable def BPoly.varH : BPoly :=
  BPoly.var 1 0 1 0 (by decide) (fun _ => le_rfl) (by decide)
private noncomputable def BPoly.varA : BPoly :=
  BPoly.var 2 0 0 1 (by decide) (by decide) (fun _ => le_rfl)
private noncomputable def BPoly.add (x y : BPoly) : BPoly where
  p := x.p + y.p
  l1 := x.l1 + y.l1
  dt := max x.dt y.dt
  dh := max x.dh y.dh
  da := max x.da y.da
  hl1 := (l1Norm_add_le _ _).trans (Nat.add_le_add x.hl1 y.hl1)
  hdt := by
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.hdt m h).trans (le_max_left _ _)
    · exact (y.hdt m h).trans (le_max_right _ _)
  hdh := by
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.hdh m h).trans (le_max_left _ _)
    · exact (y.hdh m h).trans (le_max_right _ _)
  hda := by
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.hda m h).trans (le_max_left _ _)
    · exact (y.hda m h).trans (le_max_right _ _)
private noncomputable def BPoly.sub (x y : BPoly) : BPoly where
  p := x.p - y.p
  l1 := x.l1 + y.l1
  dt := max x.dt y.dt
  dh := max x.dh y.dh
  da := max x.da y.da
  hl1 := (l1Norm_sub_le _ _).trans (Nat.add_le_add x.hl1 y.hl1)
  hdt := by
    intro m hm
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.hdt m h).trans (le_max_left _ _)
    · rw [MvPolynomial.support_neg] at h
      exact (y.hdt m h).trans (le_max_right _ _)
  hdh := by
    intro m hm
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.hdh m h).trans (le_max_left _ _)
    · rw [MvPolynomial.support_neg] at h
      exact (y.hdh m h).trans (le_max_right _ _)
  hda := by
    intro m hm
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.hda m h).trans (le_max_left _ _)
    · rw [MvPolynomial.support_neg] at h
      exact (y.hda m h).trans (le_max_right _ _)
private noncomputable def BPoly.mul (x y : BPoly) : BPoly where
  p := x.p * y.p
  l1 := x.l1 * y.l1
  dt := x.dt + y.dt
  dh := x.dh + y.dh
  da := x.da + y.da
  hl1 := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul x.hl1 y.hl1)
  hdt := support_mul_le x.p y.p 0 x.dt y.dt x.hdt y.hdt
  hdh := support_mul_le x.p y.p 1 x.dh y.dh x.hdh y.hdh
  hda := support_mul_le x.p y.p 2 x.da y.da x.hda y.hda
private noncomputable def BPoly.sq (x : BPoly) : BPoly := BPoly.mul x x
private abbrev Stats := ℕ × ℕ × ℕ × ℕ
private def sConst (c : ℤ) : Stats := (c.natAbs, 0, 0, 0)
private def sVarT : Stats := (1, 1, 0, 0)
private def sVarH : Stats := (1, 0, 1, 0)
private def sVarA : Stats := (1, 0, 0, 1)
private def sAdd (x y : Stats) : Stats :=
  (x.1 + y.1, max x.2.1 y.2.1, max x.2.2.1 y.2.2.1, max x.2.2.2 y.2.2.2)
private def sMul (x y : Stats) : Stats :=
  (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
private def sSq (x : Stats) : Stats := sMul x x
private def BPoly.stats (x : BPoly) : Stats := (x.l1, x.dt, x.dh, x.da)
private lemma BPoly.stats_const (c : ℤ) : (BPoly.const c).stats = sConst c := rfl
private lemma BPoly.stats_varT : BPoly.varT.stats = sVarT := rfl
private lemma BPoly.stats_varH : BPoly.varH.stats = sVarH := rfl
private lemma BPoly.stats_varA : BPoly.varA.stats = sVarA := rfl
private lemma BPoly.stats_add (x y : BPoly) : (x.add y).stats = sAdd x.stats y.stats := rfl
private lemma BPoly.stats_sub (x y : BPoly) : (x.sub y).stats = sAdd x.stats y.stats := rfl
private lemma BPoly.stats_mul (x y : BPoly) : (x.mul y).stats = sMul x.stats y.stats := rfl
private lemma BPoly.stats_sq (x : BPoly) : x.sq.stats = sSq x.stats := rfl
private lemma BPoly.eval_const {R : Type*} [CommRing R] (t h a : R) (c : ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] (BPoly.const c).p = (c : R) := by
  rw [BPoly.const, MvPolynomial.eval₂_C, Int.coe_castRingHom]
private lemma BPoly.eval_varT {R : Type*} [CommRing R] (t h a : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] BPoly.varT.p = t := by
  simp [BPoly.varT, BPoly.var]
private lemma BPoly.eval_varH {R : Type*} [CommRing R] (t h a : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] BPoly.varH.p = h := by
  simp [BPoly.varH, BPoly.var]
private lemma BPoly.eval_varA {R : Type*} [CommRing R] (t h a : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] BPoly.varA.p = a := by
  simp [BPoly.varA, BPoly.var]
private lemma BPoly.eval_add {R : Type*} [CommRing R] (t h a : R) (x y : BPoly) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] (x.add y).p
      = MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] x.p
        + MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] y.p :=
  MvPolynomial.eval₂_add _ _
private lemma BPoly.eval_sub {R : Type*} [CommRing R] (t h a : R) (x y : BPoly) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] (x.sub y).p
      = MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] x.p
        - MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] y.p :=
  MvPolynomial.eval₂_sub _ _ _
private lemma BPoly.eval_mul {R : Type*} [CommRing R] (t h a : R) (x y : BPoly) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] (x.mul y).p
      = MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] x.p
        * MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] y.p :=
  MvPolynomial.eval₂_mul _ _
private lemma BPoly.eval_sq {R : Type*} [CommRing R] (t h a : R) (x : BPoly) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] x.sq.p
      = MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] x.p
        * MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] x.p :=
  MvPolynomial.eval₂_mul _ _
private noncomputable def BPoly.ofList1 : List ℤ → BPoly
  | [] => BPoly.const 0
  | [c] => BPoly.const c
  | c :: cs => BPoly.add (BPoly.const c) (BPoly.mul BPoly.varT (BPoly.ofList1 cs))
private noncomputable def BPoly.ofList2 : List (List ℤ) → BPoly
  | [] => BPoly.const 0
  | [row] => BPoly.ofList1 row
  | row :: rows => BPoly.add (BPoly.ofList1 row) (BPoly.mul BPoly.varH (BPoly.ofList2 rows))
private noncomputable def BPoly.ofList3 : List (List (List ℤ)) → BPoly
  | [] => BPoly.const 0
  | [mat] => BPoly.ofList2 mat
  | mat :: mats => BPoly.add (BPoly.ofList2 mat) (BPoly.mul BPoly.varA (BPoly.ofList3 mats))
private def sList1 : List ℤ → Stats
  | [] => sConst 0
  | [c] => sConst c
  | c :: cs => sAdd (sConst c) (sMul sVarT (sList1 cs))
private def sList2 : List (List ℤ) → Stats
  | [] => sConst 0
  | [row] => sList1 row
  | row :: rows => sAdd (sList1 row) (sMul sVarH (sList2 rows))
private def sList3 : List (List (List ℤ)) → Stats
  | [] => sConst 0
  | [mat] => sList2 mat
  | mat :: mats => sAdd (sList2 mat) (sMul sVarA (sList3 mats))
private lemma BPoly.stats_ofList1 (cs : List ℤ) : (BPoly.ofList1 cs).stats = sList1 cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp [BPoly.ofList1, sList1, BPoly.stats_add, BPoly.stats_const, BPoly.stats_mul,
        BPoly.stats_varT, ih]
private lemma BPoly.stats_ofList2 (rows : List (List ℤ)) : (BPoly.ofList2 rows).stats = sList2 rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases rows with
    | nil => exact BPoly.stats_ofList1 row
    | cons r rs =>
      simp [BPoly.ofList2, sList2, BPoly.stats_add, BPoly.stats_mul, BPoly.stats_varH,
        BPoly.stats_ofList1, ih]
private lemma BPoly.stats_ofList3 (mats : List (List (List ℤ))) :
    (BPoly.ofList3 mats).stats = sList3 mats := by
  induction mats with
  | nil => rfl
  | cons mat mats ih =>
    cases mats with
    | nil => exact BPoly.stats_ofList2 mat
    | cons m ms =>
      simp [BPoly.ofList3, sList3, BPoly.stats_add, BPoly.stats_mul, BPoly.stats_varA,
        BPoly.stats_ofList2, ih]
private lemma BPoly.eval_ofList1 {R : Type*} [CommRing R] (t h a : R) (cs : List ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] (BPoly.ofList1 cs).p = eval1 t cs := by
  induction cs with
  | nil => simp [BPoly.ofList1, BPoly.eval_const, eval1]
  | cons c cs ih =>
    cases cs with
    | nil => simp [BPoly.ofList1, BPoly.eval_const, eval1]
    | cons d ds =>
      simp [BPoly.ofList1, BPoly.eval_add, BPoly.eval_const, BPoly.eval_mul, BPoly.eval_varT,
        eval1, ih]
private lemma BPoly.eval_ofList2 {R : Type*} [CommRing R] (t h a : R) (rows : List (List ℤ)) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] (BPoly.ofList2 rows).p = eval2 t h rows := by
  induction rows with
  | nil => simp [BPoly.ofList2, BPoly.eval_const, eval2]
  | cons row rows ih =>
    cases rows with
    | nil => simp [BPoly.ofList2, BPoly.eval_ofList1, eval2]
    | cons r rs =>
      simp [BPoly.ofList2, BPoly.eval_add, BPoly.eval_mul, BPoly.eval_varH,
        BPoly.eval_ofList1, eval2, ih]
private lemma BPoly.eval_ofList3 {R : Type*} [CommRing R] (t h a : R) (mats : List (List (List ℤ))) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] (BPoly.ofList3 mats).p = eval3 t h a mats := by
  induction mats with
  | nil => simp [BPoly.ofList3, BPoly.eval_const, eval3]
  | cons mat mats ih =>
    cases mats with
    | nil => simp [BPoly.ofList3, BPoly.eval_ofList2, eval3]
    | cons m ms =>
      simp [BPoly.ofList3, BPoly.eval_add, BPoly.eval_mul, BPoly.eval_varA,
        BPoly.eval_ofList2, eval3, ih]
private lemma kronecker_eq_zero (q : BPoly) (base Dt Dh : ℕ)
    (hbase : q.l1 < base) (hDt : q.dt < Dt) (hDh : q.dh < Dh)
    (heval : MvPolynomial.eval₂ (RingHom.id ℤ)
      ![(base : ℤ), (base : ℤ) ^ Dt, (base : ℤ) ^ (Dt * Dh)] q.p = 0) :
    q.p = 0 := by
  by_contra hne
  have hsupp : q.p.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  let idx (m : Fin 3 →₀ ℕ) : ℕ := m 0 + Dt * (m 1 + Dh * m 2)
  have hidx_inj : Set.InjOn idx q.p.support := by
    intro m1 hm1 m2 hm2 heq
    have h10 : m1 0 < Dt := lt_of_le_of_lt (q.hdt m1 hm1) hDt
    have h20 : m2 0 < Dt := lt_of_le_of_lt (q.hdt m2 hm2) hDt
    have h11 : m1 1 < Dh := lt_of_le_of_lt (q.hdh m1 hm1) hDh
    have h21 : m2 1 < Dh := lt_of_le_of_lt (q.hdh m2 hm2) hDh
    have h0 : m1 0 = m2 0 := by
      have := congr_arg (· % Dt) heq
      simpa [idx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h10, Nat.mod_eq_of_lt h20] using this
    have hd : m1 1 + Dh * m1 2 = m2 1 + Dh * m2 2 := by
      have hDt_pos : 0 < Dt := by omega
      have := congr_arg (· / Dt) heq
      simpa [idx, Nat.add_mul_div_left _ _ hDt_pos, Nat.div_eq_of_lt h10, Nat.div_eq_of_lt h20] using this
    have h1 : m1 1 = m2 1 := by
      have := congr_arg (· % Dh) hd
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h21] using this
    have h2 : m1 2 = m2 2 := by
      have hDh_pos : 0 < Dh := by omega
      have := congr_arg (· / Dh) hd
      simpa [Nat.add_mul_div_left _ _ hDh_pos, Nat.div_eq_of_lt h11, Nat.div_eq_of_lt h21] using this
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hsum : ∑ m ∈ q.p.support, MvPolynomial.coeff m q.p * (base : ℤ) ^ idx m = 0 := by
    rw [← heval, MvPolynomial.eval₂_eq']
    apply Finset.sum_congr rfl
    intro m _
    simp only [RingHom.id_apply, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, idx]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 2; ring
  obtain ⟨m0, hm0, hmin⟩ := Finset.exists_min_image q.p.support idx hsupp
  have hsplit : MvPolynomial.coeff m0 q.p * (base : ℤ) ^ idx m0
      + ∑ m ∈ q.p.support.erase m0, MvPolynomial.coeff m q.p * (base : ℤ) ^ idx m = 0 := by
    have := Finset.add_sum_erase q.p.support (fun m => MvPolynomial.coeff m q.p * (base : ℤ) ^ idx m) hm0
    exact this.trans hsum
  have hdvd_sum : (base : ℤ) ^ (idx m0 + 1) ∣
      ∑ m ∈ q.p.support.erase m0, MvPolynomial.coeff m q.p * (base : ℤ) ^ idx m := by
    apply Finset.dvd_sum
    intro m hm
    have hne_m : m ≠ m0 := (Finset.mem_erase.mp hm).1
    have hmem_m : m ∈ q.p.support := (Finset.mem_erase.mp hm).2
    have hle : idx m0 ≤ idx m := hmin m hmem_m
    have hneq : idx m0 ≠ idx m := fun heq => hne_m (hidx_inj hmem_m hm0 heq.symm)
    have hlt : idx m0 + 1 ≤ idx m := by omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow (base : ℤ) hlt) _
  have hdvd_term : (base : ℤ) ^ (idx m0 + 1) ∣ MvPolynomial.coeff m0 q.p * (base : ℤ) ^ idx m0 := by
    have : MvPolynomial.coeff m0 q.p * (base : ℤ) ^ idx m0
        = -(∑ m ∈ q.p.support.erase m0, MvPolynomial.coeff m q.p * (base : ℤ) ^ idx m) := by
      linarith
    rw [this]; exact dvd_neg.mpr hdvd_sum
  have hbase_pos : (0 : ℤ) < (base : ℤ) := by
    have : 0 < base := by omega
    exact_mod_cast this
  have hdvd_c : (base : ℤ) ∣ MvPolynomial.coeff m0 q.p := by
    rw [pow_succ'] at hdvd_term
    exact (mul_dvd_mul_iff_right (pow_ne_zero (idx m0) (ne_of_gt hbase_pos))).mp hdvd_term
  have hc_ne : MvPolynomial.coeff m0 q.p ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have hc_lt : (MvPolynomial.coeff m0 q.p).natAbs < base :=
    lt_of_le_of_lt ((coeff_natAbs_le_l1Norm q.p m0).trans q.hl1) hbase
  have hdvd_nat : base ∣ (MvPolynomial.coeff m0 q.p).natAbs := Int.natCast_dvd.mp hdvd_c
  have hge : base ≤ (MvPolynomial.coeff m0 q.p).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) hdvd_nat
  omega
private def fNumDAG {α : Type*} (c : ℤ → α) (add sub mul : α → α → α) (t h a : α) : α :=
  let sq (x : α) : α := mul x x
  let tm1 := sub t (c 1)
  let omt2 := sub (c 1) (sq t)
  let omt2_sq := sq omt2
  let mNum := sub (add (sq t) (mul (c 2) t)) (c 1)
  let nNum := mNum
  let uP := add (mul omt2 (add (sq h) (c 1))) (mul (mul (c 2) mNum) h)
  let bNum := mul (mul (c 4) t) (sub (add (sq t) t) (c 1))
  let ellN := add (mul h (add (mul omt2_sq (sq a)) bNum))
    (mul (mul omt2_sq a) (sub (c 1) (sq h)))
  let dEll := mul (mul omt2 a) uP
  let eN := mul h (add ellN dEll)
  let fN := sub (sub (add (mul omt2_sq (sq a)) bNum)
    (mul (mul (mul (c 2) omt2) mNum) a)) (mul (mul (mul (c 2) omt2_sq) a) h)
  let sN := add (mul t (add eN fN)) (mul nNum ellN)
  let pN := sub (sq nNum) (mul (c 4) (sq t))
  let bfSN := add (mul bNum uP) (mul omt2 fN)
  let bfPN := mul bNum fN
  let r0N := add (mul t bfSN) (mul omt2 sN)
  let r1N := add (add (mul (mul (mul (c 4) (sq t)) bfPN) uP)
    (mul (mul (mul (c 4) t) bfSN) sN))
    (mul (mul (mul (mul pN omt2) omt2_sq) (sq a)) (sq uP))
  let r2N := add (mul (mul (mul (c 4) t) bfPN) sN)
    (mul (mul (mul (mul bfSN pN) omt2_sq) (sq a)) uP)
  let r3N := mul bfPN pN
  let aeSN := add (mul a dEll) eN
  let aePN := mul a eN
  let zN := mul t (sub (add
      (mul (mul (add (mul omt2 (add (mul t (sq h)) (c 1))) (mul (mul (c 2) mNum) h)) omt2_sq) (sq a))
      (mul (mul (mul (mul (mul (c 2) tm1) h) (add (mul mNum h) omt2)) omt2_sq) a))
      (mul (add (mul omt2 (add (sq h) t)) (mul (mul (mul (c 2) mNum) t) h)) bNum))
  let qN := sub (sq (sub zN (mul (mul aeSN tm1) omt2)))
    (mul (mul (mul (mul (mul (mul (c 4) aePN) (sq tm1)) omt2_sq) omt2) a) uP)
  let gN := sub (add
      (mul (sub (mul r0N tm1) (mul (mul (mul aeSN t) tm1) omt2))
        (sub (sub (mul (mul (c 2) zN) t) (mul (mul (mul aeSN t) tm1) omt2)) (mul r0N tm1)))
      (mul (mul r1N (sq tm1)) omt2))
    (mul (mul (mul (mul (mul (mul (mul (c 4) (sq t)) (sq tm1)) omt2_sq) omt2) a) uP) aePN)
  let t1 := mul (mul (mul (mul (mul (mul (mul (mul (c 64) (sq t)) (sq (sq tm1))) (sq omt2_sq))
    omt2) (sq a)) (sq uP)) (sq zN))
    (add (mul (mul (mul (mul (mul (c 4) (sq t)) omt2_sq) omt2) (sq a)) (sq uP)) r1N)
  let t2 := mul (mul (mul (mul (mul (mul (mul (mul (c (-32)) t) (sq tm1)) (sq omt2_sq))
    (sq a)) (sq uP)) zN) (add (mul zN t) (mul r0N tm1))) gN
  let t3 := mul (mul (mul (mul (mul (mul (mul (mul (mul (mul (c 64) (sq t)) (sq (sq tm1))) tm1)
    (sq omt2_sq)) omt2_sq) (sq a)) (sq uP)) uP) r2N) zN
  let t4 := mul qN (sub (sub (sq gN)
      (mul (mul (mul (mul (mul (mul (mul (c 16) (sq t)) (sq tm1)) tm1) omt2_sq) uP) r2N) zN))
      (mul (mul (mul (mul (mul (mul (mul (mul (c 16) (sq t)) (sq (sq tm1))) (sq omt2_sq))
        omt2) (sq a)) (sq uP)) uP) r3N))
  let t5 := mul (mul (mul (mul (mul (mul (c 4) (sq t)) (sq tm1)) omt2) uP) r3N) (sq qN)
  add (add (add (add t1 t2) t3) t4) t5
private def fNumEval {R : Type*} [CommRing R] (t h a : R) : R :=
  fNumDAG (fun n : ℤ => (n : R)) (· + ·) (· - ·) (· * ·) t h a
private noncomputable def fNumBP : BPoly :=
  fNumDAG BPoly.const BPoly.add BPoly.sub BPoly.mul BPoly.varT BPoly.varH BPoly.varA
private def fNumStats : Stats :=
  fNumDAG sConst sAdd sAdd sMul sVarT sVarH sVarA
private noncomputable def rNumBP : BPoly :=
  let omt2 := BPoly.sub (BPoly.const 1) (BPoly.sq BPoly.varT)
  BPoly.sq (BPoly.mul omt2 (BPoly.ofList3 extraRootGrid))
private def rNumStats : Stats :=
  let omt2 := sAdd (sConst 1) (sSq sVarT)
  sSq (sMul omt2 (sList3 extraRootGrid))
private noncomputable def diffBP : BPoly := BPoly.sub fNumBP rNumBP
private def diffStats : Stats := sAdd fNumStats rNumStats
private lemma eval_fNumBP {R : Type*} [CommRing R] (t h a : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] fNumBP.p = fNumEval t h a := by
  dsimp only [fNumBP, fNumEval, fNumDAG]
  simp only [BPoly.eval_add, BPoly.eval_sub, BPoly.eval_mul, BPoly.eval_const,
    BPoly.eval_varT, BPoly.eval_varH, BPoly.eval_varA]
private lemma stats_fNumBP : fNumBP.stats = fNumStats := by
  dsimp only [fNumBP, fNumStats, fNumDAG]
  simp only [BPoly.stats_add, BPoly.stats_sub, BPoly.stats_mul, BPoly.stats_const,
    BPoly.stats_varT, BPoly.stats_varH, BPoly.stats_varA]
private lemma eval_rNumBP {R : Type*} [CommRing R] (t h a : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a] rNumBP.p
      = ((1 - t * t) * eval3 t h a extraRootGrid) * ((1 - t * t) * eval3 t h a extraRootGrid) := by
  dsimp only [rNumBP]
  simp only [BPoly.eval_sq, BPoly.eval_mul, BPoly.eval_sub, BPoly.eval_const,
    BPoly.eval_varT, BPoly.eval_ofList3, Int.cast_one]
private lemma stats_rNumBP : rNumBP.stats = rNumStats := by
  dsimp only [rNumBP, rNumStats]
  simp only [BPoly.stats_sq, BPoly.stats_mul, BPoly.stats_sub, BPoly.stats_const,
    BPoly.stats_varT, BPoly.stats_ofList3]
private lemma stats_diffBP : diffBP.stats = diffStats := by
  dsimp only [diffBP, diffStats]
  rw [BPoly.stats_sub, stats_fNumBP, stats_rNumBP]
private def checkExtraRootKronecker : Bool :=
  let t : ℤ := (Nat.shiftLeft 1 64 : ℤ)
  let h : ℤ := (Nat.shiftLeft 1 (64 * 53) : ℤ)
  let a : ℤ := (Nat.shiftLeft 1 (64 * 53 * 19) : ℤ)
  let omt2 := 1 - t * t
  let r := omt2 * eval3 t h a extraRootGrid
  fNumEval t h a == r * r
private theorem checkExtraRootKronecker_ok : checkExtraRootKronecker = true := by decide
private lemma sList1_eq_foldl (xs : List ℤ) :
    sList1 xs = (xs.foldr (fun c acc => c.natAbs + acc) 0, xs.length - 1, 0, 0) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [sList1, sConst]
    | cons d ds =>
      change sAdd (sConst c) (sMul sVarT (sList1 (d :: ds))) = _
      rw [ih]
      simp only [sAdd, sConst, sMul, sVarT, List.foldr_cons, List.length_cons,
        Nat.add_sub_cancel, zero_add, one_mul, Nat.max_eq_right (Nat.zero_le _)]
      exact Prod.ext rfl (Prod.ext (Nat.add_comm 1 ds.length) (Prod.ext rfl rfl))
private lemma sList3_bound_ok :
    (let s := sList3 extraRootGrid
     s.1 = 9775588 ∧ s.2.1 = 24 ∧ s.2.2.1 = 6 ∧ s.2.2.2 = 6) := by
  simp only [extraRootGrid, sList3, sList2, sList1_eq_foldl, sAdd, sMul, sVarH, sVarA,
    List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
  decide
private lemma extraRootGrid_stats_ok : sList3 extraRootGrid = (9775588, 24, 6, 6) := by
  rcases sList3_bound_ok with ⟨h1, h2, h3, h4⟩
  cases hst : sList3 extraRootGrid with
  | mk a b =>
    rcases b with ⟨c, d, e⟩
    rw [hst] at h1 h2 h3 h4
    dsimp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl
private lemma shiftLeft_one_eq_two_pow (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  simp [Nat.shiftLeft_eq]
private theorem diffStats_bounds :
    diffStats.1 < 2 ^ 64 ∧ diffStats.2.1 < 53 ∧ diffStats.2.2.1 < 19 := by
  have hr : rNumStats = (382248482982976, 52, 12, 12) := by
    dsimp only [rNumStats]
    rw [extraRootGrid_stats_ok]
    decide
  have hf : fNumStats = (11036968638115479552, 52, 18, 12) := by decide
  rw [show diffStats = sAdd fNumStats rNumStats from rfl, hf, hr]
  decide
private theorem extra_root_poly_id {R : Type*} [CommRing R] (t h a : R) :
    fNumEval t h a
      = ((1 - t * t) * eval3 t h a extraRootGrid) * ((1 - t * t) * eval3 t h a extraRootGrid) := by
  have hb : diffBP.l1 < 2 ^ 64 ∧ diffBP.dt < 53 ∧ diffBP.dh < 19 := by
    have hst := stats_diffBP
    have h1 : diffBP.l1 = diffStats.1 := congr_arg Prod.fst hst
    have h2 : diffBP.dt = diffStats.2.1 := congr_arg (fun s => s.2.1) hst
    have h3 : diffBP.dh = diffStats.2.2.1 := congr_arg (fun s => s.2.2.1) hst
    rw [h1, h2, h3]; exact diffStats_bounds
  have hev : MvPolynomial.eval₂ (RingHom.id ℤ)
      ![((2 ^ 64 : ℕ) : ℤ), ((2 ^ 64 : ℕ) : ℤ) ^ 53, ((2 ^ 64 : ℕ) : ℤ) ^ (53 * 19)]
      diffBP.p = 0 := by
    have ht : ((2 ^ 64 : ℕ) : ℤ) = (Nat.shiftLeft 1 64 : ℤ) := by
      rw [shiftLeft_one_eq_two_pow]
    have hh : (Nat.shiftLeft 1 64 : ℤ) ^ 53 = (Nat.shiftLeft 1 (64 * 53) : ℤ) := by
      rw [← ht, shiftLeft_one_eq_two_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    have ha : (Nat.shiftLeft 1 64 : ℤ) ^ (53 * 19) = (Nat.shiftLeft 1 (64 * 53 * 19) : ℤ) := by
      rw [← ht, shiftLeft_one_eq_two_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_assoc]
    have hch : fNumEval (Nat.shiftLeft 1 64 : ℤ) (Nat.shiftLeft 1 (64 * 53) : ℤ)
        (Nat.shiftLeft 1 (64 * 53 * 19) : ℤ)
        = ((1 - (Nat.shiftLeft 1 64 : ℤ) * (Nat.shiftLeft 1 64 : ℤ))
            * eval3 (Nat.shiftLeft 1 64 : ℤ) (Nat.shiftLeft 1 (64 * 53) : ℤ)
                (Nat.shiftLeft 1 (64 * 53 * 19) : ℤ) extraRootGrid)
          * ((1 - (Nat.shiftLeft 1 64 : ℤ) * (Nat.shiftLeft 1 64 : ℤ))
            * eval3 (Nat.shiftLeft 1 64 : ℤ) (Nat.shiftLeft 1 (64 * 53) : ℤ)
                (Nat.shiftLeft 1 (64 * 53 * 19) : ℤ) extraRootGrid) :=
      beq_iff_eq.mp checkExtraRootKronecker_ok
    have hid : (RingHom.id ℤ) = Int.castRingHom ℤ := by ext; simp
    rw [hid, ht, hh, ha, show diffBP.p = fNumBP.p - rNumBP.p from rfl, MvPolynomial.eval₂_sub,
      eval_fNumBP, eval_rNumBP, hch, sub_self]
  have hz : diffBP.p = 0 := kronecker_eq_zero diffBP (2 ^ 64) 53 19 hb.1 hb.2.1 hb.2.2 hev
  have hsub : fNumBP.p = rNumBP.p := sub_eq_zero.mp hz
  have := congr_arg (MvPolynomial.eval₂ (Int.castRingHom R) ![t, h, a]) hsub
  rwa [eval_fNumBP, eval_rNumBP] at this
end Kronecker
section Identities
variable {K : Type*} [Field K]
private lemma four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have : (4 : K) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h2 h2
private lemma eight_ne_zero (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  have : (8 : K) = 4 * 2 := by norm_num
  rw [this]; exact mul_ne_zero (four_ne_zero h2) h2
private lemma six_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (6 : K) ≠ 0 := by
  have : (6 : K) = 2 * 3 := by norm_num
  rw [this]; exact mul_ne_zero h2 h3
theorem psi_on_curve (h2 : (2 : K) ≠ 0) {C z w : K} (hz : z ≠ 0)
    (hw : w ^ 2 = z * (z ^ 2 + (4 - 2 * C) * z + C ^ 2)) :
    let (p, v) := psi C z w
    v ^ 2 = p * (p + 1) * (p + C) := by
  dsimp [psi]
  have h2z : 2 * z ≠ 0 := mul_ne_zero h2 hz
  have h8 : (8 : K) ≠ 0 := eight_ne_zero h2
  have h4 := four_ne_zero h2
  field_simp [hz, h2z, h8, h4]
  rw [hw]
  ring
theorem chord_abscissa {C x u slope b : K} (k : K)
    (hx : (slope * x + b) ^ 2 = x * (x + 1) * (x + C))
    (hu : (slope * u + b) ^ 2 = u * (u + 1) * (u + C))
    (hxu : x ≠ u) (hk : k = 0 ∨ k = 1 ∨ k = C) :
    (b - slope * k) ^ 2 = (x + k) * (u + k) * (abscissa C x u slope + k) := by
  dsimp [abscissa]
  set v := slope ^ 2 - (1 + C) - x - u
  have hsub : slope ^ 2 * (x + u) + 2 * slope * b = x ^ 2 + x * u + u ^ 2 + (1 + C) * (x + u) + C := by
    have hfac : (x - u) * (slope ^ 2 * (x + u) + 2 * slope * b
        - (x ^ 2 + x * u + u ^ 2 + (1 + C) * (x + u) + C)) = 0 := by
      linear_combination hx - hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hxu))
  have hb2 : b ^ 2 = x * u * v := by
    dsimp only [v]
    linear_combination hx - x * hsub
  have hpoly (z : K) : z * (z + 1) * (z + C) - (slope * z + b) ^ 2 = (z - x) * (z - u) * (z - v) := by
    dsimp only [v]
    linear_combination -hb2 - z * hsub
  rcases hk with rfl | rfl | hkC
  · have h := hpoly 0
    have : (b - slope * 0) ^ 2 - (x + 0) * (u + 0) * (v + 0) = 0 := by linear_combination -h
    exact sub_eq_zero.mp this
  · have h := hpoly (-1)
    have : (b - slope * 1) ^ 2 - (x + 1) * (u + 1) * (v + 1) = 0 := by linear_combination -h
    exact sub_eq_zero.mp this
  · rw [hkC]
    have h := hpoly (-C)
    have : (b - slope * C) ^ 2 - (x + C) * (u + C) * (v + C) = 0 := by linear_combination -h
    exact sub_eq_zero.mp this
theorem tangent_abscissa (h2 : (2 : K) ≠ 0) {C x y : K} (k : K)
    (hy : y ^ 2 = x * (x + 1) * (x + C)) (hy0 : y ≠ 0)
    (hk : k = 0 ∨ k = 1 ∨ k = C) :
    let tangent := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
    let X := abscissa C x x tangent
    (y - tangent * (x + k)) ^ 2 = (x + k) ^ 2 * (X + k) := by
  dsimp [abscissa]
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy0
  set t := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
  have ht : 2 * y * t = 3 * x ^ 2 + 2 * (1 + C) * x + C := by dsimp only [t]; field_simp [h2y]
  have hkey : (y - t * (x + k)) ^ 2 - (x + k) ^ 2 * (t ^ 2 - (1 + C) - x - x + k)
      = x * (x + 1) * (x + C) - (3 * x ^ 2 + 2 * (1 + C) * x + C) * (x + k)
        + (x + k) ^ 2 * (1 + C + 2 * x - k) := by
    linear_combination hy - (x + k) * ht
  apply sub_eq_zero.mp
  rw [hkey]
  rcases hk with rfl | rfl | hkC
  · ring
  · ring
  · rw [hkC]; ring
theorem add_on_curve {C x1 y1 x2 y2 : K}
    (h1 : y1 ^ 2 = x1 * (x1 + 1) * (x1 + C))
    (h2 : y2 ^ 2 = x2 * (x2 + 1) * (x2 + C))
    (hne : x1 ≠ x2) :
    let slope := (y2 - y1) / (x2 - x1)
    let x3 := abscissa C x1 x2 slope
    let y3 := slope * (x1 - x3) - y1
    y3 ^ 2 = x3 * (x3 + 1) * (x3 + C) := by
  dsimp [abscissa]
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  set s := (y2 - y1) / (x2 - x1)
  set b := y1 - s * x1
  set x3 := s ^ 2 - (1 + C) - x1 - x2
  have hx1 : (s * x1 + b) ^ 2 = x1 * (x1 + 1) * (x1 + C) := by
    have : s * x1 + b = y1 := by dsimp only [b]; ring
    rwa [this]
  have hx2 : (s * x2 + b) ^ 2 = x2 * (x2 + 1) * (x2 + C) := by
    have : s * x2 + b = y2 := by dsimp only [s, b]; field_simp [hdx]; ring
    rwa [this]
  have hsub : s ^ 2 * (x1 + x2) + 2 * s * b = x1 ^ 2 + x1 * x2 + x2 ^ 2 + (1 + C) * (x1 + x2) + C := by
    have hfac : (x1 - x2) * (s ^ 2 * (x1 + x2) + 2 * s * b
        - (x1 ^ 2 + x1 * x2 + x2 ^ 2 + (1 + C) * (x1 + x2) + C)) = 0 := by
      linear_combination hx1 - hx2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
  have hb2 : b ^ 2 = x1 * x2 * x3 := by dsimp only [x3]; linear_combination hx1 - x1 * hsub
  have hpoly : x3 * (x3 + 1) * (x3 + C) - (s * x3 + b) ^ 2 = 0 := by
    dsimp only [x3]
    linear_combination -hb2 - x3 * hsub
  have hy3 : s * (x1 - x3) - y1 = -(s * x3 + b) := by dsimp only [b]; ring
  rw [hy3, neg_sq]; exact sub_eq_zero.mp (by linear_combination -hpoly)
theorem double_on_curve (h2 : (2 : K) ≠ 0) {C x y : K}
    (hy : y ^ 2 = x * (x + 1) * (x + C)) (hy0 : y ≠ 0) :
    let tangent := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
    let X := abscissa C x x tangent
    let Y := tangent * (x - X) - y
    Y ^ 2 = X * (X + 1) * (X + C) := by
  dsimp [abscissa]
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy0
  set t := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
  set X := t ^ 2 - (1 + C) - x - x
  have ht : 2 * y * t = 3 * x ^ 2 + 2 * (1 + C) * x + C := by dsimp only [t]; field_simp [h2y]
  have hkey : (t * (x - X) - y) ^ 2 - X * (X + 1) * (X + C)
      = -(X - x) ^ 2 * (X - (t ^ 2 - (1 + C) - x - x)) := by
    linear_combination hy - (x - X) * ht
  apply sub_eq_zero.mp
  rw [hkey]
  dsimp only [X]; ring
theorem fiber_H_on_curve (t : K) (h1t : 1 - t ^ 2 ≠ 0) (ht : t ≠ 0) (h2 : (2 : K) ≠ 0) :
    let (m, n, C) := parameters t
    let N := n ^ 2 - 1
    (m * n * N) ^ 2 = N * (N + 1) * (N + C) := by
  dsimp [parameters]
  have h2t : 2 * t ≠ 0 := mul_ne_zero h2 ht
  have h1m : 1 + (2 * t / (1 - t ^ 2) - 1) ≠ 0 := by
    have : 1 + (2 * t / (1 - t ^ 2) - 1) = 2 * t / (1 - t ^ 2) := by ring
    rw [this]; exact div_ne_zero h2t h1t
  field_simp [h1t, h2t, h1m]
  ring
theorem mark_identities (m ell e f : K) (hf : e * f = ell ^ 2 - 1) :
    let u := e + f + 2 * m * ell
    (u - e - f) ^ 2 = 4 * (1 + (m ^ 2 - 1)) * (1 + e * f) ∧
    1 + e * u + e ^ 2 * (m ^ 2 - 1) = (e * m + ell) ^ 2 ∧
    1 + f * u + f ^ 2 * (m ^ 2 - 1) = (f * m + ell) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * m ^ 2) * hf
  · linear_combination hf
  · linear_combination hf
theorem cross_identity (m ell e f : K) (h1m : 1 + m ≠ 0) (hf : e * f = ell ^ 2 - 1) :
    let n := m / (1 + m)
    let L := m ^ 2 - 1
    let N := n ^ 2 - 1
    let u := e + f + 2 * m * ell
    let v := e + f + 2 * n * ell
    1 + u * v + L * (v ^ 2 - 2 * N) + N * u ^ 2 + L * N * u * v + (L * N) ^ 2
      = (m * n * (e - f)) ^ 2 := by
  dsimp only
  field_simp [h1m]
  linear_combination (4 * m ^ 4 * (1 + m) ^ 2) * hf
theorem derivative_sq (a b c d h : K) :
    let (s, p, _, q, r) := sym5 a b c d h
    let five := (s - r) ^ 2 - 4 * (1 + p + q)
    derivative a b c d h ^ 2 - 4 * (1 - a * b * c * d) ^ 2 * five
      = 16 * ((1 + a * b) * (1 + a * c) * (1 + a * d)
        * (1 + b * c) * (1 + b * d) * (1 + c * d)) := by
  dsimp [sym5, derivative]
  ring
theorem coefficients_on_curve (s : K × K × K × K × K × K) :
    let (A, B, X, Y) := coefficients s
    Y ^ 2 = X ^ 3 + A * X + B := by
  dsimp [coefficients]
  ring
private lemma two_pow_ne_zero (h2 : (2 : K) ≠ 0) (n : ℕ) : (2 : K) ^ n ≠ 0 := pow_ne_zero n h2
private lemma clear_X (h32 : (32 : K) ≠ 0) (n : K) : 32 * (n / 32) = n := mul_div_cancel₀ n h32
private lemma clear_Y (h128 : (128 : K) ≠ 0) (n : K) : 128 * (n / 128) = n := mul_div_cancel₀ n h128
private lemma clear_4 (h4 : (4 : K) ≠ 0) (n : K) : 4 * (n / 4) = n := mul_div_cancel₀ n h4
private lemma clear_2 (h2 : (2 : K) ≠ 0) (n : K) : 2 * (n / 2) = n := mul_div_cancel₀ n h2
private lemma scale_A_4096 (X Y H m A : K)
    (hA : 4 * A = m ^ 4 - 6 * X * m ^ 2 + 8 * Y * m - 3 * X ^ 2 - H) :
    4096 * A = 64 * (2 * m) ^ 4 - 48 * (32 * X) * (2 * m) ^ 2
      + 32 * (128 * Y) * (2 * m) - 3 * (32 * X) ^ 2 - 256 * (4 * H) := by
  linear_combination 1024 * hA
private lemma scale_B_262144 (X Y A B : K) (hB : B = Y ^ 2 - X * (X ^ 2 + A)) :
    262144 * B = 16 * (128 * Y) ^ 2 - 8 * (32 * X) ^ 3 - 2 * (32 * X) * (4096 * A) := by
  linear_combination 262144 * hB
private lemma scale_I_4096 (c0 c1 c2 c3 c4 : K) :
    4096 * (-27 * (12 * c4 * c0 - 3 * c3 * c1 + c2 * c2))
      = -27 * (48 * (16 * c4) * (64 * c0) - 24 * (16 * c3) * (32 * c1) + (64 * c2) ^ 2) := by
  ring
private lemma scale_J_262144 (c0 c1 c2 c3 c4 : K) :
    262144 * (-27 * (72 * c4 * c2 * c0 + 9 * c3 * c2 * c1
        - 27 * c4 * c1 * c1 - 27 * c3 * c3 * c0 - 2 * c2 ^ 3))
      = -27 * (288 * (16 * c4) * (64 * c2) * (64 * c0)
        + 72 * (16 * c3) * (64 * c2) * (32 * c1)
        - 432 * (16 * c4) * (32 * c1) ^ 2
        - 432 * (16 * c3) ^ 2 * (64 * c0)
        - 2 * (64 * c2) ^ 3) := by
  ring
private lemma quartic_invariants_I_poly (a b s j v p : K) :
    let Q0 := a ^ 2 - 4 * b
    let Q1 := -a
    let G0 := -(s ^ 2 - a ^ 2) + 4 * j - 4 * b
    let G1 := s - a
    let C0 := Q0 * (G0 ^ 2 - 64 * p) + 16 * p * Q0 ^ 2
    let C1 := 128 * v - 16 * s * G0 + 2 * Q0 * (G0 * G1 - 16 * v)
      + Q1 * (G0 ^ 2 - 64 * p) + 32 * p * Q0 * Q1
    let C2 := 256 * (1 + j) - 32 * (G0 + 2 * s * G1) + 4 * Q0 * G1 ^ 2
      + 8 * Q1 * (G0 * G1 - 16 * v) + (G0 ^ 2 - 64 * p) + 64 * p * Q1 ^ 2 + 32 * p * Q0
    let C3 := -16 * G1 + 2 * Q1 * G1 ^ 2 + (G0 * G1 - 16 * v) + 16 * p * Q1
    let C4 := G1 ^ 2 + 4 * p
    let s1 := a + s
    let s2 := b + a * s + j
    let s3 := b * s + a * j + v
    let s4 := b * j + a * v + p
    let s5 := b * v + a * p
    let s6 := b * p
    let u := s1 * s1 - 4 * s2
    let X := 3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256)
    let Y := 27 * (-3 * s1 * u * u + 16 * s1 ^ 3 - 32 * u * s3 - 128 * s1 * s2
      - 64 * s1 * s4 + 256 * s1 + 512 * s3 + 256 * s5)
    let r := s1 * u + 8 * s3
    let H := 81 * (r * r + 8 * s5 * r - u * u * s6 + 64 * s6 * (s4 + s6))
    let m := -3 * s1
    let A := 64 * m ^ 4 - 48 * X * m ^ 2 + 32 * Y * m - 3 * X ^ 2 - 256 * H
    (-27 * (48 * C4 * C0 - 24 * C3 * C1 + C2 ^ 2)) = A := by
  dsimp only
  ring
private lemma poly_eq_zero_of_eval_4 {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]
    (P : Polynomial R) (hd : P.natDegree ≤ 3)
    (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) (h2 : P.eval 2 = 0) (h3 : P.eval 3 = 0) :
    P = 0 := by
  by_contra hne
  have hsub : ({(0 : R), 1, 2, 3} : Finset R) ⊆ P.roots.toFinset := by
    intro x hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({(0 : R), 1, 2, 3} : Finset R).card = 4 := by
    have h01 : (0 : R) ≠ 1 := by norm_num
    have h02 : (0 : R) ≠ 2 := by norm_num
    have h03 : (0 : R) ≠ 3 := by norm_num
    have h12 : (1 : R) ≠ 2 := by norm_num
    have h13 : (1 : R) ≠ 3 := by norm_num
    have h23 : (2 : R) ≠ 3 := by norm_num
    simp [h01, h02, h03, h12, h13]
  have hle : ({(0 : R), 1, 2, 3} : Finset R).card ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans P.card_roots')
  omega
private structure DegPoly (R : Type*) [CommRing R] where
  p : Polynomial R
  d : ℕ
  hd : p.natDegree ≤ d
private noncomputable def DegPoly.const {R : Type*} [CommRing R] (r : R) : DegPoly R :=
  ⟨Polynomial.C r, 0, by simp⟩
private noncomputable def DegPoly.var {R : Type*} [CommRing R] : DegPoly R :=
  ⟨Polynomial.X, 1, Polynomial.natDegree_X_le⟩
private noncomputable def DegPoly.add {R : Type*} [CommRing R] (x y : DegPoly R) : DegPoly R :=
  ⟨x.p + y.p, max x.d y.d,
    (Polynomial.natDegree_add_le _ _).trans (max_le_max x.hd y.hd)⟩
private noncomputable def DegPoly.sub {R : Type*} [CommRing R] (x y : DegPoly R) : DegPoly R :=
  ⟨x.p - y.p, max x.d y.d,
    (Polynomial.natDegree_sub_le _ _).trans (max_le_max x.hd y.hd)⟩
private noncomputable def DegPoly.mul {R : Type*} [CommRing R] (x y : DegPoly R) : DegPoly R :=
  ⟨x.p * y.p, x.d + y.d,
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add x.hd y.hd)⟩
private def qiJ_DAG {α : Type*} (c : ℤ → α) (add sub mul : α → α → α)
    (a b s j v p : α) : α :=
  let sq (x : α) : α := mul x x
  let Q0 := sub (sq a) (mul (c 4) b)
  let Q1 := sub (c 0) a
  let G0 := sub (add (sub (c 0) (sub (sq s) (sq a))) (mul (c 4) j)) (mul (c 4) b)
  let G1 := sub s a
  let C0 := add (mul Q0 (sub (sq G0) (mul (c 64) p))) (mul (mul (c 16) p) (sq Q0))
  let C1 := add (add (add (sub (mul (c 128) v) (mul (mul (c 16) s) G0))
      (mul (mul (c 2) Q0) (sub (mul G0 G1) (mul (c 16) v))))
      (mul Q1 (sub (sq G0) (mul (c 64) p))))
      (mul (mul (mul (c 32) p) Q0) Q1)
  let C2 := add (add (add (add (add (add (mul (c 256) (add (c 1) j))
      (sub (c 0) (mul (c 32) (add G0 (mul (mul (c 2) s) G1)))))
      (mul (mul (c 4) Q0) (sq G1)))
      (mul (mul (c 8) Q1) (sub (mul G0 G1) (mul (c 16) v))))
      (sub (sq G0) (mul (c 64) p)))
      (mul (mul (c 64) p) (sq Q1)))
      (mul (mul (c 32) p) Q0)
  let C3 := add (add (add (mul (c (-16)) G1) (mul (mul (c 2) Q1) (sq G1)))
      (sub (mul G0 G1) (mul (c 16) v))) (mul (mul (c 16) p) Q1)
  let C4 := add (sq G1) (mul (c 4) p)
  let s1 := add a s
  let s2 := add (add b (mul a s)) j
  let s3 := add (add (mul b s) (mul a j)) v
  let s4 := add (add (mul b j) (mul a v)) p
  let s5 := add (mul b v) (mul a p)
  let s6 := mul b p
  let u := sub (sq s1) (mul (c 4) s2)
  let X := mul (c 3) (add (add (add (add (add (sub (c 0) (sq u)) (mul (c 56) (sq s1)))
      (mul (c (-128)) s2)) (mul (c 64) s4)) (mul (c 128) s6)) (c (-256)))
  let Y := mul (c 27) (add (add (add (add (add (add (add
      (mul (c (-3)) (mul s1 (sq u)))
      (mul (c 16) (mul s1 (sq s1))))
      (mul (c (-32)) (mul u s3)))
      (mul (c (-128)) (mul s1 s2)))
      (mul (c (-64)) (mul s1 s4)))
      (mul (c 256) s1))
      (mul (c 512) s3))
      (mul (c 256) s5))
  let r := add (mul s1 u) (mul (c 8) s3)
  let H := mul (c 81) (add (add (add (sq r) (mul (c 8) (mul s5 r)))
      (sub (c 0) (mul (sq u) s6))) (mul (c 64) (mul s6 (add s4 s6))))
  let m := mul (c (-3)) s1
  let A := sub (add (sub (mul (c 64) (sq (sq m))) (mul (mul (c 48) X) (sq m)))
      (mul (mul (c 32) Y) m)) (add (mul (c 3) (sq X)) (mul (c 256) H))
  let JL := mul (c (-27)) (add (add (add (add
      (mul (c 288) (mul C4 (mul C2 C0)))
      (mul (c 72) (mul C3 (mul C2 C1))))
      (mul (c (-432)) (mul C4 (sq C1))))
      (mul (c (-432)) (mul (sq C3) C0)))
      (mul (c (-2)) (mul C2 (sq C2))))
  let JR := sub (sub (mul (c 16) (sq Y)) (mul (c 8) (mul X (sq X)))) (mul (c 2) (mul X A))
  sub JL JR
private lemma qiJ_DAG_hom {α β : Type*} (f : α → β)
    (c1 : ℤ → α) (a1 s1 m1 : α → α → α)
    (c2 : ℤ → β) (a2 s2 m2 : β → β → β)
    (hc : ∀ n, f (c1 n) = c2 n)
    (ha : ∀ x y, f (a1 x y) = a2 (f x) (f y))
    (hs : ∀ x y, f (s1 x y) = s2 (f x) (f y))
    (hm : ∀ x y, f (m1 x y) = m2 (f x) (f y))
    (a b s j v p : α) :
    f (qiJ_DAG c1 a1 s1 m1 a b s j v p)
      = qiJ_DAG c2 a2 s2 m2 (f a) (f b) (f s) (f j) (f v) (f p) := by
  dsimp only [qiJ_DAG]
  simp only [hc, ha, hs, hm]
private abbrev St4 := ℕ × ℕ × ℕ × ℕ × ℕ
private def st4C (n : ℤ) : St4 := (n.natAbs, 0, 0, 0, 0)
private def st4A (x y : St4) : St4 :=
  (x.1 + y.1, max x.2.1 y.2.1, max x.2.2.1 y.2.2.1, max x.2.2.2.1 y.2.2.2.1, max x.2.2.2.2 y.2.2.2.2)
private def st4M (x y : St4) : St4 :=
  (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2 + y.2.2.2.2)
private noncomputable def l1Norm4 (q : MvPolynomial (Fin 4) ℤ) : ℕ :=
  ∑ m ∈ q.support, (MvPolynomial.coeff m q).natAbs
private lemma l1Norm4_add_le (p q : MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (p + q) ≤ l1Norm4 p + l1Norm4 q := by
  unfold l1Norm4
  calc ∑ m ∈ (p + q).support, (MvPolynomial.coeff m (p + q)).natAbs
      ≤ ∑ m ∈ p.support ∪ q.support, (MvPolynomial.coeff m (p + q)).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ m ∈ p.support ∪ q.support,
          ((MvPolynomial.coeff m p).natAbs + (MvPolynomial.coeff m q).natAbs) :=
        Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _
    _ = (∑ m ∈ p.support ∪ q.support, (MvPolynomial.coeff m p).natAbs)
          + ∑ m ∈ p.support ∪ q.support, (MvPolynomial.coeff m q).natAbs :=
        Finset.sum_add_distrib
    _ = (∑ m ∈ p.support, (MvPolynomial.coeff m p).natAbs)
          + ∑ m ∈ q.support, (MvPolynomial.coeff m q).natAbs := by
        congr 1
        · symm; apply Finset.sum_subset Finset.subset_union_left
          intro m _ hm; simp [MvPolynomial.notMem_support_iff.mp hm]
        · symm; apply Finset.sum_subset Finset.subset_union_right
          intro m _ hm; simp [MvPolynomial.notMem_support_iff.mp hm]
private lemma l1Norm4_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm4_add_le _ _).trans (Nat.add_le_add_left ih _)
private lemma l1Norm4_mon_le (m : Fin 4 →₀ ℕ) (c : ℤ) :
    l1Norm4 (MvPolynomial.monomial m c) ≤ c.natAbs := by
  unfold l1Norm4
  calc ∑ x ∈ (MvPolynomial.monomial m c).support,
          (MvPolynomial.coeff x (MvPolynomial.monomial m c)).natAbs
      ≤ ∑ x ∈ ({m} : Finset (Fin 4 →₀ ℕ)),
          (MvPolynomial.coeff x (MvPolynomial.monomial m c)).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_monomial_subset
    _ = c.natAbs := by simp [MvPolynomial.coeff_monomial]
private lemma mv4_mul_eq_sum (p q : MvPolynomial (Fin 4) ℤ) :
    p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (MvPolynomial.coeff a p * MvPolynomial.coeff b q) := by
  conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  exact MvPolynomial.monomial_mul
private structure BPoly4 where
  p : MvPolynomial (Fin 4) ℤ
  st : St4
  hl1 : l1Norm4 p ≤ st.1
  h0 : ∀ m ∈ p.support, m 0 ≤ st.2.1
  h1 : ∀ m ∈ p.support, m 1 ≤ st.2.2.1
  h2 : ∀ m ∈ p.support, m 2 ≤ st.2.2.2.1
  h3 : ∀ m ∈ p.support, m 3 ≤ st.2.2.2.2
private noncomputable def BPoly4.const (c : ℤ) : BPoly4 where
  p := MvPolynomial.C c
  st := st4C c
  hl1 := by rw [MvPolynomial.C_apply]; exact l1Norm4_mon_le 0 c
  h0 := fun m hm => by rw [MvPolynomial.C_apply] at hm; simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  h1 := fun m hm => by rw [MvPolynomial.C_apply] at hm; simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  h2 := fun m hm => by rw [MvPolynomial.C_apply] at hm; simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  h3 := fun m hm => by rw [MvPolynomial.C_apply] at hm; simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
private noncomputable def BPoly4.var (i : Fin 4) (s : St4) (h1 : s.1 = 1)
    (hi : ∀ j : Fin 4, (if j = i then 1 else 0) ≤
      match j.val with | 0 => s.2.1 | 1 => s.2.2.1 | 2 => s.2.2.2.1 | _ => s.2.2.2.2) : BPoly4 where
  p := MvPolynomial.X i
  st := s
  hl1 := by rw [h1, MvPolynomial.X]; exact l1Norm4_mon_le _ 1
  h0 := fun m hm => by
    rw [MvPolynomial.X] at hm; have hmem := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst hmem
    simpa [Finsupp.single_apply, eq_comm] using hi 0
  h1 := fun m hm => by
    rw [MvPolynomial.X] at hm; have hmem := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst hmem
    simpa [Finsupp.single_apply, eq_comm] using hi 1
  h2 := fun m hm => by
    rw [MvPolynomial.X] at hm; have hmem := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst hmem
    simpa [Finsupp.single_apply, eq_comm] using hi 2
  h3 := fun m hm => by
    rw [MvPolynomial.X] at hm; have hmem := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst hmem
    simpa [Finsupp.single_apply, eq_comm] using hi 3
private noncomputable def BPoly4.add (x y : BPoly4) : BPoly4 where
  p := x.p + y.p
  st := st4A x.st y.st
  hl1 := (l1Norm4_add_le _ _).trans (Nat.add_le_add x.hl1 y.hl1)
  h0 := fun m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h0 m h).trans (le_max_left _ _)
    · exact (y.h0 m h).trans (le_max_right _ _)
  h1 := fun m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h1 m h).trans (le_max_left _ _)
    · exact (y.h1 m h).trans (le_max_right _ _)
  h2 := fun m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h2 m h).trans (le_max_left _ _)
    · exact (y.h2 m h).trans (le_max_right _ _)
  h3 := fun m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h3 m h).trans (le_max_left _ _)
    · exact (y.h3 m h).trans (le_max_right _ _)
private noncomputable def BPoly4.sub (x y : BPoly4) : BPoly4 where
  p := x.p - y.p
  st := st4A x.st y.st
  hl1 := by
    have hneg : l1Norm4 (-y.p) = l1Norm4 y.p := by unfold l1Norm4; simp [MvPolynomial.support_neg]
    rw [sub_eq_add_neg]
    exact (l1Norm4_add_le _ _).trans (by rw [hneg]; exact Nat.add_le_add x.hl1 y.hl1)
  h0 := fun m hm => by
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h0 m h).trans (le_max_left _ _)
    · rw [MvPolynomial.support_neg] at h; exact (y.h0 m h).trans (le_max_right _ _)
  h1 := fun m hm => by
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h1 m h).trans (le_max_left _ _)
    · rw [MvPolynomial.support_neg] at h; exact (y.h1 m h).trans (le_max_right _ _)
  h2 := fun m hm => by
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h2 m h).trans (le_max_left _ _)
    · rw [MvPolynomial.support_neg] at h; exact (y.h2 m h).trans (le_max_right _ _)
  h3 := fun m hm => by
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (x.h3 m h).trans (le_max_left _ _)
    · rw [MvPolynomial.support_neg] at h; exact (y.h3 m h).trans (le_max_right _ _)
private noncomputable def BPoly4.mul (x y : BPoly4) : BPoly4 where
  p := x.p * y.p
  st := st4M x.st y.st
  hl1 := by
    have hmul : l1Norm4 (x.p * y.p) ≤ l1Norm4 x.p * l1Norm4 y.p := by
      rw [mv4_mul_eq_sum]
      calc l1Norm4 (∑ a ∈ x.p.support, ∑ b ∈ y.p.support,
              MvPolynomial.monomial (a + b) (MvPolynomial.coeff a x.p * MvPolynomial.coeff b y.p))
          ≤ ∑ a ∈ x.p.support, l1Norm4 (∑ b ∈ y.p.support,
              MvPolynomial.monomial (a + b) (MvPolynomial.coeff a x.p * MvPolynomial.coeff b y.p)) :=
            l1Norm4_sum_le _ _
        _ ≤ ∑ a ∈ x.p.support, ∑ b ∈ y.p.support,
              l1Norm4 (MvPolynomial.monomial (a + b) (MvPolynomial.coeff a x.p * MvPolynomial.coeff b y.p)) :=
            Finset.sum_le_sum fun a _ => l1Norm4_sum_le _ _
        _ ≤ ∑ a ∈ x.p.support, ∑ b ∈ y.p.support,
              (MvPolynomial.coeff a x.p).natAbs * (MvPolynomial.coeff b y.p).natAbs :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              simpa [Int.natAbs_mul] using l1Norm4_mon_le (a + b) (MvPolynomial.coeff a x.p * MvPolynomial.coeff b y.p)
        _ = l1Norm4 x.p * l1Norm4 y.p := by unfold l1Norm4; rw [Finset.sum_mul_sum]
    exact hmul.trans (Nat.mul_le_mul x.hl1 y.hl1)
  h0 := fun m hm => by
    rw [mv4_mul_eq_sum] at hm
    obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    obtain ⟨b, hb, h4⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4), Finsupp.add_apply]
    exact Nat.add_le_add (x.h0 a ha) (y.h0 b hb)
  h1 := fun m hm => by
    rw [mv4_mul_eq_sum] at hm
    obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    obtain ⟨b, hb, h4⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4), Finsupp.add_apply]
    exact Nat.add_le_add (x.h1 a ha) (y.h1 b hb)
  h2 := fun m hm => by
    rw [mv4_mul_eq_sum] at hm
    obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    obtain ⟨b, hb, h4⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4), Finsupp.add_apply]
    exact Nat.add_le_add (x.h2 a ha) (y.h2 b hb)
  h3 := fun m hm => by
    rw [mv4_mul_eq_sum] at hm
    obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    obtain ⟨b, hb, h4⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4), Finsupp.add_apply]
    exact Nat.add_le_add (x.h3 a ha) (y.h3 b hb)
private theorem kronecker4_eq_zero (q : BPoly4) (base d0 d1 d2 : ℕ)
    (hbase : q.st.1 < base) (hd0 : q.st.2.1 < d0) (hd1 : q.st.2.2.1 < d1) (hd2 : q.st.2.2.2.1 < d2)
    (heval : MvPolynomial.eval₂ (RingHom.id ℤ)
      ![(base : ℤ), (base : ℤ) ^ d0, (base : ℤ) ^ (d0 * d1), (base : ℤ) ^ (d0 * d1 * d2)] q.p = 0) :
    q.p = 0 := by
  by_contra hne
  have hbase_pos : (0 : ℤ) < base := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le _) hbase)
  let idx (m : Fin 4 →₀ ℕ) : ℕ :=
    m 0 + d0 * (m 1 + d1 * (m 2 + d2 * m 3))
  have hinj : ∀ m₁ ∈ q.p.support, ∀ m₂ ∈ q.p.support, idx m₁ = idx m₂ → m₁ = m₂ := by
    intro m₁ h1 m₂ h2 heq
    have a0 : m₁ 0 < d0 := (q.h0 m₁ h1).trans_lt hd0
    have b0 : m₂ 0 < d0 := (q.h0 m₂ h2).trans_lt hd0
    have a1 : m₁ 1 < d1 := (q.h1 m₁ h1).trans_lt hd1
    have b1 : m₂ 1 < d1 := (q.h1 m₂ h2).trans_lt hd1
    have a2 : m₁ 2 < d2 := (q.h2 m₁ h1).trans_lt hd2
    have b2 : m₂ 2 < d2 := (q.h2 m₂ h2).trans_lt hd2
    have hd0_p : 0 < d0 := Nat.lt_of_le_of_lt (Nat.zero_le _) a0
    have hd1_p : 0 < d1 := Nat.lt_of_le_of_lt (Nat.zero_le _) a1
    have hd2_p : 0 < d2 := Nat.lt_of_le_of_lt (Nat.zero_le _) a2
    have eq0 : m₁ 0 = m₂ 0 := by
      have := congr_arg (· % d0) heq
      simpa [idx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a0, Nat.mod_eq_of_lt b0] using this
    have heq1 : m₁ 1 + d1 * (m₁ 2 + d2 * m₁ 3) = m₂ 1 + d1 * (m₂ 2 + d2 * m₂ 3) := by
      have h' : d0 * (m₁ 1 + d1 * (m₁ 2 + d2 * m₁ 3)) = d0 * (m₂ 1 + d1 * (m₂ 2 + d2 * m₂ 3)) := by
        dsimp only [idx] at heq; omega
      exact Nat.eq_of_mul_eq_mul_left hd0_p h'
    have eq1 : m₁ 1 = m₂ 1 := by
      have := congr_arg (· % d1) heq1
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1] using this
    have heq2 : m₁ 2 + d2 * m₁ 3 = m₂ 2 + d2 * m₂ 3 := by
      have h' : d1 * (m₁ 2 + d2 * m₁ 3) = d1 * (m₂ 2 + d2 * m₂ 3) := by omega
      exact Nat.eq_of_mul_eq_mul_left hd1_p h'
    have eq2 : m₁ 2 = m₂ 2 := by
      have := congr_arg (· % d2) heq2
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt b2] using this
    have eq3 : m₁ 3 = m₂ 3 := by
      have h' : d2 * m₁ 3 = d2 * m₂ 3 := by omega
      exact Nat.eq_of_mul_eq_mul_left hd2_p h'
    ext i; fin_cases i <;> assumption
  have hterm (m : Fin 4 →₀ ℕ) :
      (∏ i : Fin 4,
        (![(base : ℤ), (base : ℤ) ^ d0, (base : ℤ) ^ (d0 * d1), (base : ℤ) ^ (d0 * d1 * d2)] i) ^ (m i))
      = (base : ℤ) ^ (idx m) := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [idx]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  have hsum : ∑ m ∈ q.p.support, MvPolynomial.coeff m q.p * (base : ℤ) ^ (idx m) = 0 := by
    rw [MvPolynomial.eval₂_eq'] at heval
    simpa only [RingHom.id_apply, hterm] using heval
  have hsupp_ne : q.p.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m0, hm0, hmin⟩ := q.p.support.exists_min_image idx hsupp_ne
  have hsplit := Finset.add_sum_erase q.p.support
    (fun m => MvPolynomial.coeff m q.p * (base : ℤ) ^ (idx m)) hm0
  rw [hsum] at hsplit
  have hrest_dvd : (base : ℤ) ^ (idx m0 + 1) ∣
      ∑ m ∈ q.p.support.erase m0, MvPolynomial.coeff m q.p * (base : ℤ) ^ (idx m) := by
    apply Finset.dvd_sum
    intro m hm
    have hne_m : m ≠ m0 := (Finset.mem_erase.mp hm).1
    have hmem_m : m ∈ q.p.support := (Finset.mem_erase.mp hm).2
    have hlt : idx m0 < idx m :=
      lt_of_le_of_ne (hmin m hmem_m) (fun hc => hne_m (hinj m hmem_m m0 hm0 hc.symm))
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hlt) _
  have hdvd_term : (base : ℤ) ^ (idx m0 + 1) ∣ MvPolynomial.coeff m0 q.p * (base : ℤ) ^ (idx m0) := by
    have : MvPolynomial.coeff m0 q.p * (base : ℤ) ^ (idx m0)
        = -(∑ m ∈ q.p.support.erase m0, MvPolynomial.coeff m q.p * (base : ℤ) ^ (idx m)) := by
      linarith
    rw [this]; exact dvd_neg.mpr hrest_dvd
  have hdvd_c : (base : ℤ) ∣ MvPolynomial.coeff m0 q.p := by
    rw [pow_succ'] at hdvd_term
    exact (mul_dvd_mul_iff_right (pow_ne_zero (idx m0) (ne_of_gt hbase_pos))).mp hdvd_term
  have hc_ne : MvPolynomial.coeff m0 q.p ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have hc_le : (MvPolynomial.coeff m0 q.p).natAbs ≤ l1Norm4 q.p := by
    unfold l1Norm4
    exact Finset.single_le_sum (f := fun x => (MvPolynomial.coeff x q.p).natAbs)
      (fun _ _ => Nat.zero_le _) hm0
  have hc_lt : (MvPolynomial.coeff m0 q.p).natAbs < base :=
    lt_of_le_of_lt (hc_le.trans q.hl1) hbase
  have hge : base ≤ (MvPolynomial.coeff m0 q.p).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) (Int.natCast_dvd.mp hdvd_c)
  omega
private def checkQJAt (v0 p0 : ℤ) : Bool :=
  let b : ℤ := (Nat.shiftLeft 1 44 : ℤ)
  let j : ℤ := (Nat.shiftLeft 1 (44 * 7) : ℤ)
  let a : ℤ := (Nat.shiftLeft 1 (44 * 7 * 7) : ℤ)
  let s : ℤ := (Nat.shiftLeft 1 (44 * 7 * 7 * 13) : ℤ)
  qiJ_DAG id (· + ·) (· - ·) (· * ·) a b s j v0 p0 == 0
private def checkQJAll : Bool :=
  [0, 1, 2, 3].all fun p0 => [0, 1, 2, 3].all fun v0 => checkQJAt v0 p0
private theorem checkQJAll_ok : checkQJAll = true := by decide
private theorem qiJ_st4_ok :
    let st := qiJ_DAG st4C st4A st4A st4M (1, 0, 0, 1, 0) (1, 1, 0, 0, 0)
      (1, 0, 0, 0, 1) (1, 0, 1, 0, 0) (st4C 3) (st4C 3)
    st.1 < 2 ^ 44 ∧ st.2.1 < 7 ∧ st.2.2.1 < 7 ∧ st.2.2.2.1 < 13 := by
  decide
private theorem qiJ_at_zero (v0 p0 : ℤ) (hv : v0 ∈ ([0, 1, 2, 3] : List ℤ))
    (hp : p0 ∈ ([0, 1, 2, 3] : List ℤ)) :
    qiJ_DAG MvPolynomial.C (· + ·) (· - ·) (· * ·)
      (MvPolynomial.X (2 : Fin 4)) (MvPolynomial.X (0 : Fin 4))
      (MvPolynomial.X (3 : Fin 4)) (MvPolynomial.X (1 : Fin 4))
      (MvPolynomial.C v0) (MvPolynomial.C p0) = (0 : MvPolynomial (Fin 4) ℤ) := by
  let q : BPoly4 :=
    qiJ_DAG BPoly4.const BPoly4.add BPoly4.sub BPoly4.mul
      (BPoly4.var 2 (1, 0, 0, 1, 0) rfl (by intro j; fin_cases j <;> decide))
      (BPoly4.var 0 (1, 1, 0, 0, 0) rfl (by intro j; fin_cases j <;> decide))
      (BPoly4.var 3 (1, 0, 0, 0, 1) rfl (by intro j; fin_cases j <;> decide))
      (BPoly4.var 1 (1, 0, 1, 0, 0) rfl (by intro j; fin_cases j <;> decide))
      (BPoly4.const v0) (BPoly4.const p0)
  have hst_eq : q.st = qiJ_DAG st4C st4A st4A st4M (1, 0, 0, 1, 0) (1, 1, 0, 0, 0)
      (1, 0, 0, 0, 1) (1, 0, 1, 0, 0) (st4C v0) (st4C p0) :=
    qiJ_DAG_hom BPoly4.st _ _ _ _ _ _ _ _
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _
  have hst_le : q.st.1 ≤ (qiJ_DAG st4C st4A st4A st4M (1, 0, 0, 1, 0) (1, 1, 0, 0, 0)
        (1, 0, 0, 0, 1) (1, 0, 1, 0, 0) (st4C 3) (st4C 3)).1 ∧
      q.st.2.1 = (qiJ_DAG st4C st4A st4A st4M (1, 0, 0, 1, 0) (1, 1, 0, 0, 0)
        (1, 0, 0, 0, 1) (1, 0, 1, 0, 0) (st4C 3) (st4C 3)).2.1 ∧
      q.st.2.2.1 = (qiJ_DAG st4C st4A st4A st4M (1, 0, 0, 1, 0) (1, 1, 0, 0, 0)
        (1, 0, 0, 0, 1) (1, 0, 1, 0, 0) (st4C 3) (st4C 3)).2.2.1 ∧
      q.st.2.2.2.1 = (qiJ_DAG st4C st4A st4A st4M (1, 0, 0, 1, 0) (1, 1, 0, 0, 0)
        (1, 0, 0, 0, 1) (1, 0, 1, 0, 0) (st4C 3) (st4C 3)).2.2.2.1 := by
    rw [hst_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hp
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hb := qiJ_st4_ok
  have hch : checkQJAt v0 p0 = true := by
    have hall := checkQJAll_ok
    simp only [checkQJAll, List.all_eq_true] at hall
    exact hall p0 hp v0 hv
  have hev : MvPolynomial.eval₂ (RingHom.id ℤ)
      ![((2 ^ 44 : ℕ) : ℤ), ((2 ^ 44 : ℕ) : ℤ) ^ 7,
        ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7), ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7 * 13)] q.p = 0 := by
    have hsh0 : ((2 ^ 44 : ℕ) : ℤ) = (Nat.shiftLeft 1 44 : ℤ) := by rw [shiftLeft_one_eq_two_pow]
    have hsh1 : ((2 ^ 44 : ℕ) : ℤ) ^ 7 = (Nat.shiftLeft 1 (44 * 7) : ℤ) := by
      rw [shiftLeft_one_eq_two_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    have hsh2 : ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7) = (Nat.shiftLeft 1 (44 * 7 * 7) : ℤ) := by
      rw [shiftLeft_one_eq_two_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_assoc]
    have hsh3 : ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7 * 13) = (Nat.shiftLeft 1 (44 * 7 * 7 * 13) : ℤ) := by
      rw [shiftLeft_one_eq_two_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
        mul_assoc 44 7 7, mul_assoc 44 (7 * 7) 13]
    have hq_ev : MvPolynomial.eval₂ (RingHom.id ℤ)
        ![((2 ^ 44 : ℕ) : ℤ), ((2 ^ 44 : ℕ) : ℤ) ^ 7,
          ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7), ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7 * 13)] q.p
        = qiJ_DAG id (· + ·) (· - ·) (· * ·)
            (Nat.shiftLeft 1 (44 * 7 * 7) : ℤ) (Nat.shiftLeft 1 44 : ℤ)
            (Nat.shiftLeft 1 (44 * 7 * 7 * 13) : ℤ) (Nat.shiftLeft 1 (44 * 7) : ℤ) v0 p0 := by
      have hp_eq : q.p = qiJ_DAG MvPolynomial.C (· + ·) (· - ·) (· * ·)
          (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.X 3) (MvPolynomial.X 1)
          (MvPolynomial.C v0) (MvPolynomial.C p0) :=
        qiJ_DAG_hom BPoly4.p _ _ _ _ _ _ _ _
          (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _
      rw [hp_eq]
      let ev : MvPolynomial (Fin 4) ℤ →+* ℤ := MvPolynomial.eval₂Hom (RingHom.id ℤ)
        ![((2 ^ 44 : ℕ) : ℤ), ((2 ^ 44 : ℕ) : ℤ) ^ 7,
          ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7), ((2 ^ 44 : ℕ) : ℤ) ^ (7 * 7 * 13)]
      change ev _ = _
      rw [qiJ_DAG_hom ev
          MvPolynomial.C (· + ·) (· - ·) (· * ·)
          id (· + ·) (· - ·) (· * ·)
          (fun n => by simp [ev])
          (fun x y => map_add ev x y)
          (fun x y => map_sub ev x y)
          (fun x y => map_mul ev x y)]
      simp only [ev, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, RingHom.id_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hsh1, hsh2, hsh3, hsh0]
    rw [hq_ev]; exact beq_iff_eq.mp hch
  have hz := kronecker4_eq_zero q (2 ^ 44) 7 7 13
    (lt_of_le_of_lt hst_le.1 hb.1) (by rw [hst_le.2.1]; exact hb.2.1)
    (by rw [hst_le.2.2.1]; exact hb.2.2.1) (by rw [hst_le.2.2.2]; exact hb.2.2.2) hev
  have hp_eq : q.p = qiJ_DAG MvPolynomial.C (· + ·) (· - ·) (· * ·)
      (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.X 3) (MvPolynomial.X 1)
      (MvPolynomial.C v0) (MvPolynomial.C p0) :=
    qiJ_DAG_hom BPoly4.p _ _ _ _ _ _ _ _
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _
  rwa [← hp_eq]
private theorem qiJ_deg_bounds :
    let R0 := MvPolynomial (Fin 4) ℤ
    let dp : DegPoly (Polynomial R0) := qiJ_DAG (fun n => DegPoly.const (Polynomial.C (MvPolynomial.C n)))
      DegPoly.add DegPoly.sub DegPoly.mul
      (DegPoly.const (Polynomial.C (MvPolynomial.X (2 : Fin 4))))
      (DegPoly.const (Polynomial.C (MvPolynomial.X (0 : Fin 4))))
      (DegPoly.const (Polynomial.C (MvPolynomial.X (3 : Fin 4))))
      (DegPoly.const (Polynomial.C (MvPolynomial.X (1 : Fin 4))))
      (DegPoly.const Polynomial.X) DegPoly.var
    dp.d ≤ 3 := by
  have heq := qiJ_DAG_hom DegPoly.d
    (fun n => DegPoly.const (Polynomial.C (MvPolynomial.C n)))
    DegPoly.add DegPoly.sub DegPoly.mul
    (fun _ => 0) max max (· + ·)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (DegPoly.const (Polynomial.C (MvPolynomial.X (2 : Fin 4))))
    (DegPoly.const (Polynomial.C (MvPolynomial.X (0 : Fin 4))))
    (DegPoly.const (Polynomial.C (MvPolynomial.X (3 : Fin 4))))
    (DegPoly.const (Polynomial.C (MvPolynomial.X (1 : Fin 4))))
    (DegPoly.const Polynomial.X) DegPoly.var
  dsimp only
  rw [heq]
  change qiJ_DAG (fun _ => 0) max max (· + ·) 0 0 0 0 0 1 ≤ 3
  decide
private theorem qiJ_v_deg_bounds (p0 : ℤ) :
    let R0 := MvPolynomial (Fin 4) ℤ
    let ev1 : DegPoly R0 := qiJ_DAG (fun n => DegPoly.const (MvPolynomial.C n))
      DegPoly.add DegPoly.sub DegPoly.mul
      (DegPoly.const (MvPolynomial.X 2))
      (DegPoly.const (MvPolynomial.X 0))
      (DegPoly.const (MvPolynomial.X 3))
      (DegPoly.const (MvPolynomial.X 1))
      DegPoly.var (DegPoly.const (MvPolynomial.C p0))
    ev1.d ≤ 3 := by
  intro R0 ev1
  have heq : ev1.d = qiJ_DAG (fun _ => 0) max max (· + ·) 0 0 0 0 1 0 :=
    qiJ_DAG_hom (DegPoly.d (R := R0))
      (fun n => DegPoly.const (MvPolynomial.C n))
      DegPoly.add DegPoly.sub DegPoly.mul
      (fun _ => 0) max max (· + ·)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (DegPoly.const (MvPolynomial.X 2))
      (DegPoly.const (MvPolynomial.X 0))
      (DegPoly.const (MvPolynomial.X 3))
      (DegPoly.const (MvPolynomial.X 1))
      DegPoly.var (DegPoly.const (MvPolynomial.C p0))
  rw [heq]
  decide
private lemma qiJ_eval_v_zero (p0 v0 : ℤ)
    (hp0 : p0 ∈ ([0, 1, 2, 3] : List ℤ)) (hv0 : v0 ∈ ([0, 1, 2, 3] : List ℤ)) :
    let R0 := MvPolynomial (Fin 4) ℤ
    let ev1p : Polynomial R0 :=
      qiJ_DAG (fun n => Polynomial.C (MvPolynomial.C n)) (· + ·) (· - ·) (· * ·)
        (Polynomial.C (MvPolynomial.X 2)) (Polynomial.C (MvPolynomial.X 0))
        (Polynomial.C (MvPolynomial.X 3)) (Polynomial.C (MvPolynomial.X 1))
        Polynomial.X (Polynomial.C (MvPolynomial.C p0))
    ev1p.eval (MvPolynomial.C v0) = 0 := by
  intro R0 ev1p
  let ev : Polynomial R0 →+* R0 := Polynomial.evalRingHom (MvPolynomial.C v0)
  change ev ev1p = 0
  have hh := qiJ_DAG_hom ev
    (fun n => Polynomial.C (MvPolynomial.C n)) (· + ·) (· - ·) (· * ·)
    MvPolynomial.C (· + ·) (· - ·) (· * ·)
    (fun _ => by simp [ev]) (fun x y => map_add ev x y) (fun x y => map_sub ev x y)
    (fun x y => map_mul ev x y)
    (Polynomial.C (MvPolynomial.X 2)) (Polynomial.C (MvPolynomial.X 0))
    (Polynomial.C (MvPolynomial.X 3)) (Polynomial.C (MvPolynomial.X 1))
    Polynomial.X (Polynomial.C (MvPolynomial.C p0))
  dsimp only [ev1p]
  rw [hh]
  simp only [ev, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  exact qiJ_at_zero v0 p0 hv0 hp0
private lemma qiJ_eval_p_zero (p0 : ℤ) (hp0 : p0 ∈ ([0, 1, 2, 3] : List ℤ)) :
    let R0 := MvPolynomial (Fin 4) ℤ
    let dv_p : Polynomial (Polynomial R0) :=
      qiJ_DAG (fun n => Polynomial.C (Polynomial.C (MvPolynomial.C n))) (· + ·) (· - ·) (· * ·)
        (Polynomial.C (Polynomial.C (MvPolynomial.X 2)))
        (Polynomial.C (Polynomial.C (MvPolynomial.X 0)))
        (Polynomial.C (Polynomial.C (MvPolynomial.X 3)))
        (Polynomial.C (Polynomial.C (MvPolynomial.X 1)))
        (Polynomial.C Polynomial.X) Polynomial.X
    dv_p.eval (Polynomial.C (MvPolynomial.C p0)) = 0 := by
  intro R0 dv_p
  let evp : Polynomial (Polynomial R0) →+* Polynomial R0 :=
    Polynomial.evalRingHom (Polynomial.C (MvPolynomial.C p0))
  let ev1 : DegPoly R0 :=
    qiJ_DAG (fun n => DegPoly.const (MvPolynomial.C n))
      DegPoly.add DegPoly.sub DegPoly.mul
      (DegPoly.const (MvPolynomial.X 2))
      (DegPoly.const (MvPolynomial.X 0))
      (DegPoly.const (MvPolynomial.X 3))
      (DegPoly.const (MvPolynomial.X 1))
      DegPoly.var (DegPoly.const (MvPolynomial.C p0))
  have h1 : dv_p.eval (Polynomial.C (MvPolynomial.C p0))
      = qiJ_DAG (fun n => Polynomial.C (MvPolynomial.C n)) (· + ·) (· - ·) (· * ·)
          (Polynomial.C (MvPolynomial.X 2)) (Polynomial.C (MvPolynomial.X 0))
          (Polynomial.C (MvPolynomial.X 3)) (Polynomial.C (MvPolynomial.X 1))
          Polynomial.X (Polynomial.C (MvPolynomial.C p0)) := by
    change evp dv_p = _
    have hh := qiJ_DAG_hom evp
      (fun n => Polynomial.C (Polynomial.C (MvPolynomial.C n))) (· + ·) (· - ·) (· * ·)
      (fun n => Polynomial.C (MvPolynomial.C n)) (· + ·) (· - ·) (· * ·)
      (fun _ => by simp [evp]) (fun x y => map_add evp x y) (fun x y => map_sub evp x y)
      (fun x y => map_mul evp x y)
      (Polynomial.C (Polynomial.C (MvPolynomial.X 2)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 0)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 3)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 1)))
      (Polynomial.C Polynomial.X) Polynomial.X
    dsimp only [dv_p]
    rw [hh]
    simp only [evp, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rfl
  have h2 : ev1.p = qiJ_DAG (fun n => Polynomial.C (MvPolynomial.C n)) (· + ·) (· - ·) (· * ·)
          (Polynomial.C (MvPolynomial.X 2)) (Polynomial.C (MvPolynomial.X 0))
          (Polynomial.C (MvPolynomial.X 3)) (Polynomial.C (MvPolynomial.X 1))
          Polynomial.X (Polynomial.C (MvPolynomial.C p0)) :=
    qiJ_DAG_hom (DegPoly.p (R := R0))
      (fun n => DegPoly.const (MvPolynomial.C n)) DegPoly.add DegPoly.sub DegPoly.mul
      (fun n => Polynomial.C (MvPolynomial.C n)) (· + ·) (· - ·) (· * ·)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _
  have hv_deg : ev1.p.natDegree ≤ 3 := ev1.hd.trans (qiJ_v_deg_bounds p0)
  rw [h1, ← h2]
  have hv0 : ev1.p.eval 0 = 0 := by
    rw [h2]; conv_lhs => arg 1; rw [show (0 : R0) = MvPolynomial.C 0 by simp]
    exact qiJ_eval_v_zero p0 0 hp0 (by decide)
  have hv1 : ev1.p.eval 1 = 0 := by
    rw [h2]; conv_lhs => arg 1; rw [show (1 : R0) = MvPolynomial.C 1 by simp]
    exact qiJ_eval_v_zero p0 1 hp0 (by decide)
  have hv2 : ev1.p.eval 2 = 0 := by
    rw [h2]; conv_lhs => arg 1; rw [show (2 : R0) = MvPolynomial.C 2 by simp]
    exact qiJ_eval_v_zero p0 2 hp0 (by decide)
  have hv3 : ev1.p.eval 3 = 0 := by
    rw [h2]; conv_lhs => arg 1; rw [show (3 : R0) = MvPolynomial.C 3 by simp]
    exact qiJ_eval_v_zero p0 3 hp0 (by decide)
  exact poly_eq_zero_of_eval_4 ev1.p hv_deg hv0 hv1 hv2 hv3
private lemma qiJ_poly_all_zero :
    let R0 := MvPolynomial (Fin 4) ℤ
    let c (n : ℤ) : Polynomial (Polynomial R0) := Polynomial.C (Polynomial.C (MvPolynomial.C n))
    qiJ_DAG c (· + ·) (· - ·) (· * ·)
      (Polynomial.C (Polynomial.C (MvPolynomial.X 2)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 0)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 3)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 1)))
      (Polynomial.C Polynomial.X) Polynomial.X = 0 := by
  intro R0 c
  let dv : DegPoly (Polynomial R0) :=
    qiJ_DAG (fun n => DegPoly.const (Polynomial.C (MvPolynomial.C n)))
      DegPoly.add DegPoly.sub DegPoly.mul
      (DegPoly.const (Polynomial.C (MvPolynomial.X 2)))
      (DegPoly.const (Polynomial.C (MvPolynomial.X 0)))
      (DegPoly.const (Polynomial.C (MvPolynomial.X 3)))
      (DegPoly.const (Polynomial.C (MvPolynomial.X 1)))
      (DegPoly.const Polynomial.X) DegPoly.var
  have hdv_p : dv.p = qiJ_DAG c (· + ·) (· - ·) (· * ·)
      (Polynomial.C (Polynomial.C (MvPolynomial.X 2)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 0)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 3)))
      (Polynomial.C (Polynomial.C (MvPolynomial.X 1)))
      (Polynomial.C Polynomial.X) Polynomial.X :=
    qiJ_DAG_hom (DegPoly.p (R := Polynomial R0))
      (fun n => DegPoly.const (Polynomial.C (MvPolynomial.C n))) DegPoly.add DegPoly.sub DegPoly.mul
      c (· + ·) (· - ·) (· * ·)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _
  have hp_deg : dv.p.natDegree ≤ 3 := dv.hd.trans qiJ_deg_bounds
  rw [← hdv_p]
  have hp0 : dv.p.eval 0 = 0 := by
    rw [hdv_p]; dsimp only [c]; conv_lhs => arg 1; rw [show (0 : Polynomial R0) = Polynomial.C (MvPolynomial.C 0) by simp]
    exact qiJ_eval_p_zero 0 (by decide)
  have hp1 : dv.p.eval 1 = 0 := by
    rw [hdv_p]; dsimp only [c]; conv_lhs => arg 1; rw [show (1 : Polynomial R0) = Polynomial.C (MvPolynomial.C 1) by simp]
    exact qiJ_eval_p_zero 1 (by decide)
  have hp2 : dv.p.eval 2 = 0 := by
    rw [hdv_p]; dsimp only [c]; conv_lhs => arg 1; rw [show (2 : Polynomial R0) = Polynomial.C (MvPolynomial.C 2) by simp [map_ofNat]]
    exact qiJ_eval_p_zero 2 (by decide)
  have hp3 : dv.p.eval 3 = 0 := by
    rw [hdv_p]; dsimp only [c]; conv_lhs => arg 1; rw [show (3 : Polynomial R0) = Polynomial.C (MvPolynomial.C 3) by simp [map_ofNat]]
    exact qiJ_eval_p_zero 3 (by decide)
  exact poly_eq_zero_of_eval_4 dv.p hp_deg hp0 hp1 hp2 hp3
private lemma quartic_invariants_J_poly (a b s j v p : K) :
    let Q0 := a ^ 2 - 4 * b
    let Q1 := -a
    let G0 := -(s ^ 2 - a ^ 2) + 4 * j - 4 * b
    let G1 := s - a
    let C0 := Q0 * (G0 ^ 2 - 64 * p) + 16 * p * Q0 ^ 2
    let C1 := 128 * v - 16 * s * G0 + 2 * Q0 * (G0 * G1 - 16 * v)
      + Q1 * (G0 ^ 2 - 64 * p) + 32 * p * Q0 * Q1
    let C2 := 256 * (1 + j) - 32 * (G0 + 2 * s * G1) + 4 * Q0 * G1 ^ 2
      + 8 * Q1 * (G0 * G1 - 16 * v) + (G0 ^ 2 - 64 * p) + 64 * p * Q1 ^ 2 + 32 * p * Q0
    let C3 := -16 * G1 + 2 * Q1 * G1 ^ 2 + (G0 * G1 - 16 * v) + 16 * p * Q1
    let C4 := G1 ^ 2 + 4 * p
    let s1 := a + s
    let s2 := b + a * s + j
    let s3 := b * s + a * j + v
    let s4 := b * j + a * v + p
    let s5 := b * v + a * p
    let s6 := b * p
    let u := s1 * s1 - 4 * s2
    let X := 3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256)
    let Y := 27 * (-3 * s1 * u * u + 16 * s1 ^ 3 - 32 * u * s3 - 128 * s1 * s2
      - 64 * s1 * s4 + 256 * s1 + 512 * s3 + 256 * s5)
    let r := s1 * u + 8 * s3
    let H := 81 * (r * r + 8 * s5 * r - u * u * s6 + 64 * s6 * (s4 + s6))
    let m := -3 * s1
    let A := 64 * m ^ 4 - 48 * X * m ^ 2 + 32 * Y * m - 3 * X ^ 2 - 256 * H
    (-27 * (288 * C4 * C2 * C0 + 72 * C3 * C2 * C1
      - 432 * C4 * C1 ^ 2 - 432 * C3 ^ 2 * C0 - 2 * C2 ^ 3))
      = 16 * Y ^ 2 - 8 * X ^ 3 - 2 * X * A := by
  let φ0 : MvPolynomial (Fin 4) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) ![b, j, a, s]
  let φ1 : Polynomial (MvPolynomial (Fin 4) ℤ) →+* K := Polynomial.eval₂RingHom φ0 v
  let φ2 : Polynomial (Polynomial (MvPolynomial (Fin 4) ℤ)) →+* K := Polynomial.eval₂RingHom φ1 p
  have hz := congr_arg φ2 qiJ_poly_all_zero
  rw [map_zero] at hz
  rw [qiJ_DAG_hom φ2 _ _ _ _
        (fun n : ℤ => (n : K)) (· + ·) (· - ·) (· * ·)
        (fun n => by simp [φ2, φ1, φ0])
        (fun x y => map_add φ2 x y)
        (fun x y => map_sub φ2 x y)
        (fun x y => map_mul φ2 x y)] at hz
  have hφa : φ2 (Polynomial.C (Polynomial.C (MvPolynomial.X 2))) = a := by simp [φ2, φ1, φ0]
  have hφb : φ2 (Polynomial.C (Polynomial.C (MvPolynomial.X 0))) = b := by simp [φ2, φ1, φ0]
  have hφs : φ2 (Polynomial.C (Polynomial.C (MvPolynomial.X 3))) = s := by simp [φ2, φ1, φ0]
  have hφj : φ2 (Polynomial.C (Polynomial.C (MvPolynomial.X 1))) = j := by simp [φ2, φ1, φ0]
  have hφv : φ2 (Polynomial.C Polynomial.X) = v := by simp [φ2, φ1, φ0]
  have hφp : φ2 Polynomial.X = p := by simp [φ2, φ1, φ0]
  rw [hφa, hφb, hφs, hφj, hφv, hφp] at hz
  have hstep_gen (Q0 Q1 G0 G1 C0 C1 C2 C3 C4 s1 s2 s3 s4 s5 s6 u X Y r H m A : K)
      (hQ0 : a * a - 4 * b = Q0) (hQ1 : 0 - a = Q1)
      (hG0 : 0 - (s * s - a * a) + 4 * j - 4 * b = G0) (hG1 : s - a = G1)
      (hC0 : Q0 * (G0 * G0 - 64 * p) + 16 * p * (Q0 * Q0) = C0)
      (hC1 : 128 * v - 16 * s * G0 + 2 * Q0 * (G0 * G1 - 16 * v)
        + Q1 * (G0 * G0 - 64 * p) + 32 * p * Q0 * Q1 = C1)
      (hC2 : 256 * (1 + j) + (0 - 32 * (G0 + 2 * s * G1)) + 4 * Q0 * (G1 * G1)
        + 8 * Q1 * (G0 * G1 - 16 * v) + (G0 * G0 - 64 * p) + 64 * p * (Q1 * Q1) + 32 * p * Q0 = C2)
      (hC3 : -16 * G1 + 2 * Q1 * (G1 * G1) + (G0 * G1 - 16 * v) + 16 * p * Q1 = C3)
      (hC4 : G1 * G1 + 4 * p = C4)
      (hs1 : a + s = s1) (hs2 : b + a * s + j = s2) (hs3 : b * s + a * j + v = s3)
      (hs4 : b * j + a * v + p = s4) (hs5 : b * v + a * p = s5) (hs6 : b * p = s6)
      (hu : s1 * s1 - 4 * s2 = u)
      (hX : 3 * (0 - u * u + 56 * (s1 * s1) + -128 * s2 + 64 * s4 + 128 * s6 + -256) = X)
      (hY : 27 * (-3 * (s1 * (u * u)) + 16 * (s1 * (s1 * s1)) + -32 * (u * s3)
        + -128 * (s1 * s2) + -64 * (s1 * s4) + 256 * s1 + 512 * s3 + 256 * s5) = Y)
      (hr : s1 * u + 8 * s3 = r)
      (hH : 81 * (r * r + 8 * (s5 * r) + (0 - u * u * s6) + 64 * (s6 * (s4 + s6))) = H)
      (hm : -3 * s1 = m)
      (hA : 64 * (m * m * (m * m)) - 48 * X * (m * m) + 32 * Y * m - (3 * (X * X) + 256 * H) = A) :
      qiJ_DAG (fun n : ℤ => (n : K)) (· + ·) (· - ·) (· * ·) a b s j v p =
        (-27 * (288 * C4 * C2 * C0 + 72 * C3 * C2 * C1 - 432 * C4 * C1 ^ 2
          - 432 * C3 ^ 2 * C0 - 2 * C2 ^ 3)) - (16 * Y ^ 2 - 8 * X ^ 3 - 2 * X * A) := by
    dsimp only [qiJ_DAG]
    simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg]
    simp only [hQ0, hQ1, hG0, hG1, hs1, hs2, hs3, hs4, hs5, hs6, hu, hr, hm,
      hC0, hC1, hC2, hC3, hC4, hX, hY, hH, hA]
    ring
  dsimp only
  let q0 := a ^ 2 - 4 * b
  let q1 := -a
  let g0 := -(s ^ 2 - a ^ 2) + 4 * j - 4 * b
  let g1 := s - a
  let c0 := q0 * (g0 ^ 2 - 64 * p) + 16 * p * q0 ^ 2
  let c1 := 128 * v - 16 * s * g0 + 2 * q0 * (g0 * g1 - 16 * v)
    + q1 * (g0 ^ 2 - 64 * p) + 32 * p * q0 * q1
  let c2 := 256 * (1 + j) - 32 * (g0 + 2 * s * g1) + 4 * q0 * g1 ^ 2
    + 8 * q1 * (g0 * g1 - 16 * v) + (g0 ^ 2 - 64 * p) + 64 * p * q1 ^ 2 + 32 * p * q0
  let c3 := -16 * g1 + 2 * q1 * g1 ^ 2 + (g0 * g1 - 16 * v) + 16 * p * q1
  let c4 := g1 ^ 2 + 4 * p
  let s1 := a + s
  let s2 := b + a * s + j
  let s3 := b * s + a * j + v
  let s4 := b * j + a * v + p
  let s5 := b * v + a * p
  let s6 := b * p
  let u := s1 * s1 - 4 * s2
  let X := 3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256)
  let Y := 27 * (-3 * s1 * u * u + 16 * s1 ^ 3 - 32 * u * s3 - 128 * s1 * s2
    - 64 * s1 * s4 + 256 * s1 + 512 * s3 + 256 * s5)
  let r := s1 * u + 8 * s3
  let H := 81 * (r * r + 8 * s5 * r - u * u * s6 + 64 * s6 * (s4 + s6))
  let m := -3 * s1
  let A := 64 * m ^ 4 - 48 * X * m ^ 2 + 32 * Y * m - 3 * X ^ 2 - 256 * H
  rw [hstep_gen q0 q1 g0 g1 c0 c1 c2 c3 c4 s1 s2 s3 s4 s5 s6 u X Y r H m A
    (by dsimp only [q0]; ring) (by dsimp only [q1]; ring)
    (by dsimp only [g0]; ring) rfl
    (by dsimp only [c0]; ring) (by dsimp only [c1]; ring)
    (by dsimp only [c2]; ring) (by dsimp only [c3]; ring)
    (by dsimp only [c4]; ring)
    rfl rfl rfl rfl rfl rfl rfl
    (by dsimp only [X]; ring) (by dsimp only [Y]; ring)
    rfl (by dsimp only [H]; ring) rfl (by dsimp only [A]; ring)] at hz
  exact sub_eq_zero.mp hz
theorem quartic_invariants (h2 : (2 : K) ≠ 0) (a b : K) (rest : K × K × K × K) :
    let (s, j, v, p) := rest
    let (A, B, _, _) := coefficients (a + s, b + a * s + j, b * s + a * j + v, b * j + a * v + p, b * v + a * p, b * p)
    qInvariants (quartic a b rest) = (A, B) := by
  have h4 := four_ne_zero h2
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  have h32 : (32 : K) ≠ 0 := by rw [show (32 : K) = 16 * 2 by norm_num]; exact mul_ne_zero h16 h2
  have h128 : (128 : K) ≠ 0 := by rw [show (128 : K) = 32 * 4 by norm_num]; exact mul_ne_zero h32 h4
  have h4096 : (4096 : K) ≠ 0 := by rw [show (4096 : K) = 128 * 32 by norm_num]; exact mul_ne_zero h128 h32
  have h262144 : (262144 : K) ≠ 0 := by
    rw [show (262144 : K) = 4096 * 64 by norm_num]
    exact mul_ne_zero h4096 (mul_ne_zero h4 h16 |> fun h => by rwa [show (4 : K) * 16 = 64 by norm_num] at h)
  rcases rest with ⟨s, j, v, p⟩
  dsimp only [quartic, qInvariants, coefficients]
  have h2q0 : 4 * (a ^ 2 / 4 - b) = a ^ 2 - 4 * b := by rw [mul_sub, clear_4 h4]
  have h2q1 : 2 * (-a / 2) = -a := clear_2 h2 _
  have h2q2 : 4 * ((1 : K) / 4) = 1 := clear_4 h4 _
  have h2g0 : 4 * ((s - a) * (-a - s) / 4 + j - b) = -(s ^ 2 - a ^ 2) + 4 * j - 4 * b := by
    rw [mul_sub, mul_add, clear_4 h4]; ring
  have h2g1 : 2 * ((s - a) / 2) = s - a := clear_2 h2 _
  have h4c0 : 64 * ((a ^ 2 / 4 - b) * (((s - a) * (-a - s) / 4 + j - b) ^ 2 - 4 * p)
        + 4 * p * (a ^ 2 / 4 - b) ^ 2)
      = (a ^ 2 - 4 * b) * ((-(s ^ 2 - a ^ 2) + 4 * j - 4 * b) ^ 2 - 64 * p)
        + 16 * p * (a ^ 2 - 4 * b) ^ 2 := by
    rw [← h2q0, ← h2g0]; ring
  have h4c1 : 32 * (4 * v - 2 * s * ((s - a) * (-a - s) / 4 + j - b)
        + (a ^ 2 / 4 - b) * (2 * ((s - a) * (-a - s) / 4 + j - b) * ((s - a) / 2) - 4 * v)
        + (-a / 2) * (((s - a) * (-a - s) / 4 + j - b) ^ 2 - 4 * p)
        + 8 * p * (a ^ 2 / 4 - b) * (-a / 2))
      = 128 * v - 16 * s * (-(s ^ 2 - a ^ 2) + 4 * j - 4 * b)
        + 2 * (a ^ 2 - 4 * b) * ((-(s ^ 2 - a ^ 2) + 4 * j - 4 * b) * (s - a) - 16 * v)
        + (-a) * ((-(s ^ 2 - a ^ 2) + 4 * j - 4 * b) ^ 2 - 64 * p)
        + 32 * p * (a ^ 2 - 4 * b) * (-a) := by
    have haux (q0 q1 g0 g1 : K) :
        32 * (4 * v - 2 * s * g0 + q0 * (2 * g0 * g1 - 4 * v) + q1 * (g0 ^ 2 - 4 * p) + 8 * p * q0 * q1)
        = 128 * v - 16 * s * (4 * g0) + 2 * (4 * q0) * ((4 * g0) * (2 * g1) - 16 * v)
          + (2 * q1) * ((4 * g0) ^ 2 - 64 * p) + 32 * p * (4 * q0) * (2 * q1) := by ring
    rw [haux, h2q0, h2q1, h2g0, h2g1]
  have h4c2 : 64 * (4 * (1 + j) - 2 * (((s - a) * (-a - s) / 4 + j - b) + s * ((s - a) / 2))
        + (a ^ 2 / 4 - b) * ((s - a) / 2) ^ 2
        + (-a / 2) * (2 * ((s - a) * (-a - s) / 4 + j - b) * ((s - a) / 2) - 4 * v)
        + ((1 : K) / 4) * (((s - a) * (-a - s) / 4 + j - b) ^ 2 - 4 * p)
        + 4 * p * ((-a / 2) ^ 2 + 2 * (a ^ 2 / 4 - b) * ((1 : K) / 4)))
      = 256 * (1 + j) - 32 * (-(s ^ 2 - a ^ 2) + 4 * j - 4 * b + 2 * s * (s - a))
        + 4 * (a ^ 2 - 4 * b) * (s - a) ^ 2
        + 8 * (-a) * ((-(s ^ 2 - a ^ 2) + 4 * j - 4 * b) * (s - a) - 16 * v)
        + ((-(s ^ 2 - a ^ 2) + 4 * j - 4 * b) ^ 2 - 64 * p)
        + 64 * p * (-a) ^ 2 + 32 * p * (a ^ 2 - 4 * b) := by
    have haux (q0 q1 q2 g0 g1 : K) :
        64 * (4 * (1 + j) - 2 * (g0 + s * g1) + q0 * g1 ^ 2 + q1 * (2 * g0 * g1 - 4 * v)
          + q2 * (g0 ^ 2 - 4 * p) + 4 * p * (q1 ^ 2 + 2 * q0 * q2))
        = 256 * (1 + j) - 32 * (4 * g0 + 2 * s * (2 * g1)) + 4 * (4 * q0) * (2 * g1) ^ 2
          + 8 * (2 * q1) * ((4 * g0) * (2 * g1) - 16 * v)
          + (4 * q2) * ((4 * g0) ^ 2 - 64 * p) + 64 * p * (2 * q1) ^ 2
          + 32 * p * (4 * q0) * (4 * q2) := by ring
    rw [haux, h2q0, h2q1, h2q2, h2g0, h2g1, one_mul, mul_one]
  have h4c3 : 16 * (-2 * ((s - a) / 2) + (-a / 2) * ((s - a) / 2) ^ 2
        + ((1 : K) / 4) * (2 * ((s - a) * (-a - s) / 4 + j - b) * ((s - a) / 2) - 4 * v)
        + 8 * p * (-a / 2) * ((1 : K) / 4))
      = -16 * (s - a) + 2 * (-a) * (s - a) ^ 2
        + ((-(s ^ 2 - a ^ 2) + 4 * j - 4 * b) * (s - a) - 16 * v) + 16 * p * (-a) := by
    have haux (q1 q2 g0 g1 : K) :
        16 * (-2 * g1 + q1 * g1 ^ 2 + q2 * (2 * g0 * g1 - 4 * v) + 8 * p * q1 * q2)
        = -16 * (2 * g1) + 2 * (2 * q1) * (2 * g1) ^ 2
          + (4 * q2) * ((4 * g0) * (2 * g1) - 16 * v) + 16 * p * (2 * q1) * (4 * q2) := by ring
    rw [haux, h2q1, h2q2, h2g0, h2g1, one_mul, mul_one]
  have h4c4 : 16 * (((1 : K) / 4) * ((s - a) / 2) ^ 2 + 4 * p * ((1 : K) / 4) ^ 2)
      = (s - a) ^ 2 + 4 * p := by
    have haux (q2 g1 : K) :
        16 * (q2 * g1 ^ 2 + 4 * p * q2 ^ 2) = (4 * q2) * (2 * g1) ^ 2 + 4 * p * (4 * q2) ^ 2 := by ring
    rw [haux, h2q2, h2g1, one_mul, one_pow, mul_one]
  rw [Prod.mk.injEq]
  constructor
  · apply mul_left_cancel₀ h4096
    rw [scale_I_4096, h4c0, h4c1, h4c2, h4c3, h4c4, scale_A_4096 _ _ _ _ _ (clear_4 h4 _),
      clear_X h32, clear_Y h128, clear_4 h4, clear_2 h2]
    exact quartic_invariants_I_poly a b s j v p
  · apply mul_left_cancel₀ h262144
    rw [scale_J_262144, h4c0, h4c1, h4c2, h4c3, h4c4, scale_B_262144 _ _ _ _ rfl,
      scale_A_4096 _ _ _ _ _ (clear_4 h4 _),
      clear_X h32, clear_Y h128, clear_4 h4, clear_2 h2]
    exact quartic_invariants_J_poly a b s j v p
theorem quartic_invariants_sym6 (h2 : (2 : K) ≠ 0) (a b c d e f : K) :
    let (A, B, _, _) := coefficients (sym6 a b c d e f)
    qInvariants (quartic (a + b) (a * b) (sym4 c d e f)) = (A, B) := by
  have h := quartic_invariants h2 (a + b) (a * b) (sym4 c d e f)
  dsimp only at h
  have hs : (a + b + (sym4 c d e f).1,
      a * b + (a + b) * (sym4 c d e f).1 + (sym4 c d e f).2.1,
      a * b * (sym4 c d e f).1 + (a + b) * (sym4 c d e f).2.1 + (sym4 c d e f).2.2.1,
      a * b * (sym4 c d e f).2.1 + (a + b) * (sym4 c d e f).2.2.1 + (sym4 c d e f).2.2.2,
      a * b * (sym4 c d e f).2.2.1 + (a + b) * (sym4 c d e f).2.2.2,
      a * b * (sym4 c d e f).2.2.2) = sym6 a b c d e f := by
    dsimp [sym4, sym6]; ext <;> ring
  rwa [hs] at h
theorem chart_invariants (A B X Y : K) (hM : Y ^ 2 = X ^ 3 + A * X + B) :
    qInvariants (-(3 * X ^ 2 + 4 * A), 8 * Y, -6 * X, 0, 1) = (6 ^ 4 * A, 6 ^ 6 * B) := by
  dsimp [qInvariants]
  ext
  · ring
  · linear_combination 46656 * hM
private lemma difference_on_curve_unit (h2 : (2 : K) ≠ 0) (c0 c1 c2 c3 c4 z v : K)
    (hv : v ^ 2 = c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4) (hv0 : v ≠ 0) :
    let f := c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4
    let g := c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3
    let h := 2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2
    let j := 6 * c3 + 24 * c4 * z
    let x := 9 * g * g / (4 * f) - 3 * h
    let y := 3 * v * (9 * g * (2 * h * f - g * g) / (4 * f * f) - 3 * j) / 2
    let A := -27 * (12 * c4 * c0 - 3 * c3 * c1 + c2 * c2)
    let B := -27 * (72 * c4 * c2 * c0 + 9 * c3 * c2 * c1
      - 27 * c4 * c1 * c1 - 27 * c3 * c3 * c0 - 2 * c2 ^ 3)
    y ^ 2 = x ^ 3 + A * x + B := by
  have h4 := four_ne_zero h2
  have hf0 : c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 ≠ 0 := by
    rw [← hv]; exact pow_ne_zero 2 hv0
  set f := c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4
  field_simp [h2, h4, hf0]
  rw [hv]
  dsimp only [f]
  ring
theorem difference_on_curve (h2 : (2 : K) ≠ 0) {F : K × K × K × K × K} {z v scale A B : K}
    (hv : v ^ 2 = qEval F z) (hv0 : v ≠ 0) (hscale : scale ≠ 0)
    (hinv : qInvariants F = (scale ^ 4 * A, scale ^ 6 * B)) :
    let (x, y) := difference F z v scale
    y ^ 2 = x ^ 3 + A * x + B := by
  rcases F with ⟨c0, c1, c2, c3, c4⟩
  have hunit := difference_on_curve_unit h2 c0 c1 c2 c3 c4 z v hv hv0
  have hI : -27 * (12 * c4 * c0 - 3 * c3 * c1 + c2 * c2) = scale ^ 4 * A :=
    congr_arg Prod.fst hinv
  have hJ : -27 * (72 * c4 * c2 * c0 + 9 * c3 * c2 * c1
      - 27 * c4 * c1 * c1 - 27 * c3 * c3 * c0 - 2 * c2 ^ 3) = scale ^ 6 * B :=
    congr_arg Prod.snd hinv
  dsimp only [qEval, qDeriv1, qDeriv2, qDeriv3] at hv ⊢
  have hunit' :
      let f := c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4
      let g := c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3
      let h := 2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2
      let j := 6 * c3 + 24 * c4 * z
      let x0 := 9 * g * g / (4 * f) - 3 * h
      let y0 := 3 * v * (9 * g * (2 * h * f - g * g) / (4 * f * f) - 3 * j) / 2
      y0 ^ 2 = x0 ^ 3 + scale ^ 4 * A * x0 + scale ^ 6 * B := by
    dsimp only at hunit
    rwa [hI, hJ] at hunit
  dsimp only [difference, qEval, qDeriv1, qDeriv2, qDeriv3]
  have hs6 : scale ^ 6 ≠ 0 := pow_ne_zero 6 hscale
  dsimp only at hunit'
  apply mul_left_cancel₀ hs6
  calc scale ^ 6 * (3 * v * (9 * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
          * (2 * (2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2)
              * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4)
            - (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
              * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3))
          / (4 * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4)
              * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4))
          - 3 * (6 * c3 + 24 * c4 * z)) / 2 / scale ^ 3) ^ 2
      = (3 * v * (9 * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
          * (2 * (2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2)
              * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4)
            - (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
              * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3))
          / (4 * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4)
              * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4))
          - 3 * (6 * c3 + 24 * c4 * z)) / 2) ^ 2 := by
        rw [div_pow, ← pow_mul, show 3 * 2 = 6 by norm_num, mul_div_cancel₀ _ hs6]
    _ = (9 * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
            * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
          / (4 * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4))
          - 3 * (2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2)) ^ 3
        + scale ^ 4 * A * (9 * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
            * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
          / (4 * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4))
          - 3 * (2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2))
        + scale ^ 6 * B := hunit'
    _ = scale ^ 6 * (((9 * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
            * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
          / (4 * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4))
          - 3 * (2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2)) / scale ^ 2) ^ 3
        + A * ((9 * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
            * (c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 4 * c4 * z ^ 3)
          / (4 * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4))
          - 3 * (2 * c2 + 6 * c3 * z + 12 * c4 * z ^ 2)) / scale ^ 2)
        + B) := by
        field_simp [hscale]
private lemma pair_on_curve_gen (g2 g3 g4 h0 h1 r : K) (hr : r ≠ 0) :
    let d := r * r
    let g0 := h0 ^ 2 + h1 ^ 2 * d - g2 * d - g4 * d ^ 2
    let g1 := 2 * h0 * h1 - g3 * d
    let (A, B) := qInvariants (g0, g1, g2, g3, g4)
    let x := 9 * h0 ^ 2 / d - 6 * g2
    let y := 27 * (h0 ^ 3 - g2 * h0 * d + (g3 * h1 - 2 * g4 * h0) * d * d) / r ^ 3
    y ^ 2 = x ^ 3 + A * x + B := by
  dsimp only [qInvariants]
  have hd : r * r ≠ 0 := mul_ne_zero hr hr
  field_simp [hr, hd]
  ring
private lemma qInvariants_shift (F : K × K × K × K × K) (a : K) :
    qInvariants (qShift F a) = qInvariants F := by
  rcases F with ⟨c0, c1, c2, c3, c4⟩
  dsimp only [qInvariants, qShift]
  ext <;> ring
private lemma qShift_quartic_rel (h2 : (2 : K) ≠ 0) (a mark s j v p : K) :
    let b := mark ^ 2 - 1
    let r := 2 * mark
    let d := r * r
    let h0 := (3 * (a * a + d) - 2 * a * s - s * s) / 4 + 1 + j
    let h1 := (3 * a - s) / 2
    let g := qShift (quartic a b (s, j, v, p)) a
    g.1 = h0 ^ 2 + h1 ^ 2 * d - g.2.2.1 * d - g.2.2.2.2 * d ^ 2 ∧
    g.2.1 = 2 * h0 * h1 - g.2.2.2.1 * d := by
  have h4 := four_ne_zero h2
  dsimp only [qShift, quartic]
  constructor <;> (field_simp [h2, h4]; ring)
theorem pair_on_curve (h2 : (2 : K) ≠ 0) {a mark : K} {rest : K × K × K × K}
    (hm : mark ≠ 0) :
    let b := mark ^ 2 - 1
    let (s, j, v, p) := rest
    let (A, B, _, _) := coefficients (a + s, b + a * s + j, b * s + a * j + v, b * j + a * v + p, b * v + a * p, b * p)
    let (x, y) := pair (quartic a b rest) a rest mark
    y ^ 2 = x ^ 3 + A * x + B := by
  rcases rest with ⟨s, j, v, p⟩
  have hinv := quartic_invariants h2 a (mark ^ 2 - 1) (s, j, v, p)
  rw [← qInvariants_shift (quartic a (mark ^ 2 - 1) (s, j, v, p)) a] at hinv
  have hrel := qShift_quartic_rel h2 a mark s j v p
  dsimp only at hinv hrel
  have hgen := pair_on_curve_gen
    (qShift (quartic a (mark ^ 2 - 1) (s, j, v, p)) a).2.2.1
    (qShift (quartic a (mark ^ 2 - 1) (s, j, v, p)) a).2.2.2.1
    (qShift (quartic a (mark ^ 2 - 1) (s, j, v, p)) a).2.2.2.2
    ((3 * (a * a + 2 * mark * (2 * mark)) - 2 * a * s - s * s) / 4 + 1 + j)
    ((3 * a - s) / 2)
    (2 * mark)
    (mul_ne_zero h2 hm)
  dsimp only at hgen
  rw [← hrel.1, ← hrel.2] at hgen
  have hA : (coefficients (a + s, mark ^ 2 - 1 + a * s + j, (mark ^ 2 - 1) * s + a * j + v,
      (mark ^ 2 - 1) * j + a * v + p, (mark ^ 2 - 1) * v + a * p, (mark ^ 2 - 1) * p)).1
      = (qInvariants (qShift (quartic a (mark ^ 2 - 1) (s, j, v, p)) a)).1 :=
    (congr_arg Prod.fst hinv).symm
  have hB : (coefficients (a + s, mark ^ 2 - 1 + a * s + j, (mark ^ 2 - 1) * s + a * j + v,
      (mark ^ 2 - 1) * j + a * v + p, (mark ^ 2 - 1) * v + a * p, (mark ^ 2 - 1) * p)).2.1
      = (qInvariants (qShift (quartic a (mark ^ 2 - 1) (s, j, v, p)) a)).2 :=
    (congr_arg Prod.snd hinv).symm
  dsimp only [pair]
  rw [hA, hB]
  exact hgen
theorem pair_on_curve_sym6 (h2 : (2 : K) ≠ 0) {a b c d e f mark : K}
    (hmark : mark ^ 2 = 1 + a * b) (hm : mark ≠ 0) :
    let (A, B, _, _) := coefficients (sym6 a b c d e f)
    let (x, y) := pair (quartic (a + b) (a * b) (sym4 c d e f)) (a + b) (sym4 c d e f) mark
    y ^ 2 = x ^ 3 + A * x + B := by
  have hprod : a * b = mark ^ 2 - 1 := eq_sub_of_add_eq' hmark.symm
  have h := pair_on_curve h2 (a := a + b) (rest := sym4 c d e f) hm
  dsimp only at h
  rw [← hprod] at h
  have hs : (a + b + (sym4 c d e f).1,
      a * b + (a + b) * (sym4 c d e f).1 + (sym4 c d e f).2.1,
      a * b * (sym4 c d e f).1 + (a + b) * (sym4 c d e f).2.1 + (sym4 c d e f).2.2.1,
      a * b * (sym4 c d e f).2.1 + (a + b) * (sym4 c d e f).2.2.1 + (sym4 c d e f).2.2.2,
      a * b * (sym4 c d e f).2.2.1 + (a + b) * (sym4 c d e f).2.2.2,
      a * b * (sym4 c d e f).2.2.2) = sym6 a b c d e f := by
    dsimp [sym4, sym6]; ext <;> ring
  rwa [hs] at h
theorem sym6_perm_pair (a b c d e f : K) :
    sym6 a c b d e f = sym6 a b c d e f ∧
    sym6 a d b c e f = sym6 a b c d e f ∧
    sym6 a e b c d f = sym6 a b c d e f ∧
    sym6 a f b c d e = sym6 a b c d e f ∧
    sym6 b c a d e f = sym6 a b c d e f ∧
    sym6 b d a c e f = sym6 a b c d e f ∧
    sym6 b e a c d f = sym6 a b c d e f ∧
    sym6 b f a c d e = sym6 a b c d e f ∧
    sym6 c d a b e f = sym6 a b c d e f ∧
    sym6 c e a b d f = sym6 a b c d e f ∧
    sym6 c f a b d e = sym6 a b c d e f ∧
    sym6 d e a b c f = sym6 a b c d e f ∧
    sym6 d f a b c e = sym6 a b c d e f ∧
    sym6 e f a b c d = sym6 a b c d e f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp [sym6]; ext <;> ring)
theorem quartic_zero_sq (h2 : (2 : K) ≠ 0) {a b : K} {s v p : K} :
    let rest := (s, s ^ 2 / 4 - 1 - p, v, p)
    let q := a ^ 2 / 4 - b
    qEval (quartic a b rest) 0 = q * (q - 1 + p) ^ 2 := by
  have h4 := four_ne_zero h2
  dsimp [qEval, quartic]
  field_simp [h2, h4]
  ring
theorem quintuple_on_chart (h2 : (2 : K) ≠ 0) (a b c e f : K) :
    let d := (a - e) ^ 2 / 4 - 1 - b
    let five := (a, b, c, d, e)
    let (A, _, X, Y) := coefficients (a + f, b + a * f, c + b * f, d + c * f, e + d * f, e * f)
    let (z, v) := quintuple five f
    v ^ 2 = qEval (-(3 * X ^ 2 + 4 * A), 8 * Y, -6 * X, 0, 1) z := by
  have h4 := four_ne_zero h2
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  have h32 : (32 : K) ≠ 0 := by rw [show (32 : K) = 16 * 2 by norm_num]; exact mul_ne_zero h16 h2
  have h128 : (128 : K) ≠ 0 := by rw [show (128 : K) = 32 * 4 by norm_num]; exact mul_ne_zero h32 h4
  have h4096 : (4096 : K) ≠ 0 := by rw [show (4096 : K) = 128 * 32 by norm_num]; exact mul_ne_zero h128 h32
  have h16384 : (16384 : K) ≠ 0 := by rw [show (16384 : K) = 4096 * 4 by norm_num]; exact mul_ne_zero h4096 h4
  dsimp only [quintuple, qEval, coefficients]
  set d := (a - e) ^ 2 / 4 - 1 - b
  set s1 := a + f
  set s2 := b + a * f
  set s3 := c + b * f
  set s4 := d + c * f
  set s5 := e + d * f
  set s6 := e * f
  set u := s1 * s1 - 4 * s2
  set X := 3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256) / 32
  set Y := 27 * (-3 * s1 * u * u + 16 * s1 ^ 3 - 32 * u * s3 - 128 * s1 * s2
    - 64 * s1 * s4 + 256 * s1 + 512 * s3 + 256 * s5) / 128
  set r := s1 * u + 8 * s3
  set H := 81 * (r * r + 8 * s5 * r - u * u * s6 + 64 * s6 * (s4 + s6)) / 4
  set m := -3 * s1 / 2
  set A := (m ^ 4 - 6 * X * m ^ 2 + 8 * Y * m - 3 * X ^ 2 - H) / 4
  set z := 3 * (f - a + 2 * e) / 2
  set g := -2 * a ^ 3 + a * a * e + a * a * f + 2 * a * e * f - 3 * e * f * f + f ^ 3
    + 8 * a * b - 4 * b * e - 4 * b * f - 16 * c - 24 * e - 8 * f
  have hd : 4 * d = (a - e) ^ 2 - 4 - 4 * b := by dsimp only [d]; field_simp [h4]
  have hX : 32 * X = 3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256) := by
    dsimp only [X]; field_simp [h32]
  have hY : 128 * Y = 27 * (-3 * s1 * u * u + 16 * s1 ^ 3 - 32 * u * s3 - 128 * s1 * s2
    - 64 * s1 * s4 + 256 * s1 + 512 * s3 + 256 * s5) := by
    dsimp only [Y]; field_simp [h128]
  have hH : 4 * H = 81 * (r * r + 8 * s5 * r - u * u * s6 + 64 * s6 * (s4 + s6)) := by
    dsimp only [H]; field_simp [h4]
  have hm : 2 * m = -3 * s1 := by dsimp only [m]; field_simp [h2]
  have hA : 4 * A = m ^ 4 - 6 * X * m ^ 2 + 8 * Y * m - 3 * X ^ 2 - H := by
    dsimp only [A]; field_simp [h4]
  have hz : 2 * z = 3 * (f - a + 2 * e) := by dsimp only [z]; field_simp [h2]
  have h4096' := h4096
  apply mul_left_cancel₀ h16384
  have hlhs : 16384 * (9 * g / 4) ^ 2 = 82944 * g ^ 2 := by field_simp [h4]; ring
  have hrhs : 16384 * (-(3 * X ^ 2 + 4 * A) + 8 * Y * z + -6 * X * z ^ 2 + 0 * z ^ 3 + 1 * z ^ 4)
      = -48 * (32 * X) ^ 2 - 16 * (4096 * A) + 512 * (128 * Y) * (2 * z)
        - 768 * (32 * X) * (2 * z) ^ 2 + 1024 * (2 * z) ^ 4 := by
    ring
  have hA4096 := scale_A_4096 X Y H m A hA
  rw [hlhs, hrhs, hA4096, hX, hY, hH, hm, hz]
  have hs4 : 4 * s4 = 4 * d + 4 * c * f := by dsimp only [s4]; ring
  have hs5 : 4 * s5 = 4 * e + (4 * d) * f := by dsimp only [s5]; ring
  have hstep : -48 * (3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256)) ^ 2
      - 16 * (64 * (-3 * s1) ^ 4
        - 48 * (3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256)) * (-3 * s1) ^ 2
        + 32 * (27 * (-3 * s1 * u * u + 16 * s1 ^ 3 - 32 * u * s3 - 128 * s1 * s2
          - 64 * s1 * s4 + 256 * s1 + 512 * s3 + 256 * s5)) * (-3 * s1)
        - 3 * (3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256)) ^ 2
        - 256 * (81 * (r * r + 8 * s5 * r - u * u * s6 + 64 * s6 * (s4 + s6))))
      + 512 * (27 * (-3 * s1 * u * u + 16 * s1 ^ 3 - 32 * u * s3 - 128 * s1 * s2
          - 64 * s1 * s4 + 256 * s1 + 512 * s3 + 256 * s5)) * (3 * (f - a + 2 * e))
      - 768 * (3 * (-u * u + 56 * s1 * s1 - 128 * s2 + 64 * s4 + 128 * s6 - 256))
        * (3 * (f - a + 2 * e)) ^ 2
      + 1024 * (3 * (f - a + 2 * e)) ^ 4
      = 82944 * g ^ 2 := by
    rw [show 64 * s4 = 16 * (4 * s4) by ring, show 64 * s1 * s4 = 16 * s1 * (4 * s4) by ring,
      show 256 * s5 = 64 * (4 * s5) by ring,
      show 8 * s5 * r = 2 * (4 * s5) * r by ring,
      show 64 * s6 * (s4 + s6) = 16 * s6 * (4 * s4 + 4 * s6) by ring, hs4, hs5, hd]
    dsimp only [u, r, s1, s2, s3, s6, g]
    ring
  exact hstep.symm
private lemma qEval_quartic (h2 : (2 : K) ≠ 0) (a b : K) (rest : K × K × K × K) (u : K) :
    let (s, j, v, p) := rest
    let q := (u - a) ^ 2 / 4 - b
    let g := (s - a) * (2 * u - a - s) / 4 + j - b
    qEval (quartic a b rest) u
      = 4 * u ^ 2 * (1 + j) - 2 * u * (u + s) * g + 4 * v * u
        + q * (g ^ 2 - 4 * v * u - 4 * p) + 4 * p * q ^ 2 := by
  have h4 := four_ne_zero h2
  rcases rest with ⟨s, j, v, p⟩
  dsimp only [qEval, quartic]
  field_simp [h2, h4]; ring
private lemma extra_root_cancel (h4 : (4 : K) ≠ 0) (h64 : (64 : K) ≠ 0)
    (T H1 O A UU Z Q G R0 R1 R2 R3 : K)
    (hT : T ≠ 0) (hH1 : H1 ≠ 0) (hO : O ≠ 0) (hA : A ≠ 0) (hUU : UU ≠ 0) :
    (64 * (T * T) * (H1 * H1) ^ 2 * (O * O) ^ 2 * O * (A * A) * (UU * UU)
        * (Z * Z) * (4 * (T * T) * (O * O) * O * (A * A) * (UU * UU) + R1)
      + (-32) * T * (H1 * H1) * (O * O) ^ 2 * (A * A) * (UU * UU)
        * Z * (Z * T + R0 * H1) * G
      + 64 * (T * T) * (H1 * H1) ^ 2 * H1 * (O * O) ^ 2 * (O * O)
        * (A * A) * (UU * UU) * UU * R2 * Z
      + Q * (G * G - 16 * (T * T) * (H1 * H1) * H1 * (O * O) * UU * R2 * Z
        - 16 * (T * T) * (H1 * H1) ^ 2 * (O * O) ^ 2 * O * (A * A) * (UU * UU) * UU * R3)
      + 4 * (T * T) * (H1 * H1) * O * UU * R3 * (Q * Q))
      / (64 * T ^ 4 * H1 ^ 6 * O ^ 12 * A ^ 6 * UU ^ 6)
    = 4 * (Z / (H1 * O * O * A * UU)) ^ 2
        * (1 + R1 / (4 * T * T * O * O * O * A * A * UU * UU))
      - 2 * (Z / (H1 * O * O * A * UU))
        * (Z / (H1 * O * O * A * UU) + R0 / (T * O * O * A * UU))
        * (G / (4 * T * T * H1 * H1 * O ^ 4 * A * A * UU * UU))
      + 4 * (R2 / (4 * T * T * O * O * O * O * A * A * A * UU * UU))
        * (Z / (H1 * O * O * A * UU))
      + (Q / (4 * H1 * H1 * O ^ 4 * A * A * UU * UU))
        * ((G / (4 * T * T * H1 * H1 * O ^ 4 * A * A * UU * UU)) ^ 2
          - 4 * (R2 / (4 * T * T * O * O * O * O * A * A * A * UU * UU))
            * (Z / (H1 * O * O * A * UU))
          - 4 * (R3 / (4 * T * T * O * O * O * A * A * UU)))
      + 4 * (R3 / (4 * T * T * O * O * O * A * A * UU))
        * (Q / (4 * H1 * H1 * O ^ 4 * A * A * UU * UU)) ^ 2 := by
  field_simp [h4, h64, hT, hH1, hO, hA, hUU]
  ring
private lemma fNumEval_eq_dag (t h a mN bN om UU : K)
    (hmN : mN = t * t + 2 * t - 1) (hbN : bN = 4 * t * (t * t + t - 1))
    (hom' : om = 1 - t * t) (hUU : UU = om * (h * h + 1) + 2 * mN * h)
    (dE eL eE fE sE pE bfS bfP r0E r1E r2E r3E aeS aeP zE qE gE : K)
    (hdE : dE = om * a * UU)
    (heL : eL = h * (om * om * (a * a) + bN) + om * om * a * (1 - h * h))
    (heE : eE = h * (eL + dE))
    (hfE : fE = om * om * (a * a) + bN - 2 * om * mN * a - 2 * om * om * a * h)
    (hsE : sE = t * (eE + fE) + mN * eL)
    (hpE : pE = mN * mN - 4 * t * t)
    (hbfS : bfS = bN * UU + om * fE)
    (hbfP : bfP = bN * fE)
    (hr0E : r0E = t * bfS + om * sE)
    (hr1E : r1E = 4 * t * t * bfP * UU + 4 * t * bfS * sE
      + pE * om * (om * om) * (a * a) * (UU * UU))
    (hr2E : r2E = 4 * t * bfP * sE + bfS * pE * (om * om) * (a * a) * UU)
    (hr3E : r3E = bfP * pE)
    (haeS : aeS = a * dE + eE)
    (haeP : aeP = a * eE)
    (hzE : zE = t * ((om * (t * (h * h) + 1) + 2 * mN * h) * (om * om) * (a * a)
      + 2 * (t - 1) * h * (mN * h + om) * (om * om) * a
      - (om * (h * h + t) + 2 * mN * t * h) * bN))
    (hqE : qE = (zE - aeS * (t - 1) * om) * (zE - aeS * (t - 1) * om)
      - 4 * aeP * ((t - 1) * (t - 1)) * (om * om) * om * a * UU)
    (hgE : gE = (r0E * (t - 1) - aeS * t * (t - 1) * om)
        * (2 * zE * t - aeS * t * (t - 1) * om - r0E * (t - 1))
      + r1E * ((t - 1) * (t - 1)) * om
      - 4 * (t * t) * ((t - 1) * (t - 1)) * (om * om) * om * a * UU * aeP) :
    fNumEval t h a =
      64 * (t * t) * ((t - 1) * (t - 1)) ^ 2 * (om * om) ^ 2 * om * (a * a) * (UU * UU)
          * (zE * zE) * (4 * (t * t) * (om * om) * om * (a * a) * (UU * UU) + r1E)
        + (-32) * t * ((t - 1) * (t - 1)) * (om * om) ^ 2 * (a * a) * (UU * UU)
          * zE * (zE * t + r0E * (t - 1)) * gE
        + 64 * (t * t) * ((t - 1) * (t - 1)) ^ 2 * (t - 1) * (om * om) ^ 2 * (om * om)
          * (a * a) * (UU * UU) * UU * r2E * zE
        + qE * (gE * gE - 16 * (t * t) * ((t - 1) * (t - 1)) * (t - 1) * (om * om) * UU * r2E * zE
          - 16 * (t * t) * ((t - 1) * (t - 1)) ^ 2 * (om * om) ^ 2 * om * (a * a) * (UU * UU) * UU * r3E)
        + 4 * (t * t) * ((t - 1) * (t - 1)) * om * UU * r3E * (qE * qE) := by
  subst hmN; subst hbN; subst hom'; subst hUU
  subst hdE; subst heL; subst heE; subst hfE; subst hsE; subst hpE
  subst hbfS; subst hbfP; subst hr0E; subst hr1E; subst hr2E; subst hr3E
  subst haeS; subst haeP; subst hzE; subst hqE; subst hgE
  dsimp only [fNumEval, fNumDAG]
  simp only [Int.cast_ofNat, Int.cast_one, Int.cast_neg, sq, mul_assoc]
private lemma extra_root_rat_eq (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 0)
    (t h a om UU mN bN dE eL eE fE sE pE bfS bfP r0E r1E r2E r3E aeS aeP zE qE gE : K)
    (ht0 : t ≠ 0) (htm1 : t - 1 ≠ 0) (hh0 : h ≠ 0) (ha0 : a ≠ 0)
    (hom : om ≠ 0) (hUU0 : UU ≠ 0)
    (hmN : mN = t * t + 2 * t - 1) (hbN : bN = 4 * t * (t * t + t - 1))
    (hom' : om = 1 - t * t) (hUU : UU = om * (h * h + 1) + 2 * mN * h)
    (hdE : dE = om * a * UU)
    (heL : eL = h * (om * om * (a * a) + bN) + om * om * a * (1 - h * h))
    (heE : eE = h * (eL + dE))
    (hfE : fE = om * om * (a * a) + bN - 2 * om * mN * a - 2 * om * om * a * h)
    (hsE : sE = t * (eE + fE) + mN * eL)
    (hpE : pE = mN * mN - 4 * t * t)
    (hbfS : bfS = bN * UU + om * fE)
    (hbfP : bfP = bN * fE)
    (hr0E : r0E = t * bfS + om * sE)
    (hr1E : r1E = 4 * t * t * bfP * UU + 4 * t * bfS * sE
      + pE * om * (om * om) * (a * a) * (UU * UU))
    (hr2E : r2E = 4 * t * bfP * sE + bfS * pE * (om * om) * (a * a) * UU)
    (hr3E : r3E = bfP * pE)
    (haeS : aeS = a * dE + eE)
    (haeP : aeP = a * eE)
    (hzE : zE = t * ((om * (t * (h * h) + 1) + 2 * mN * h) * (om * om) * (a * a)
      + 2 * (t - 1) * h * (mN * h + om) * (om * om) * a
      - (om * (h * h + t) + 2 * mN * t * h) * bN))
    (hqE : qE = (zE - aeS * (t - 1) * om) * (zE - aeS * (t - 1) * om)
      - 4 * aeP * ((t - 1) * (t - 1)) * (om * om) * om * a * UU)
    (hgE : gE = (r0E * (t - 1) - aeS * t * (t - 1) * om)
        * (2 * zE * t - aeS * t * (t - 1) * om - r0E * (t - 1))
      + r1E * ((t - 1) * (t - 1)) * om
      - 4 * (t * t) * ((t - 1) * (t - 1)) * (om * om) * om * a * UU * aeP)
    (m_v n_v b_v ell_v e_v f_v s_v p_v r0_v r1_v r2_v r3_v z_v q_v g_v : K)
    (hm_d : m_v = 2 * t / (1 - t ^ 2) - 1)
    (hn_d : n_v = m_v / (1 + m_v))
    (hb_d : b_v = (m_v * m_v - 1) / a)
    (hell_d : ell_v = (a + b_v - h + 1 / h) / (h + 1 / h + 2 * m_v))
    (he_d : e_v = h * (ell_v + 1))
    (hf_d : f_v = (ell_v - 1) / h)
    (hs_d : s_v = e_v + f_v + 2 * n_v * ell_v)
    (hp_d : p_v = n_v * n_v - 1)
    (hr0_d : r0_v = b_v + f_v + s_v)
    (hr1_d : r1_v = b_v * f_v + (b_v + f_v) * s_v + p_v)
    (hr2_d : r2_v = b_v * f_v * s_v + (b_v + f_v) * p_v)
    (hr3_d : r3_v = b_v * f_v * p_v)
    (hz_d : z_v = t * ((t * h * h + 2 * m_v * h + 1) * a + 2 * (t - 1) * h * (m_v * h + 1)
      - (h * h + 2 * m_v * t * h + t) * b_v) / ((t - 1) * (h * h + 2 * m_v * h + 1)))
    (hq_d : q_v = (z_v - (a + e_v)) ^ 2 / 4 - a * e_v)
    (hg_d : g_v = (r0_v - (a + e_v)) * (2 * z_v - (a + e_v) - r0_v) / 4 + r1_v - a * e_v) :
    z_v = zE / ((t - 1) * om * om * a * UU) ∧
    r0_v = r0E / (t * om * om * a * UU) ∧
    r1_v = r1E / (4 * t * t * om * om * om * a * a * UU * UU) ∧
    r2_v = r2E / (4 * t * t * om * om * om * om * a * a * a * UU * UU) ∧
    r3_v = r3E / (4 * t * t * om * om * om * a * a * UU) ∧
    q_v = qE / (4 * (t - 1) * (t - 1) * om ^ 4 * a * a * UU * UU) ∧
    g_v = gE / (4 * t * t * (t - 1) * (t - 1) * om ^ 4 * a * a * UU * UU) := by
  have hdE0 : dE ≠ 0 := by rw [hdE]; exact mul_ne_zero (mul_ne_zero hom ha0) hUU0
  have h1t_sq : 1 - t ^ 2 ≠ 0 := by rwa [sq, ← hom']
  have h1t_mul : 1 - t * t ≠ 0 := by rwa [← hom']
  have hm_eq : m_v = mN / om := by
    rw [hm_d, hmN, hom', show t ^ 2 = t * t by ring]
    field_simp [h1t_mul]; ring
  have hn_eq : n_v = mN / (2 * t) := by
    have h1m_eq : 1 + m_v = 2 * t / om := by
      rw [hm_eq, hmN, hom']; field_simp [h1t_mul]; ring
    rw [hn_d, h1m_eq, hm_eq]; field_simp [h2, ht0, hom]
  have hb_eq : b_v = bN / (om * om * a) := by
    rw [hb_d, hm_eq, hbN, hmN, hom']
    field_simp [ha0, h1t_mul]; ring
  have hden_uu : om * (h * h + 1) + 2 * mN * h ≠ 0 := by rwa [← hUU]
  have hell_eq : ell_v = eL / dE := by
    rw [hell_d, hb_eq, hm_eq, heL, hdE, hUU, hbN, hmN]
    field_simp [hh0, ha0, hom, hden_uu]; ring
  have he_eq : e_v = eE / dE := by
    rw [he_d, hell_eq, heE]; field_simp [hdE0]
  have hf_eq : f_v = fE / dE := by
    have hf_sub : eL - dE = h * fE := by rw [heL, hdE, hfE, hUU]; ring
    rw [hf_d, hell_eq]; field_simp [hh0, hdE0]; linear_combination hf_sub
  have hs_eq : s_v = sE / (t * dE) := by
    rw [hs_d, he_eq, hf_eq, hell_eq, hn_eq, hsE]; field_simp [h2, ht0, hdE0]
  have hp_eq : p_v = pE / (4 * t * t) := by
    rw [hp_d, hn_eq, hpE]; field_simp [h2, h4, ht0]; ring
  have hbfs_eq : b_v + f_v = bfS / (om * om * a * UU) := by
    rw [hb_eq, hf_eq, hbfS, hdE]; field_simp [hom, ha0, hUU0]
  have hbfp_eq : b_v * f_v = bfP / (om * om * om * a * a * UU) := by
    rw [hb_eq, hf_eq, hbfP, hdE]; field_simp [hom, ha0, hUU0]
  have hr0_eq : r0_v = r0E / (t * om * om * a * UU) := by
    rw [hr0_d, hbfs_eq, hs_eq, hr0E, hdE]; field_simp [ht0, hom, ha0, hUU0]
  have hr1_eq : r1_v = r1E / (4 * t * t * om * om * om * a * a * UU * UU) := by
    rw [hr1_d, hbfp_eq, hbfs_eq, hs_eq, hp_eq, hr1E, hdE]
    field_simp [h2, h4, ht0, hom, ha0, hUU0]
  have hr2_eq : r2_v = r2E / (4 * t * t * om * om * om * om * a * a * a * UU * UU) := by
    rw [hr2_d, hbfp_eq, hbfs_eq, hs_eq, hp_eq, hr2E, hdE]
    field_simp [h2, h4, ht0, hom, ha0, hUU0]
  have hr3_eq : r3_v = r3E / (4 * t * t * om * om * om * a * a * UU) := by
    rw [hr3_d, hbfp_eq, hp_eq, hr3E]; field_simp [h2, h4, ht0, hom, ha0, hUU0]
  have haes_eq : a + e_v = aeS / dE := by rw [he_eq, haeS]; field_simp [hdE0]
  have haep_eq : a * e_v = aeP / dE := by rw [he_eq, haeP]; field_simp [hdE0]
  have hz_eq : z_v = zE / ((t - 1) * om * om * a * UU) := by
    rw [hz_d, hb_eq, hm_eq, hzE]
    have hden_z : h * h + 2 * (mN / om) * h + 1 = UU / om := by
      rw [hUU]; field_simp [hom]; ring
    rw [hden_z]; field_simp [htm1, hom, ha0, hUU0]; ring
  have hq_eq : q_v = qE / (4 * (t - 1) * (t - 1) * om ^ 4 * a * a * UU * UU) := by
    rw [hq_d, hz_eq, haes_eq, haep_eq, hqE, hdE]
    field_simp [h2, h4, htm1, hom, ha0, hUU0]
  have hg_eq : g_v = gE / (4 * t * t * (t - 1) * (t - 1) * om ^ 4 * a * a * UU * UU) := by
    rw [hg_d, hr0_eq, haes_eq, hz_eq, hr1_eq, haep_eq, hgE, hdE]
    field_simp [h2, h4, ht0, htm1, hom, ha0, hUU0]
  exact ⟨hz_eq, hr0_eq, hr1_eq, hr2_eq, hr3_eq, hq_eq, hg_eq⟩
theorem extra_root_sq (h2 : (2 : K) ≠ 0) {t h a : K}
    (ht0 : t ≠ 0) (h1t : 1 - t ^ 2 ≠ 0) (ha0 : a ≠ 0)
    (hU0 : (1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h ≠ 0)
    (hh0 : h ≠ 0) :
    let (m, n, _) := parameters t
    let b := (m * m - 1) / a
    let ell := (a + b - h + 1 / h) / (h + 1 / h + 2 * m)
    let e := h * (ell + 1)
    let f := (ell - 1) / h
    let s := e + f + 2 * n * ell
    let p := n * n - 1
    let rest := (b + f + s, b * f + (b + f) * s + p, b * f * s + (b + f) * p, b * f * p)
    extraRoot t h a ^ 2 = qEval (quartic (a + e) (a * e) rest) (extraInput t h a) := by
  have htm1 : t - 1 ≠ 0 := by intro hc; apply h1t; rw [show t = 1 from sub_eq_zero.mp hc]; ring
  have htp1 : t + 1 ≠ 0 := by intro hc; apply h1t; rw [show t = -1 from eq_neg_of_add_eq_zero_left hc]; ring
  have h4 := four_ne_zero h2
  have h8 := eight_ne_zero h2
  have h64 : (64 : K) ≠ 0 := by rw [show (64 : K) = 8 * 8 by norm_num]; exact mul_ne_zero h8 h8
  have hom : 1 - t * t ≠ 0 := by rwa [← sq]
  have hpoly := extra_root_poly_id (R := K) t h a
  dsimp only [extraRoot, extraInput, parameters]
  have hdenR : (8 * t ^ 2 * (t - 1) ^ 8 * (t + 1) ^ 5 * a ^ 3
        * ((1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h) ^ 3) ^ 2 * (1 - t * t) ^ 2
      = 64 * t ^ 4 * (t - 1) ^ 6 * (1 - t * t) ^ 12 * a ^ 6
        * ((1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h) ^ 6 := by ring
  have hdenR0 : 8 * t ^ 2 * (t - 1) ^ 8 * (t + 1) ^ 5 * a ^ 3
        * ((1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8
      (pow_ne_zero 2 ht0)) (pow_ne_zero 8 htm1)) (pow_ne_zero 5 htp1))
      (pow_ne_zero 3 ha0)) (pow_ne_zero 3 hU0)
  have hlhs : (eval3 t h a extraRootGrid / (8 * t ^ 2 * (t - 1) ^ 8 * (t + 1) ^ 5 * a ^ 3
        * ((1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h) ^ 3)) ^ 2
      = ((1 - t * t) * eval3 t h a extraRootGrid) * ((1 - t * t) * eval3 t h a extraRootGrid)
        / (64 * t ^ 4 * (t - 1) ^ 6 * (1 - t * t) ^ 12 * a ^ 6
          * ((1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h) ^ 6) := by
    rw [div_pow, ← hdenR]; field_simp [hdenR0, hom]
  rw [hlhs, ← hpoly, qEval_quartic h2]
  have hU_m : (1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h
      = (1 - t * t) * (h * h + 1) + 2 * (t * t + 2 * t - 1) * h := by ring
  let om := 1 - t * t
  let UU := (1 - t ^ 2) * (h ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h
  let mN := t * t + 2 * t - 1
  let bN := 4 * t * (t * t + t - 1)
  let dE := om * a * UU
  let eL := h * (om * om * (a * a) + bN) + om * om * a * (1 - h * h)
  let eE := h * (eL + dE)
  let fE := om * om * (a * a) + bN - 2 * om * mN * a - 2 * om * om * a * h
  let sE := t * (eE + fE) + mN * eL
  let pE := mN * mN - 4 * t * t
  let bfS := bN * UU + om * fE
  let bfP := bN * fE
  let r0E := t * bfS + om * sE
  let r1E := 4 * t * t * bfP * UU + 4 * t * bfS * sE + pE * om * (om * om) * (a * a) * (UU * UU)
  let r2E := 4 * t * bfP * sE + bfS * pE * (om * om) * (a * a) * UU
  let r3E := bfP * pE
  let aeS := a * dE + eE
  let aeP := a * eE
  let zE := t * ((om * (t * (h * h) + 1) + 2 * mN * h) * (om * om) * (a * a)
    + 2 * (t - 1) * h * (mN * h + om) * (om * om) * a
    - (om * (h * h + t) + 2 * mN * t * h) * bN)
  let qE := (zE - aeS * (t - 1) * om) * (zE - aeS * (t - 1) * om)
    - 4 * aeP * ((t - 1) * (t - 1)) * (om * om) * om * a * UU
  let gE := (r0E * (t - 1) - aeS * t * (t - 1) * om)
      * (2 * zE * t - aeS * t * (t - 1) * om - r0E * (t - 1))
    + r1E * ((t - 1) * (t - 1)) * om
    - 4 * (t * t) * ((t - 1) * (t - 1)) * (om * om) * om * a * UU * aeP
  obtain ⟨hz, hr0, hr1, hr2, hr3, hq, hg⟩ :=
    extra_root_rat_eq h2 h4 t h a om UU mN bN dE eL eE fE sE pE bfS bfP
      r0E r1E r2E r3E aeS aeP zE qE gE ht0 htm1 hh0 ha0 hom hU0
      rfl rfl rfl hU_m rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hDF := fNumEval_eq_dag t h a mN bN om UU rfl rfl rfl hU_m
    dE eL eE fE sE pE bfS bfP r0E r1E r2E r3E aeS aeP zE qE gE
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  dsimp only at hz hr0 hr1 hr2 hr3 hq hg ⊢
  rw [hq, hg, hz, hr0, hr1, hr2, hr3, hDF]
  exact extra_root_cancel h4 h64 t (t - 1) om a UU zE qE gE r0E r1E r2E r3E
    ht0 htm1 hom ha0 hU0
section ProductsAndMain
variable {K : Type*} [Field K]
private theorem products_identities_gen (h2 : (2 : K) ≠ 0)
    (C x y z w m n N p vp tangent X Y slope sx sy chord q ord r a g u v : K)
    (hy : y ^ 2 = x * (x + 1) * (x + C))
    (hP : vp ^ 2 = p * (p + 1) * (p + C))
    (hH : (m * n * N) ^ 2 = N * (N + 1) * (N + C))
    (hN : N = n ^ 2 - 1)
    (hr_sq : r ^ 2 = 1 + p)
    (_hr_def : r = w / (2 * z))
    (htan : tangent = (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y))
    (hX_def : X = abscissa C x x tangent)
    (hY_def : Y = tangent * (x - X) - y)
    (hsl_def : slope = (Y - m * n * N) / (X - N))
    (hsx_def : sx = abscissa C X N slope)
    (hsy_def : sy = slope * (N - sx) - m * n * N)
    (hch_def : chord = (vp + sy) / (p - sx))
    (hq_def : q = abscissa C p sx chord)
    (hord_def : ord = chord * (p - q) - vp)
    (ha_def : a = (vp - chord * (p + 0)) * (y / (x + 0) - tangent) / (m * n * N - slope * (N + 0)))
    (hg_def : g = n * ((vp - chord * (p + 1)) * (y / (x + 1) - tangent) / (m * n * N - slope * (N + 1))) / r)
    (hu_def : u = ord / (q * g))
    (hv_def : v = vp / (p * r))
    (hy0 : y ≠ 0) (hXN : X - N ≠ 0) (hpsx : p - sx ≠ 0)
    (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0)
    (hms0 : m * n * N - slope * N ≠ 0) (hms1 : m * n * N - slope * (N + 1) ≠ 0)
    (hr0 : r ≠ 0) (hq0 : q ≠ 0) (hp0 : p ≠ 0) (hg0 : g ≠ 0) :
    a ^ 2 * N = p * q ∧
    r ^ 2 = 1 + p ∧
    g ^ 2 = 1 + q ∧
    u ^ 2 * q = q + C ∧
    v ^ 2 * p = p + C := by
  have hXY : Y ^ 2 = X * (X + 1) * (X + C) := by
    rw [hY_def, hX_def, htan]; exact double_on_curve h2 hy hy0
  have hS : sy ^ 2 = sx * (sx + 1) * (sx + C) := by
    have h := add_on_curve hXY hH (sub_ne_zero.mp hXN)
    dsimp only at h
    have hslope : (m * n * N - Y) / (N - X) = slope := by
      rw [hsl_def]
      have h2' : N - X ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hXN))
      field_simp [hXN, h2']; ring
    rw [hslope, ← hsx_def] at h
    have hsy' : slope * (X - sx) - Y = sy := by
      rw [hsy_def, hsl_def]; field_simp [hXN]; ring
    rwa [hsy'] at h
  have hSneg : (-sy) ^ 2 = sx * (sx + 1) * (sx + C) := by rwa [neg_sq]
  have hQ : ord ^ 2 = q * (q + 1) * (q + C) := by
    have h := add_on_curve hP hSneg (sub_ne_zero.mp hpsx)
    dsimp only at h
    have hslope : (-sy - vp) / (sx - p) = chord := by
      rw [hch_def]
      have h2' : sx - p ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hpsx))
      field_simp [hpsx, h2']; ring
    rw [hslope, ← hq_def, ← hord_def] at h
    exact h
  have hT_sq (k : K) (hk : k = 0 ∨ k = 1) :
      (y / (x + k) - tangent) ^ 2 = X + k := by
    have hxk : x + k ≠ 0 := by rcases hk with rfl | rfl <;> simp [hx0, hx1]
    have ht := tangent_abscissa h2 k hy hy0
      (by rcases hk with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    dsimp only at ht
    rw [← htan, ← hX_def] at ht
    have : ((y - tangent * (x + k)) / (x + k)) ^ 2 = X + k := by
      rw [div_pow, ht, mul_div_cancel_left₀ _ (pow_ne_zero 2 hxk)]
    convert this using 2; field_simp [hxk]
  have hC1_sq (k : K) (hk : k = 0 ∨ k = 1) :
      (m * n * N - slope * (N + k)) ^ 2 = (X + k) * (N + k) * (sx + k) := by
    have h := chord_abscissa (C := C) (x := X) (u := N) (slope := slope)
      (b := m * n * N - slope * N) k
      (by have : slope * X + (m * n * N - slope * N) = Y := by
            rw [hsl_def]; field_simp [hXN]; ring
          rw [this]; exact hXY)
      (by have : slope * N + (m * n * N - slope * N) = m * n * N := by ring
          rw [this]; exact hH)
      (sub_ne_zero.mp hXN) (by rcases hk with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    rw [← hsx_def] at h
    have : m * n * N - slope * N - slope * k = m * n * N - slope * (N + k) := by ring
    rwa [this] at h
  have hC2_sq (k : K) (hk : k = 0 ∨ k = 1) :
      (vp - chord * (p + k)) ^ 2 = (p + k) * (sx + k) * (q + k) := by
    have h := chord_abscissa (C := C) (x := p) (u := sx) (slope := chord)
      (b := vp - chord * p) k
      (by have : chord * p + (vp - chord * p) = vp := by ring
          rw [this]; exact hP)
      (by have : chord * sx + (vp - chord * p) = -sy := by
            rw [hch_def]; field_simp [hpsx]; ring
          rw [this]; exact hSneg)
      (sub_ne_zero.mp hpsx) (by rcases hk with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    rw [← hq_def] at h
    have : vp - chord * p - chord * k = vp - chord * (p + k) := by ring
    rwa [this] at h
  have hN0 : N ≠ 0 := by
    intro hc; have h := hC1_sq 0 (Or.inl rfl); simp only [add_zero] at h
    exact hms0 (sq_eq_zero_iff.mp (by rw [h, hc, mul_zero, zero_mul]))
  have hN1 : N + 1 ≠ 0 := by
    intro hc; have h := hC1_sq 1 (Or.inr rfl)
    exact hms1 (sq_eq_zero_iff.mp (by rw [h, hc, mul_zero, zero_mul]))
  have hX0 : X ≠ 0 := by
    intro hc; have h := hC1_sq 0 (Or.inl rfl); simp only [add_zero] at h
    exact hms0 (sq_eq_zero_iff.mp (by rw [h, hc, zero_mul, zero_mul]))
  have hX1 : X + 1 ≠ 0 := by
    intro hc; have h := hC1_sq 1 (Or.inr rfl)
    exact hms1 (sq_eq_zero_iff.mp (by rw [h, hc, zero_mul, zero_mul]))
  have hsx0 : sx ≠ 0 := by
    intro hc; have h := hC1_sq 0 (Or.inl rfl); simp only [add_zero] at h
    exact hms0 (sq_eq_zero_iff.mp (by rw [h, hc, mul_zero]))
  have hsx1 : sx + 1 ≠ 0 := by
    intro hc; have h := hC1_sq 1 (Or.inr rfl)
    exact hms1 (sq_eq_zero_iff.mp (by rw [h, hc, mul_zero]))
  have ha_sq : a ^ 2 * N = p * q := by
    rw [ha_def, div_pow, mul_pow, hC2_sq 0 (Or.inl rfl), hT_sq 0 (Or.inl rfl), hC1_sq 0 (Or.inl rfl)]
    simp only [add_zero]
    field_simp [hX0, hN0, hsx0]
  have hg_sq : g ^ 2 = 1 + q := by
    rw [hg_def, div_pow, mul_pow, div_pow, mul_pow, hr_sq,
      hC2_sq 1 (Or.inr rfl), hT_sq 1 (Or.inr rfl), hC1_sq 1 (Or.inr rfl)]
    have hN1_eq : N + 1 = n ^ 2 := by rw [hN]; ring
    have hp1 : 1 + p ≠ 0 := by rw [← hr_sq]; exact pow_ne_zero 2 hr0
    have hn0 : n ≠ 0 := by intro hc; rw [hc] at hN1_eq; apply hN1; rw [hN1_eq]; ring
    rw [hN1_eq]; field_simp [hX1, hn0, hsx1, hp1]; ring
  have hu_sq : u ^ 2 * q = q + C := by
    rw [hu_def, div_pow, mul_pow, hg_sq, hQ]
    have hq1 : 1 + q ≠ 0 := by rw [← hg_sq]; exact pow_ne_zero 2 hg0
    field_simp [hq0, hq1]; ring
  have hv_sq : v ^ 2 * p = p + C := by
    rw [hv_def, div_pow, mul_pow, hr_sq, hP]
    have hp1 : 1 + p ≠ 0 := by rw [← hr_sq]; exact pow_ne_zero 2 hr0
    field_simp [hp0, hp1]; ring
  exact ⟨ha_sq, hr_sq, hg_sq, hu_sq, hv_sq⟩
private theorem sextuple_relations (h2 : (2 : K) ≠ 0)
    (m n C p q a r g u v b c d ell total delta e f : K)
    (hm0 : m ≠ 0) (h1m : 1 + m ≠ 0) (hn_def : n = m / (1 + m))
    (hC_def : C = (m ^ 2 - 1) * (n ^ 2 - 1))
    (ha0 : a ≠ 0) (hq0 : q ≠ 0) (hp0 : p ≠ 0)
    (hellp1 : ell + 1 ≠ 0) (hellm1 : ell - 1 ≠ 0)
    (ha_sq : a ^ 2 * (n ^ 2 - 1) = p * q)
    (hr_sq : r ^ 2 = 1 + p) (hg_sq : g ^ 2 = 1 + q)
    (hu_sq : u ^ 2 * q = q + C) (hv_sq : v ^ 2 * p = p + C)
    (hb_def : b = (m ^ 2 - 1) / a) (hc_def : c = p / a) (hd_def : d = q / a)
    (hell_def : ell = (a + b - c - d) / (2 * (m - n)))
    (htot_def : total = a + b - 2 * m * ell)
    (hdel_def : delta = r * g * u * v / (m * n))
    (he_def : e = (total + delta) / 2) (hf_def : f = (total - delta) / 2) :
    (a * b = m ^ 2 - 1) ∧ (a * c = p) ∧ (a * d = q) ∧ (c * d = n ^ 2 - 1) ∧
    (1 + b * c = u ^ 2) ∧ (1 + b * d = v ^ 2) ∧ (r ^ 2 = 1 + a * c) ∧ (g ^ 2 = 1 + a * d) ∧
    (a + b = total + 2 * m * ell) ∧ (c + d = total + 2 * n * ell) ∧
    (e + f = total) ∧ (e * f = ell ^ 2 - 1) ∧
    (1 + a * e + b * e + a * b * e ^ 2 = (e * m + ell) ^ 2) ∧
    (1 + a * f + b * f + a * b * f ^ 2 = (f * m + ell) ^ 2) ∧
    (1 + c * e + d * e + c * d * e ^ 2 = (e * n + ell) ^ 2) ∧
    (1 + c * f + d * f + c * d * f ^ 2 = (f * n + ell) ^ 2) ∧
    (((sym5 a b c d e).1 - (sym5 a b c d e).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d e).2.1 + (sym5 a b c d e).2.2.2.1)) ∧
    (((sym5 a b c d f).1 - (sym5 a b c d f).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d f).2.1 + (sym5 a b c d f).2.2.2.1)) := by
  have h4 := four_ne_zero h2
  have hn0 : n ≠ 0 := by rw [hn_def]; exact div_ne_zero hm0 h1m
  have hmn : m - n ≠ 0 := by
    rw [hn_def]
    have : m - m / (1 + m) = m ^ 2 / (1 + m) := by field_simp [h1m]; ring
    rw [this]; exact div_ne_zero (pow_ne_zero 2 hm0) h1m
  have hab : a * b = m ^ 2 - 1 := by rw [hb_def]; field_simp [ha0]
  have hac : a * c = p := by rw [hc_def]; field_simp [ha0]
  have had : a * d = q := by rw [hd_def]; field_simp [ha0]
  have hcd : c * d = n ^ 2 - 1 := by rw [hc_def, hd_def]; field_simp [ha0]; linear_combination -ha_sq
  have hbc : 1 + b * c = u ^ 2 := by
    have : (1 + b * c) * q = u ^ 2 * q := by
      rw [hu_sq, hb_def, hc_def, hC_def]; field_simp [ha0]
      linear_combination (-(m ^ 2 - 1)) * ha_sq
    exact mul_right_cancel₀ hq0 this
  have hbd : 1 + b * d = v ^ 2 := by
    have : (1 + b * d) * p = v ^ 2 * p := by
      rw [hv_sq, hb_def, hd_def, hC_def]; field_simp [ha0]
      linear_combination (-(m ^ 2 - 1)) * ha_sq
    exact mul_right_cancel₀ hp0 this
  have hr2 : r ^ 2 = 1 + a * c := by rwa [hac]
  have hg2 : g ^ 2 = 1 + a * d := by rwa [had]
  have hsum_ab : a + b = total + 2 * m * ell := by rw [htot_def]; ring
  have hsum_cd : c + d = total + 2 * n * ell := by rw [htot_def, hell_def]; field_simp [h2, hmn]; ring
  have hef_sum : e + f = total := by rw [he_def, hf_def]; field_simp [h2]; ring
  have hdelta_prod : delta ^ 2 = (1 + a * c) * (1 + a * d) * (1 + b * c) * (1 + b * d) / (m * n) ^ 2 := by
    rw [hdel_def, div_pow, mul_pow, mul_pow, mul_pow, hr2, hg2, ← hbc, ← hbd]
  have hcross_eq : (1 + a * c) * (1 + a * d) * (1 + b * c) * (1 + b * d)
      = 1 + (a + b) * (c + d) + (a * b) * ((c + d) ^ 2 - 2 * (c * d))
        + (c * d) * (a + b) ^ 2 + (a * b) * (c * d) * (a + b) * (c + d) + ((a * b) * (c * d)) ^ 2 := by
    ring
  have hef_prod : e * f = ell ^ 2 - 1 := by
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    have h1 : (m * n) ^ 2 * delta ^ 2 = (1 + a * c) * (1 + a * d) * (1 + b * c) * (1 + b * d) := by
      rw [hdelta_prod]; field_simp [hmn0]
    have h2' : delta ^ 2 = total ^ 2 - 4 * e * f := by rw [he_def, hf_def]; field_simp [h2, h4]; ring
    rw [hcross_eq, hsum_ab, hsum_cd, hab, hcd] at h1
    have hkey : (m * n) ^ 2 * (total ^ 2 - 4 * e * f)
        = (m * n) ^ 2 * (total ^ 2 - 4 * (ell ^ 2 - 1)) := by
      rw [← h2', h1, hn_def]; field_simp [h1m]; ring
    have h4eq : total ^ 2 - 4 * e * f = total ^ 2 - 4 * (ell ^ 2 - 1) :=
      mul_left_cancel₀ (pow_ne_zero 2 hmn0) hkey
    have : 4 * (e * f - (ell ^ 2 - 1)) = 0 := by linear_combination -h4eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h4)
  have hm_ab := mark_identities m ell e f hef_prod
  have hm_cd := mark_identities n ell e f hef_prod
  have hab_e : 1 + a * e + b * e + a * b * e ^ 2 = (e * m + ell) ^ 2 := by
    have h := hm_ab.2.1; rw [hef_sum, ← hsum_ab, ← hab] at h; linear_combination h
  have hab_f : 1 + a * f + b * f + a * b * f ^ 2 = (f * m + ell) ^ 2 := by
    have h := hm_ab.2.2; rw [hef_sum, ← hsum_ab, ← hab] at h; linear_combination h
  have hcd_e : 1 + c * e + d * e + c * d * e ^ 2 = (e * n + ell) ^ 2 := by
    have h := hm_cd.2.1; rw [hef_sum, ← hsum_cd, ← hcd] at h; linear_combination h
  have hcd_f : 1 + c * f + d * f + c * d * f ^ 2 = (f * n + ell) ^ 2 := by
    have h := hm_cd.2.2; rw [hef_sum, ← hsum_cd, ← hcd] at h; linear_combination h
  have he_ne : e ≠ 0 := by
    intro hc; rw [hc, zero_mul] at hef_prod
    rcases mul_eq_zero.mp (show (ell - 1) * (ell + 1) = 0 by linear_combination -hef_prod) with h' | h'
    · exact hellm1 h'
    · exact hellp1 h'
  have hf_ne : f ≠ 0 := by
    intro hc; rw [hc, mul_zero] at hef_prod
    rcases mul_eq_zero.mp (show (ell - 1) * (ell + 1) = 0 by linear_combination -hef_prod) with h' | h'
    · exact hellm1 h'
    · exact hellp1 h'
  have hfive_e : ((sym5 a b c d e).1 - (sym5 a b c d e).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d e).2.1 + (sym5 a b c d e).2.2.2.1) := by
    have hsplit : ((sym5 a b c d e).1 - (sym5 a b c d e).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 a b c d e).2.1 + (sym5 a b c d e).2.2.2.1)
        = (((a + b) + (c + d) + e) - (a * b) * (c * d) * e) ^ 2
          - 4 * (1 + ((a * b) + (a + b) * (c + d) + (c * d) + ((a + b) + (c + d)) * e)
            + ((a * b) * (c * d) + ((a * b) * (c + d) + (c * d) * (a + b)) * e)) := by
      dsimp only [sym5]; ring
    have hf_eq : f = (ell ^ 2 - 1) / e := by field_simp [he_ne]; linear_combination hef_prod
    apply sub_eq_zero.mp
    rw [hsplit, hab, hcd, hsum_ab, hsum_cd, ← hef_sum, hf_eq, hn_def]
    field_simp [h1m, he_ne]; ring
  have hfive_f : ((sym5 a b c d f).1 - (sym5 a b c d f).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d f).2.1 + (sym5 a b c d f).2.2.2.1) := by
    have hsplit : ((sym5 a b c d f).1 - (sym5 a b c d f).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 a b c d f).2.1 + (sym5 a b c d f).2.2.2.1)
        = (((a + b) + (c + d) + f) - (a * b) * (c * d) * f) ^ 2
          - 4 * (1 + ((a * b) + (a + b) * (c + d) + (c * d) + ((a + b) + (c + d)) * f)
            + ((a * b) * (c * d) + ((a * b) * (c + d) + (c * d) * (a + b)) * f)) := by
      dsimp only [sym5]; ring
    have he_eq : e = (ell ^ 2 - 1) / f := by field_simp [hf_ne]; linear_combination hef_prod
    apply sub_eq_zero.mp
    rw [hsplit, hab, hcd, hsum_ab, hsum_cd, ← hef_sum, he_eq, hn_def]
    field_simp [h1m, hf_ne]; ring
  exact ⟨hab, hac, had, hcd, hbc, hbd, hr2, hg2, hsum_ab, hsum_cd, hef_sum, hef_prod,
    hab_e, hab_f, hcd_e, hcd_f, hfive_e, hfive_f⟩
private lemma lastMark_sq (h2 : (2 : K) ≠ 0) (i j k partner h ell root mks : K)
    (hfive : ((sym5 i j k partner h).1 - (sym5 i j k partner h).2.2.2.2) ^ 2
      - 4 * (1 + (sym5 i j k partner h).2.1 + (sym5 i j k partner h).2.2.2.1) = 0)
    (hmks : mks ^ 2 = (1 + i * j) * (1 + i * k))
    (hroot : root ^ 2 = 1 + j * k)
    (hlin : (h * root + ell) ^ 2 = (1 + j * h) * (1 + k * h))
    (hden1 : mks ≠ 0) (hden2 : root ≠ 0) (hden3 : h * root + ell ≠ 0) :
    lastMark i j k partner h ell root mks ^ 2 = 1 + i * h := by
  have h4 := four_ne_zero h2
  have hfive' : ((sym5 i j k h partner).1 - (sym5 i j k h partner).2.2.2.2) ^ 2
      - 4 * (1 + (sym5 i j k h partner).2.1 + (sym5 i j k h partner).2.2.2.1) = 0 := by
    have hsym : sym5 i j k h partner = sym5 i j k partner h := by dsimp only [sym5]; ext <;> ring
    rwa [hsym]
  have hd := derivative_sq i j k h partner
  dsimp only at hd
  rw [hfive', mul_zero, sub_zero] at hd
  have hd' : derivative i j k h partner ^ 2
      = 16 * ((1 + i * j) * (1 + i * k)) * (1 + j * k)
        * ((1 + j * h) * (1 + k * h)) * (1 + i * h) := by linear_combination hd
  dsimp only [lastMark]
  have hden3' : root * h + ell ≠ 0 := by rwa [mul_comm]
  rw [div_pow, mul_pow, mul_pow, mul_pow, hd', ← hmks, ← hroot, ← hlin]
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  rw [show (4 : K) ^ 2 = 16 by norm_num]
  field_simp [h4, h16, hden1, hden2, hden3, hden3']
private lemma five_perm_eq (a b c d h : K) :
    (((sym5 a c d b h).1 - (sym5 a c d b h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 a c d b h).2.1 + (sym5 a c d b h).2.2.2.1)
      = ((sym5 a b c d h).1 - (sym5 a b c d h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 a b c d h).2.1 + (sym5 a b c d h).2.2.2.1)) ∧
    (((sym5 b c d a h).1 - (sym5 b c d a h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 b c d a h).2.1 + (sym5 b c d a h).2.2.2.1)
      = ((sym5 a b c d h).1 - (sym5 a b c d h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 a b c d h).2.1 + (sym5 a b c d h).2.2.2.1)) ∧
    (((sym5 c a b d h).1 - (sym5 c a b d h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 c a b d h).2.1 + (sym5 c a b d h).2.2.2.1)
      = ((sym5 a b c d h).1 - (sym5 a b c d h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 a b c d h).2.1 + (sym5 a b c d h).2.2.2.1)) ∧
    (((sym5 d a b c h).1 - (sym5 d a b c h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 d a b c h).2.1 + (sym5 d a b c h).2.2.2.1)
      = ((sym5 a b c d h).1 - (sym5 a b c d h).2.2.2.2) ^ 2
        - 4 * (1 + (sym5 a b c d h).2.1 + (sym5 a b c d h).2.2.2.1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [sym5]; ring)
private theorem extra_section_on_curve (h2 : (2 : K) ≠ 0)
    (t m n a b c d ell total u_e v_e : K)
    (ht0 : t ≠ 0) (h1t : 1 - t ^ 2 ≠ 0) (ha0 : a ≠ 0)
    (hellp1 : ell + 1 ≠ 0) (hellm1 : ell - 1 ≠ 0)
    (hm_def : m = (parameters t).1) (hn_def : n = (parameters t).2.1)
    (hab : a * b = m ^ 2 - 1) (hcd : c * d = n ^ 2 - 1)
    (hsum_ab : a + b = total + 2 * m * ell) (hsum_cd : c + d = total + 2 * n * ell)
    (huv_prod : u_e * v_e = ell ^ 2 - 1) (huv_sum : u_e + v_e = total)
    (hU0 : (1 - t ^ 2) * ((u_e / (ell + 1)) ^ 2 + 1)
      + 2 * (t ^ 2 + 2 * t - 1) * (u_e / (ell + 1)) ≠ 0)
    (hex0 : extraRoot t (u_e / (ell + 1)) a ≠ 0) :
    let hh := u_e / (ell + 1)
    let F := quartic (a + u_e) (a * u_e) (sym4 b c d v_e)
    let (A, B, _, _) := coefficients (sym6 a b c d u_e v_e)
    let (px, py) := difference F (extraInput t hh a) (extraRoot t hh a)
    py ^ 2 = px ^ 3 + A * px + B := by
  have hu_ne : u_e ≠ 0 := by
    intro hc; rw [hc, zero_mul] at huv_prod
    rcases mul_eq_zero.mp (show (ell - 1) * (ell + 1) = 0 by linear_combination -huv_prod) with h' | h'
    · exact hellm1 h'
    · exact hellp1 h'
  have hh0 : u_e / (ell + 1) ≠ 0 := div_ne_zero hu_ne hellp1
  have hsq := extra_root_sq h2 ht0 h1t ha0 hU0 hh0
  have hb_back : (m * m - 1) / a = b := by field_simp [ha0]; linear_combination -hab
  have hell_back : (a + b - u_e / (ell + 1) + 1 / (u_e / (ell + 1)))
      / (u_e / (ell + 1) + 1 / (u_e / (ell + 1)) + 2 * m) = ell := by
    have hden : u_e / (ell + 1) + 1 / (u_e / (ell + 1)) + 2 * m ≠ 0 := by
      have hfac : (u_e / (ell + 1)) * (1 - t ^ 2) * (u_e / (ell + 1) + 1 / (u_e / (ell + 1)) + 2 * m)
          = (1 - t ^ 2) * ((u_e / (ell + 1)) ^ 2 + 1)
            + 2 * (t ^ 2 + 2 * t - 1) * (u_e / (ell + 1)) := by
        rw [hm_def]; dsimp only [parameters]; field_simp [hh0, h1t]; ring
      intro hc; rw [hc, mul_zero] at hfac; exact hU0 hfac.symm
    rw [div_eq_iff hden]
    have hinv : 1 / (u_e / (ell + 1)) = (ell + 1) / u_e := by field_simp [hu_ne, hellp1]
    rw [hinv]
    have hstep1 : u_e = (ell + 1) * (u_e / (ell + 1)) := by field_simp [hellp1]
    have hstep2 : v_e = (ell - 1) * ((ell + 1) / u_e) := by field_simp [hu_ne]; linear_combination huv_prod
    have hsum_ab' : a + b = u_e + v_e + 2 * m * ell := by rw [huv_sum, hsum_ab]
    rw [hsum_ab', hstep1, hstep2]; field_simp [hu_ne, hellp1]; ring
  have he_back : (u_e / (ell + 1)) * (ell + 1) = u_e := by field_simp [hellp1]
  have hf_back : (ell - 1) / (u_e / (ell + 1)) = v_e := by
    field_simp [hu_ne, hellp1]; linear_combination -huv_prod
  have hrest_eq : (b + v_e + (u_e + v_e + 2 * n * ell),
      b * v_e + (b + v_e) * (u_e + v_e + 2 * n * ell) + (n * n - 1),
      b * v_e * (u_e + v_e + 2 * n * ell) + (b + v_e) * (n * n - 1),
      b * v_e * (n * n - 1)) = sym4 b c d v_e := by
    have hcd_s : c + d = u_e + v_e + 2 * n * ell := by rw [huv_sum, hsum_cd]
    have hcd_p : c * d = n * n - 1 := by simpa [sq] using hcd
    rw [← hcd_s, ← hcd_p]; dsimp only [sym4]; ext <;> ring
  dsimp only at hsq
  rw [← hm_def, ← hn_def, hb_back, hell_back, he_back, hf_back, hrest_eq] at hsq
  have hinv := quartic_invariants_sym6 h2 a u_e b c d v_e
  have hperm : sym6 a u_e b c d v_e = sym6 a b c d u_e v_e := by dsimp only [sym6]; ext <;> ring
  rw [hperm] at hinv
  have hinv' : qInvariants (quartic (a + u_e) (a * u_e) (sym4 b c d v_e)) =
      (1 ^ 4 * (coefficients (sym6 a b c d u_e v_e)).1,
       1 ^ 6 * (coefficients (sym6 a b c d u_e v_e)).2.1) := by
    simpa only [one_pow, one_mul] using hinv
  exact difference_on_curve h2 hsq hex0 one_ne_zero hinv'
private theorem quad_section_on_curve (h2 : (2 : K) ≠ 0)
    (a b c d e f n ell total : K)
    (hcd : c * d = n ^ 2 - 1) (hsum_cd : c + d = total + 2 * n * ell)
    (hef_sum : e + f = total) (hef_prod : e * f = ell ^ 2 - 1)
    (hv : (a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2 ≠ 0) :
    let (A, B, _, _) := coefficients (sym6 a b c d e f)
    let (px, py) := difference (quartic (a + b) (a * b) (sym4 c d e f)) 0
      ((a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2)
    py ^ 2 = px ^ 3 + A * px + B := by
  have h4 := four_ne_zero h2
  have hrest : (sym4 c d e f).2.1 = (sym4 c d e f).1 ^ 2 / 4 - 1 - (sym4 c d e f).2.2.2 := by
    dsimp only [sym4]
    rw [show c + d + e + f = (c + d) + (e + f) by ring,
      show c * d + c * e + c * f + d * e + d * f + e * f = c * d + (c + d) * (e + f) + e * f by ring,
      show c * d * e * f = (c * d) * (e * f) by ring, hcd, hsum_cd, hef_sum, hef_prod]
    field_simp [h2, h4]; ring
  have hq0_sq : ((a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2) ^ 2
      = qEval (quartic (a + b) (a * b) (sym4 c d e f)) 0 := by
    have h := quartic_zero_sq h2 (a := a + b) (b := a * b)
      (s := (sym4 c d e f).1) (v := (sym4 c d e f).2.2.1) (p := (sym4 c d e f).2.2.2)
    dsimp only at h; rw [← hrest] at h; rw [h]; dsimp only [sym4]; field_simp [h2, h4]; ring
  have hinv' : qInvariants (quartic (a + b) (a * b) (sym4 c d e f)) =
      (1 ^ 4 * (coefficients (sym6 a b c d e f)).1,
       1 ^ 6 * (coefficients (sym6 a b c d e f)).2.1) := by
    simpa only [one_pow, one_mul] using quartic_invariants_sym6 h2 a b c d e f
  exact difference_on_curve h2 hq0_sq hv one_ne_zero hinv'
private theorem chart_section_on_curve (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b c d e_rem u_add : K)
    (hfive : ((sym5 a b c d e_rem).1 - (sym5 a b c d e_rem).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d e_rem).2.1 + (sym5 a b c d e_rem).2.2.2.1))
    (hv : (quintuple (sym5 a b c d e_rem) u_add).2 ≠ 0) :
    let (A, B, X, Y) := coefficients (sym6 a b c d e_rem u_add)
    let chart : K × K × K × K × K := (-(3 * X ^ 2 + 4 * A), 8 * Y, -6 * X, 0, 1)
    let (zu, vu) := quintuple (sym5 a b c d e_rem) u_add
    let (px, py) := difference chart zu vu 6
    py ^ 2 = px ^ 3 + A * px + B := by
  have h4 := four_ne_zero h2
  have hd_eq : (sym5 a b c d e_rem).2.2.2.1
      = ((sym5 a b c d e_rem).1 - (sym5 a b c d e_rem).2.2.2.2) ^ 2 / 4 - 1
        - (sym5 a b c d e_rem).2.1 := by
    field_simp [h2, h4]; linear_combination -hfive
  have hchart := quintuple_on_chart h2 (sym5 a b c d e_rem).1 (sym5 a b c d e_rem).2.1
    (sym5 a b c d e_rem).2.2.1 (sym5 a b c d e_rem).2.2.2.2 u_add
  dsimp only at hchart
  have h5eq : ((sym5 a b c d e_rem).1, (sym5 a b c d e_rem).2.1, (sym5 a b c d e_rem).2.2.1,
      ((sym5 a b c d e_rem).1 - (sym5 a b c d e_rem).2.2.2.2) ^ 2 / 4 - 1 - (sym5 a b c d e_rem).2.1,
      (sym5 a b c d e_rem).2.2.2.2) = sym5 a b c d e_rem := by rw [← hd_eq]
  have h6eq : ((sym5 a b c d e_rem).1 + u_add,
      (sym5 a b c d e_rem).2.1 + (sym5 a b c d e_rem).1 * u_add,
      (sym5 a b c d e_rem).2.2.1 + (sym5 a b c d e_rem).2.1 * u_add,
      ((sym5 a b c d e_rem).1 - (sym5 a b c d e_rem).2.2.2.2) ^ 2 / 4 - 1 - (sym5 a b c d e_rem).2.1
        + (sym5 a b c d e_rem).2.2.1 * u_add,
      (sym5 a b c d e_rem).2.2.2.2
        + (((sym5 a b c d e_rem).1 - (sym5 a b c d e_rem).2.2.2.2) ^ 2 / 4 - 1
          - (sym5 a b c d e_rem).2.1) * u_add,
      (sym5 a b c d e_rem).2.2.2.2 * u_add) = sym6 a b c d e_rem u_add := by
    rw [← hd_eq]; dsimp only [sym5, sym6]; ext <;> ring
  rw [h5eq, h6eq] at hchart
  have hinv := chart_invariants _ _ _ _ (coefficients_on_curve (sym6 a b c d e_rem u_add))
  exact difference_on_curve h2 hchart hv (six_ne_zero h2 h3) hinv
private theorem chart_section_on_curve_swap (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b c d e f : K)
    (hfive : ((sym5 a b c d f).1 - (sym5 a b c d f).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d f).2.1 + (sym5 a b c d f).2.2.2.1))
    (hv : (quintuple (sym5 a b c d f) e).2 ≠ 0) :
    let (A, B, X, Y) := coefficients (sym6 a b c d e f)
    let chart : K × K × K × K × K := (-(3 * X ^ 2 + 4 * A), 8 * Y, -6 * X, 0, 1)
    let (zu, vu) := quintuple (sym5 a b c d f) e
    let (px, py) := difference chart zu vu 6
    py ^ 2 = px ^ 3 + A * px + B := by
  have h := chart_section_on_curve h2 h3 a b c d f e hfive hv
  have hperm : sym6 a b c d f e = sym6 a b c d e f := by dsimp only [sym6]; ext <;> ring
  dsimp only at h ⊢
  rwa [hperm] at h
private theorem allSections_dispatch (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (t x y z w m n a b c d e f r g u v ell total : K) (mk : Marks K)
    (hsex : sextuple t x y z w = ((a, b, c, d, e, f), mk))
    (hmk : mk = { m01 := m, m02 := r, m03 := g
                  m04 := lastMark a c d b e ell n (r * g)
                  m05 := lastMark a c d b f ell n (r * g)
                  m12 := u, m13 := v
                  m14 := lastMark b c d a e ell n (u * v)
                  m15 := lastMark b c d a f ell n (u * v)
                  m23 := n
                  m24 := lastMark c a b d e ell m (r * u)
                  m25 := lastMark c a b d f ell m (r * u)
                  m34 := lastMark d a b c e ell m (g * v)
                  m35 := lastMark d a b c f ell m (g * v)
                  m45 := ell })
    (ht0 : t ≠ 0) (h1t : 1 - t ^ 2 ≠ 0)
    (hm_def : m = (parameters t).1) (hn_def : n = (parameters t).2.1)
    (hm0 : m ≠ 0) (hn0 : n ≠ 0) (ha0 : a ≠ 0) (hr0 : r ≠ 0) (hg0 : g ≠ 0)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hell0 : ell ≠ 0) (hellp1 : ell + 1 ≠ 0) (hellm1 : ell - 1 ≠ 0)
    (hab : a * b = m ^ 2 - 1) (hcd : c * d = n ^ 2 - 1)
    (hbc : 1 + b * c = u ^ 2) (hbd : 1 + b * d = v ^ 2)
    (hr2 : r ^ 2 = 1 + a * c) (hg2 : g ^ 2 = 1 + a * d)
    (hsum_ab : a + b = total + 2 * m * ell) (hsum_cd : c + d = total + 2 * n * ell)
    (hef_sum : e + f = total) (hef_prod : e * f = ell ^ 2 - 1)
    (hfive_e : ((sym5 a b c d e).1 - (sym5 a b c d e).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d e).2.1 + (sym5 a b c d e).2.2.2.1))
    (hfive_f : ((sym5 a b c d f).1 - (sym5 a b c d f).2.2.2.2) ^ 2
      = 4 * (1 + (sym5 a b c d f).2.1 + (sym5 a b c d f).2.2.2.1))
    (h04 : lastMark a c d b e ell n (r * g) ^ 2 = 1 + a * e)
    (h05 : lastMark a c d b f ell n (r * g) ^ 2 = 1 + a * f)
    (h14 : lastMark b c d a e ell n (u * v) ^ 2 = 1 + b * e)
    (h15 : lastMark b c d a f ell n (u * v) ^ 2 = 1 + b * f)
    (h24 : lastMark c a b d e ell m (r * u) ^ 2 = 1 + c * e)
    (h25 : lastMark c a b d f ell m (r * u) ^ 2 = 1 + c * f)
    (h34 : lastMark d a b c e ell m (g * v) ^ 2 = 1 + d * e)
    (h35 : lastMark d a b c f ell m (g * v) ^ 2 = 1 + d * f)
    (hm04 : lastMark a c d b e ell n (r * g) ≠ 0)
    (hm05 : lastMark a c d b f ell n (r * g) ≠ 0)
    (hm14 : lastMark b c d a e ell n (u * v) ≠ 0)
    (hm15 : lastMark b c d a f ell n (u * v) ≠ 0)
    (hm24 : lastMark c a b d e ell m (r * u) ≠ 0)
    (hm25 : lastMark c a b d f ell m (r * u) ≠ 0)
    (hm34 : lastMark d a b c e ell m (g * v) ≠ 0)
    (hm35 : lastMark d a b c f ell m (g * v) ≠ 0)
    (hv01 : (a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2 ≠ 0)
    (hv23 : (c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2 ≠ 0)
    (hv4 : (quintuple (sym5 a b c d f) e).2 ≠ 0)
    (hv5 : (quintuple (sym5 a b c d e) f).2 ≠ 0)
    (hU1 : (1 - t ^ 2) * ((e / (ell + 1)) ^ 2 + 1)
      + 2 * (t ^ 2 + 2 * t - 1) * (e / (ell + 1)) ≠ 0)
    (hU2 : (1 - t ^ 2) * ((f / (ell + 1)) ^ 2 + 1)
      + 2 * (t ^ 2 + 2 * t - 1) * (f / (ell + 1)) ≠ 0)
    (hex1 : extraRoot t (e / (ell + 1)) a ≠ 0)
    (hex2 : extraRoot t (f / (ell + 1)) a ≠ 0) :
    let (A, B, pts) := allSections t x y z w
    ∀ i : Fin 22, (pts i).2 ^ 2 = (pts i).1 ^ 3 + A * (pts i).1 + B := by
  have hperms := sym6_perm_pair a b c d e f
  have h01m : mk.m01 = m := by rw [hmk]
  have h02m : mk.m02 = r := by rw [hmk]
  have h03m : mk.m03 = g := by rw [hmk]
  have h04m : mk.m04 = lastMark a c d b e ell n (r * g) := by rw [hmk]
  have h05m : mk.m05 = lastMark a c d b f ell n (r * g) := by rw [hmk]
  have h12m : mk.m12 = u := by rw [hmk]
  have h13m : mk.m13 = v := by rw [hmk]
  have h14m : mk.m14 = lastMark b c d a e ell n (u * v) := by rw [hmk]
  have h15m : mk.m15 = lastMark b c d a f ell n (u * v) := by rw [hmk]
  have h23m : mk.m23 = n := by rw [hmk]
  have h24m : mk.m24 = lastMark c a b d e ell m (r * u) := by rw [hmk]
  have h25m : mk.m25 = lastMark c a b d f ell m (r * u) := by rw [hmk]
  have h34m : mk.m34 = lastMark d a b c e ell m (g * v) := by rw [hmk]
  have h35m : mk.m35 = lastMark d a b c f ell m (g * v) := by rw [hmk]
  have h45m : mk.m45 = ell := by rw [hmk]
  dsimp only [allSections]
  rw [hsex]
  dsimp only
  have h_0_7 : ∀ i : Fin 8,
      let A := (coefficients (sym6 a b c d e f)).1
      let B := (coefficients (sym6 a b c d e f)).2.1
      let pt : K × K := match i.val with
        | 0 => ((coefficients (sym6 a b c d e f)).2.2.1, (coefficients (sym6 a b c d e f)).2.2.2)
        | 1 => pair (quartic (a + b) (a * b) (sym4 c d e f)) (a + b) (sym4 c d e f) mk.m01
        | 2 => pair (quartic (a + c) (a * c) (sym4 b d e f)) (a + c) (sym4 b d e f) mk.m02
        | 3 => pair (quartic (a + d) (a * d) (sym4 b c e f)) (a + d) (sym4 b c e f) mk.m03
        | 4 => pair (quartic (a + e) (a * e) (sym4 b c d f)) (a + e) (sym4 b c d f) mk.m04
        | 5 => pair (quartic (a + f) (a * f) (sym4 b c d e)) (a + f) (sym4 b c d e) mk.m05
        | 6 => pair (quartic (b + c) (b * c) (sym4 a d e f)) (b + c) (sym4 a d e f) mk.m12
        | _ => pair (quartic (b + d) (b * d) (sym4 a c e f)) (b + d) (sym4 a c e f) mk.m13
      pt.2 ^ 2 = pt.1 ^ 3 + A * pt.1 + B := by
    intro i; fin_cases i
    · exact coefficients_on_curve (sym6 a b c d e f)
    · dsimp only; rw [h01m]; exact pair_on_curve_sym6 h2 (by linear_combination -hab) hm0
    · dsimp only; rw [h02m]; have h := pair_on_curve_sym6 h2 hr2 hr0 (b := c) (c := b) (d := d) (e := e) (f := f)
      rwa [hperms.1] at h
    · dsimp only; rw [h03m]; have h := pair_on_curve_sym6 h2 hg2 hg0 (b := d) (c := b) (d := c) (e := e) (f := f)
      rwa [hperms.2.1] at h
    · dsimp only; rw [h04m]; have h := pair_on_curve_sym6 h2 h04 hm04 (b := e) (c := b) (d := c) (e := d) (f := f)
      rwa [hperms.2.2.1] at h
    · dsimp only; rw [h05m]; have h := pair_on_curve_sym6 h2 h05 hm05 (b := f) (c := b) (d := c) (e := d) (f := e)
      rwa [hperms.2.2.2.1] at h
    · dsimp only; rw [h12m]; have h := pair_on_curve_sym6 h2 hbc.symm hu0 (a := b) (b := c) (c := a) (d := d) (e := e) (f := f)
      rwa [hperms.2.2.2.2.1] at h
    · dsimp only; rw [h13m]; have h := pair_on_curve_sym6 h2 hbd.symm hv0 (a := b) (b := d) (c := a) (d := c) (e := e) (f := f)
      rwa [hperms.2.2.2.2.2.1] at h
  have h_8_15 : ∀ i : Fin 8,
      let A := (coefficients (sym6 a b c d e f)).1
      let B := (coefficients (sym6 a b c d e f)).2.1
      let pt : K × K := match i.val with
        | 0 => pair (quartic (b + e) (b * e) (sym4 a c d f)) (b + e) (sym4 a c d f) mk.m14
        | 1 => pair (quartic (b + f) (b * f) (sym4 a c d e)) (b + f) (sym4 a c d e) mk.m15
        | 2 => pair (quartic (c + d) (c * d) (sym4 a b e f)) (c + d) (sym4 a b e f) mk.m23
        | 3 => pair (quartic (c + e) (c * e) (sym4 a b d f)) (c + e) (sym4 a b d f) mk.m24
        | 4 => pair (quartic (c + f) (c * f) (sym4 a b d e)) (c + f) (sym4 a b d e) mk.m25
        | 5 => pair (quartic (d + e) (d * e) (sym4 a b c f)) (d + e) (sym4 a b c f) mk.m34
        | 6 => pair (quartic (d + f) (d * f) (sym4 a b c e)) (d + f) (sym4 a b c e) mk.m35
        | _ => pair (quartic (e + f) (e * f) (sym4 a b c d)) (e + f) (sym4 a b c d) mk.m45
      pt.2 ^ 2 = pt.1 ^ 3 + A * pt.1 + B := by
    intro i; fin_cases i
    · dsimp only; rw [h14m]; have h := pair_on_curve_sym6 h2 h14 hm14 (a := b) (b := e) (c := a) (d := c) (e := d) (f := f)
      rwa [hperms.2.2.2.2.2.2.1] at h
    · dsimp only; rw [h15m]; have h := pair_on_curve_sym6 h2 h15 hm15 (a := b) (b := f) (c := a) (d := c) (e := d) (f := e)
      rwa [hperms.2.2.2.2.2.2.2.1] at h
    · dsimp only; rw [h23m]; have h := pair_on_curve_sym6 h2 (by linear_combination -hcd) hn0 (a := c) (b := d) (c := a) (d := b) (e := e) (f := f)
      rwa [hperms.2.2.2.2.2.2.2.2.1] at h
    · dsimp only; rw [h24m]; have h := pair_on_curve_sym6 h2 h24 hm24 (a := c) (b := e) (c := a) (d := b) (e := d) (f := f)
      rwa [hperms.2.2.2.2.2.2.2.2.2.1] at h
    · dsimp only; rw [h25m]; have h := pair_on_curve_sym6 h2 h25 hm25 (a := c) (b := f) (c := a) (d := b) (e := d) (f := e)
      rwa [hperms.2.2.2.2.2.2.2.2.2.2.1] at h
    · dsimp only; rw [h34m]; have h := pair_on_curve_sym6 h2 h34 hm34 (a := d) (b := e) (c := a) (d := b) (e := c) (f := f)
      rwa [hperms.2.2.2.2.2.2.2.2.2.2.2.1] at h
    · dsimp only; rw [h35m]; have h := pair_on_curve_sym6 h2 h35 hm35 (a := d) (b := f) (c := a) (d := b) (e := c) (f := e)
      rwa [hperms.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    · dsimp only; rw [h45m]; have h := pair_on_curve_sym6 h2 (by linear_combination -hef_prod) hell0 (a := e) (b := f) (c := a) (d := b) (e := c) (f := d)
      rwa [hperms.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
  have h16 := quad_section_on_curve h2 a b c d e f n ell total hcd hsum_cd hef_sum hef_prod hv01
  have h17 : (difference (quartic (c + d) (c * d) (sym4 a b e f)) 0
      ((c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2)).2 ^ 2 =
      (difference (quartic (c + d) (c * d) (sym4 a b e f)) 0
        ((c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2)).1 ^ 3 +
      (coefficients (sym6 a b c d e f)).1 *
        (difference (quartic (c + d) (c * d) (sym4 a b e f)) 0
          ((c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2)).1 +
      (coefficients (sym6 a b c d e f)).2.1 := by
    have h := quad_section_on_curve h2 c d a b e f m ell total hab hsum_ab hef_sum hef_prod hv23
    dsimp only at h ⊢
    rwa [hperms.2.2.2.2.2.2.2.2.1] at h
  have h18 := chart_section_on_curve_swap h2 h3 a b c d e f hfive_f hv4
  have h19 := chart_section_on_curve h2 h3 a b c d e f hfive_e hv5
  have h20 : (difference (quartic (a + e) (a * e) (sym4 b c d f))
      (extraInput t (e / (mk.m45 + 1)) a) (extraRoot t (e / (mk.m45 + 1)) a)).2 ^ 2 =
      (difference (quartic (a + e) (a * e) (sym4 b c d f))
        (extraInput t (e / (mk.m45 + 1)) a) (extraRoot t (e / (mk.m45 + 1)) a)).1 ^ 3 +
      (coefficients (sym6 a b c d e f)).1 *
        (difference (quartic (a + e) (a * e) (sym4 b c d f))
          (extraInput t (e / (mk.m45 + 1)) a) (extraRoot t (e / (mk.m45 + 1)) a)).1 +
      (coefficients (sym6 a b c d e f)).2.1 := by
    rw [h45m]
    exact extra_section_on_curve h2 t m n a b c d ell total e f ht0 h1t ha0 hellp1 hellm1
      hm_def hn_def hab hcd hsum_ab hsum_cd hef_prod hef_sum hU1 hex1
  have h21 : (difference (quartic (a + f) (a * f) (sym4 b c d e))
      (extraInput t (f / (mk.m45 + 1)) a) (extraRoot t (f / (mk.m45 + 1)) a)).2 ^ 2 =
      (difference (quartic (a + f) (a * f) (sym4 b c d e))
        (extraInput t (f / (mk.m45 + 1)) a) (extraRoot t (f / (mk.m45 + 1)) a)).1 ^ 3 +
      (coefficients (sym6 a b c d e f)).1 *
        (difference (quartic (a + f) (a * f) (sym4 b c d e))
          (extraInput t (f / (mk.m45 + 1)) a) (extraRoot t (f / (mk.m45 + 1)) a)).1 +
      (coefficients (sym6 a b c d e f)).2.1 := by
    rw [h45m]
    have h := extra_section_on_curve h2 t m n a b c d ell total f e ht0 h1t ha0 hellp1 hellm1
      hm_def hn_def hab hcd hsum_ab hsum_cd (by linear_combination hef_prod) (by linear_combination hef_sum) hU2 hex2
    have hperm : sym6 a b c d f e = sym6 a b c d e f := by dsimp only [sym6]; ext <;> ring
    dsimp only at h ⊢
    rwa [hperm] at h
  intro i
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => exact h_0_7 0
  | 1, _ => exact h_0_7 1
  | 2, _ => exact h_0_7 2
  | 3, _ => exact h_0_7 3
  | 4, _ => exact h_0_7 4
  | 5, _ => exact h_0_7 5
  | 6, _ => exact h_0_7 6
  | 7, _ => exact h_0_7 7
  | 8, _ => exact h_8_15 0
  | 9, _ => exact h_8_15 1
  | 10, _ => exact h_8_15 2
  | 11, _ => exact h_8_15 3
  | 12, _ => exact h_8_15 4
  | 13, _ => exact h_8_15 5
  | 14, _ => exact h_8_15 6
  | 15, _ => exact h_8_15 7
  | 16, _ => exact h16
  | 17, _ => exact h17
  | 18, _ => exact h18
  | 19, _ => exact h19
  | 20, _ => exact h20
  | 21, _ => exact h21
  | _ + 22, h => omega
private theorem allSections_core (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (t x y z w m n C N p vp tangent X Y slope sx sy chord q ord r a g u v
      b c d ell total delta e f : K)
    (hm_def : m = (parameters t).1) (hn_def : n = (parameters t).2.1)
    (hC_def : C = (parameters t).2.2)
    (hN_def : N = n ^ 2 - 1)
    (hp_def : p = (psi C z w).1) (hvp_def : vp = (psi C z w).2)
    (htan_def : tangent = (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y))
    (hX_def : X = abscissa C x x tangent) (hY_def : Y = tangent * (x - X) - y)
    (hsl_def : slope = (Y - m * n * N) / (X - N))
    (hsx_def : sx = abscissa C X N slope) (hsy_def : sy = slope * (N - sx) - m * n * N)
    (hch_def : chord = (vp + sy) / (p - sx)) (hq_def : q = abscissa C p sx chord)
    (hord_def : ord = chord * (p - q) - vp)
    (hr_def : r = w / (2 * z))
    (ha_def : a = (vp - chord * (p + 0)) * (y / (x + 0) - tangent) / (m * n * N - slope * (N + 0)))
    (hg_def : g = n * ((vp - chord * (p + 1)) * (y / (x + 1) - tangent) / (m * n * N - slope * (N + 1))) / r)
    (hu_def : u = ord / (q * g)) (hv_def : v = vp / (p * r))
    (hb_def : b = (m ^ 2 - 1) / a) (hc_def : c = p / a) (hd_def : d = q / a)
    (hell_def : ell = (a + b - c - d) / (2 * (m - n)))
    (htot_def : total = a + b - 2 * m * ell)
    (hdel_def : delta = r * g * u * v / (m * n))
    (he_def : e = (total + delta) / 2) (hf_def : f = (total - delta) / 2)
    (hy : y ^ 2 = x * (x + 1) * (x + C))
    (hw : w ^ 2 = z * (z ^ 2 + (4 - 2 * C) * z + C ^ 2))
    (h1t : 1 - t ^ 2 ≠ 0) (ht0 : t ≠ 0) (hm0 : m ≠ 0)
    (hz0 : z ≠ 0) (hy0 : y ≠ 0) (hXN : X - N ≠ 0) (hpsx : p - sx ≠ 0)
    (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0)
    (hms0 : m * n * N - slope * N ≠ 0) (hms1 : m * n * N - slope * (N + 1) ≠ 0)
    (hr0 : r ≠ 0) (hq0 : q ≠ 0) (hp0 : p ≠ 0) (hg0 : g ≠ 0)
    (ha0 : a ≠ 0) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hell0 : ell ≠ 0) (hellp1 : ell + 1 ≠ 0) (hellm1 : ell - 1 ≠ 0)
    (hen0 : e * n + ell ≠ 0) (hfn0 : f * n + ell ≠ 0)
    (hem0 : e * m + ell ≠ 0) (hfm0 : f * m + ell ≠ 0)
    (hm04 : lastMark a c d b e ell n (r * g) ≠ 0)
    (hm05 : lastMark a c d b f ell n (r * g) ≠ 0)
    (hm14 : lastMark b c d a e ell n (u * v) ≠ 0)
    (hm15 : lastMark b c d a f ell n (u * v) ≠ 0)
    (hm24 : lastMark c a b d e ell m (r * u) ≠ 0)
    (hm25 : lastMark c a b d f ell m (r * u) ≠ 0)
    (hm34 : lastMark d a b c e ell m (g * v) ≠ 0)
    (hm35 : lastMark d a b c f ell m (g * v) ≠ 0)
    (hv01 : (a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2 ≠ 0)
    (hv23 : (c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2 ≠ 0)
    (hv4 : (quintuple (sym5 a b c d f) e).2 ≠ 0)
    (hv5 : (quintuple (sym5 a b c d e) f).2 ≠ 0)
    (hU1 : (1 - t ^ 2) * ((e / (ell + 1)) ^ 2 + 1)
      + 2 * (t ^ 2 + 2 * t - 1) * (e / (ell + 1)) ≠ 0)
    (hU2 : (1 - t ^ 2) * ((f / (ell + 1)) ^ 2 + 1)
      + 2 * (t ^ 2 + 2 * t - 1) * (f / (ell + 1)) ≠ 0)
    (hex1 : extraRoot t (e / (ell + 1)) a ≠ 0)
    (hex2 : extraRoot t (f / (ell + 1)) a ≠ 0) :
    let (A, B, pts) := allSections t x y z w
    ∀ i : Fin 22, (pts i).2 ^ 2 = (pts i).1 ^ 3 + A * (pts i).1 + B := by
  have hP : vp ^ 2 = p * (p + 1) * (p + C) := by
    have h := psi_on_curve h2 hz0 hw; dsimp only at h; rwa [← hp_def, ← hvp_def] at h
  have hH : (m * n * N) ^ 2 = N * (N + 1) * (N + C) := by
    have h := fiber_H_on_curve t h1t ht0 h2
    dsimp only at h; rwa [← hm_def, ← hn_def, ← hC_def, ← hN_def] at h
  have hr_sq0 : r ^ 2 = 1 + p := by rw [hr_def, hp_def]; dsimp only [psi]; ring
  have ⟨ha_sq, hr_sq, hg_sq, hu_sq, hv_sq⟩ :=
    products_identities_gen h2 C x y z w m n N p vp tangent X Y slope sx sy chord q ord r a g u v
      hy hP hH hN_def hr_sq0 hr_def htan_def hX_def hY_def hsl_def hsx_def hsy_def hch_def hq_def
      hord_def ha_def hg_def hu_def hv_def hy0 hXN hpsx hx0 hx1 hms0 hms1 hr0 hq0 hp0 hg0
  rw [hN_def] at ha_sq
  have h1m : 1 + m ≠ 0 := by
    rw [hm_def]; dsimp only [parameters]
    have : 1 + (2 * t / (1 - t ^ 2) - 1) = 2 * t / (1 - t ^ 2) := by ring
    rw [this]; exact div_ne_zero (mul_ne_zero h2 ht0) h1t
  have hn_mn : n = m / (1 + m) := by rw [hm_def, hn_def]; rfl
  have hC_mn : C = (m ^ 2 - 1) * (n ^ 2 - 1) := by rw [hm_def, hn_def, hC_def]; rfl
  have hn0 : n ≠ 0 := by rw [hn_mn]; exact div_ne_zero hm0 h1m
  have ⟨hab, hac, had, hcd, hbc, hbd, hr2, hg2, hsum_ab, hsum_cd, hef_sum, hef_prod,
      hab_e, hab_f, hcd_e, hcd_f, hfive_e, hfive_f⟩ :=
    sextuple_relations h2 m n C p q a r g u v b c d ell total delta e f
      hm0 h1m hn_mn hC_mn ha0 hq0 hp0 hellp1 hellm1 ha_sq hr_sq hg_sq hu_sq hv_sq
      hb_def hc_def hd_def hell_def htot_def hdel_def he_def hf_def
  have hpe := five_perm_eq a b c d e
  have hpf := five_perm_eq a b c d f
  have h04 : lastMark a c d b e ell n (r * g) ^ 2 = 1 + a * e :=
    lastMark_sq h2 a c d b e ell n (r * g)
      (by rw [hpe.1]; exact sub_eq_zero.mpr hfive_e)
      (by rw [mul_pow, hr2, hg2]) (by linear_combination -hcd)
      (by linear_combination -hcd_e) (mul_ne_zero hr0 hg0) hn0 hen0
  have h05 : lastMark a c d b f ell n (r * g) ^ 2 = 1 + a * f :=
    lastMark_sq h2 a c d b f ell n (r * g)
      (by rw [hpf.1]; exact sub_eq_zero.mpr hfive_f)
      (by rw [mul_pow, hr2, hg2]) (by linear_combination -hcd)
      (by linear_combination -hcd_f) (mul_ne_zero hr0 hg0) hn0 hfn0
  have h14 : lastMark b c d a e ell n (u * v) ^ 2 = 1 + b * e :=
    lastMark_sq h2 b c d a e ell n (u * v)
      (by rw [hpe.2.1]; exact sub_eq_zero.mpr hfive_e)
      (by rw [mul_pow, ← hbc, ← hbd]) (by linear_combination -hcd)
      (by linear_combination -hcd_e) (mul_ne_zero hu0 hv0) hn0 hen0
  have h15 : lastMark b c d a f ell n (u * v) ^ 2 = 1 + b * f :=
    lastMark_sq h2 b c d a f ell n (u * v)
      (by rw [hpf.2.1]; exact sub_eq_zero.mpr hfive_f)
      (by rw [mul_pow, ← hbc, ← hbd]) (by linear_combination -hcd)
      (by linear_combination -hcd_f) (mul_ne_zero hu0 hv0) hn0 hfn0
  have h24 : lastMark c a b d e ell m (r * u) ^ 2 = 1 + c * e :=
    lastMark_sq h2 c a b d e ell m (r * u)
      (by rw [hpe.2.2.1]; exact sub_eq_zero.mpr hfive_e)
      (by rw [mul_pow, hr2, ← hbc]; ring) (by linear_combination -hab)
      (by linear_combination -hab_e) (mul_ne_zero hr0 hu0) hm0 hem0
  have h25 : lastMark c a b d f ell m (r * u) ^ 2 = 1 + c * f :=
    lastMark_sq h2 c a b d f ell m (r * u)
      (by rw [hpf.2.2.1]; exact sub_eq_zero.mpr hfive_f)
      (by rw [mul_pow, hr2, ← hbc]; ring) (by linear_combination -hab)
      (by linear_combination -hab_f) (mul_ne_zero hr0 hu0) hm0 hfm0
  have h34 : lastMark d a b c e ell m (g * v) ^ 2 = 1 + d * e :=
    lastMark_sq h2 d a b c e ell m (g * v)
      (by rw [hpe.2.2.2]; exact sub_eq_zero.mpr hfive_e)
      (by rw [mul_pow, hg2, ← hbd]; ring) (by linear_combination -hab)
      (by linear_combination -hab_e) (mul_ne_zero hg0 hv0) hm0 hem0
  have h35 : lastMark d a b c f ell m (g * v) ^ 2 = 1 + d * f :=
    lastMark_sq h2 d a b c f ell m (g * v)
      (by rw [hpf.2.2.2]; exact sub_eq_zero.mpr hfive_f)
      (by rw [mul_pow, hg2, ← hbd]; ring) (by linear_combination -hab)
      (by linear_combination -hab_f) (mul_ne_zero hg0 hv0) hm0 hfm0
  have hpr_eq : products t x y z w = (p, q, a, r, g, u, v) := by
    dsimp only [products]
    rw [← hm_def, ← hn_def, ← hC_def, ← hN_def, ← hp_def, ← hvp_def, ← htan_def,
      ← hX_def, ← hY_def, ← hsl_def, ← hsx_def, ← hsy_def, ← hch_def, ← hq_def,
      ← hord_def, ← hr_def, ← ha_def, ← hg_def, ← hu_def, ← hv_def]
  have hsex_eq : sextuple t x y z w = ((a, b, c, d, e, f),
      { m01 := m, m02 := r, m03 := g
        m04 := lastMark a c d b e ell n (r * g)
        m05 := lastMark a c d b f ell n (r * g)
        m12 := u, m13 := v
        m14 := lastMark b c d a e ell n (u * v)
        m15 := lastMark b c d a f ell n (u * v)
        m23 := n
        m24 := lastMark c a b d e ell m (r * u)
        m25 := lastMark c a b d f ell m (r * u)
        m34 := lastMark d a b c e ell m (g * v)
        m35 := lastMark d a b c f ell m (g * v)
        m45 := ell }) := by
    dsimp only [sextuple]
    rw [← hm_def, ← hn_def, hpr_eq, ← hb_def, ← hc_def, ← hd_def,
      ← hell_def, ← htot_def, ← hdel_def, ← he_def, ← hf_def]
  exact allSections_dispatch h2 h3 t x y z w m n a b c d e f r g u v ell total _
    hsex_eq rfl ht0 h1t hm_def hn_def hm0 hn0 ha0 hr0 hg0 hu0 hv0 hell0 hellp1 hellm1
    hab hcd hbc hbd hr2 hg2 hsum_ab hsum_cd hef_sum hef_prod
    hfive_e hfive_f h04 h05 h14 h15 h24 h25 h34 h35
    hm04 hm05 hm14 hm15 hm24 hm25 hm34 hm35
    hv01 hv23 hv4 hv5 hU1 hU2 hex1 hex2
theorem allSections_on_curve (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {t x y z w : K}
    (hy : y ^ 2 = x * (x + 1) * (x + (parameters t).2.2))
    (hw : w ^ 2 = z * (z ^ 2 + (4 - 2 * (parameters t).2.2) * z + (parameters t).2.2 ^ 2))
    (hvalid : ThreefoldValid t x y z w) :
    let (A, B, pts) := allSections t x y z w
    ∀ i : Fin 22, (pts i).2 ^ 2 = (pts i).1 ^ 3 + A * (pts i).1 + B := by
  dsimp only [ThreefoldValid] at hvalid
  have hpar := Prod.mk.eta (p := parameters t)
  set m := (parameters t).1 with hm_def
  set n := (parameters t).2.1 with hn_def
  set C := (parameters t).2.2 with hC_def
  set N := n ^ 2 - 1 with hN_def
  set p := (psi C z w).1 with hp_def
  set vp := (psi C z w).2 with hvp_def
  set tangent := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y) with htan_def
  set X := abscissa C x x tangent with hX_def
  set Y := tangent * (x - X) - y with hY_def
  set slope := (Y - m * n * N) / (X - N) with hsl_def
  set sx := abscissa C X N slope with hsx_def
  set sy := slope * (N - sx) - m * n * N with hsy_def
  set chord := (vp + sy) / (p - sx) with hch_def
  set q := abscissa C p sx chord with hq_def
  set ord := chord * (p - q) - vp with hord_def
  set r := w / (2 * z) with hr_def
  set a := (vp - chord * (p + 0)) * (y / (x + 0) - tangent) / (m * n * N - slope * (N + 0)) with ha_def
  set g := n * ((vp - chord * (p + 1)) * (y / (x + 1) - tangent) / (m * n * N - slope * (N + 1))) / r with hg_def
  set u := ord / (q * g) with hu_def
  set v := vp / (p * r) with hv_def
  set b := (m ^ 2 - 1) / a with hb_def
  set c := p / a with hc_def
  set d := q / a with hd_def
  set ell := (a + b - c - d) / (2 * (m - n)) with hell_def
  set total := a + b - 2 * m * ell with htot_def
  set delta := r * g * u * v / (m * n) with hdel_def
  set e := (total + delta) / 2 with he_def
  set f := (total - delta) / 2 with hf_def
  clear_value m n C N p vp tangent X Y slope sx sy chord q ord r a g u v b c d ell total delta e f
  have hpr_eq : products t x y z w = (p, q, a, r, g, u, v) := by
    dsimp only [products]
    rw [← hm_def, ← hn_def, ← hC_def, ← hN_def, ← hp_def, ← hvp_def, ← htan_def,
      ← hX_def, ← hY_def, ← hsl_def, ← hsx_def, ← hsy_def, ← hch_def, ← hq_def,
      ← hord_def, ← hr_def, ← ha_def, ← hg_def, ← hu_def, ← hv_def]
  have hsex_eq : sextuple t x y z w = ((a, b, c, d, e, f),
      { m01 := m, m02 := r, m03 := g
        m04 := lastMark a c d b e ell n (r * g)
        m05 := lastMark a c d b f ell n (r * g)
        m12 := u, m13 := v
        m14 := lastMark b c d a e ell n (u * v)
        m15 := lastMark b c d a f ell n (u * v)
        m23 := n
        m24 := lastMark c a b d e ell m (r * u)
        m25 := lastMark c a b d f ell m (r * u)
        m34 := lastMark d a b c e ell m (g * v)
        m35 := lastMark d a b c f ell m (g * v)
        m45 := ell }) := by
    dsimp only [sextuple]
    rw [← hm_def, ← hn_def, hpr_eq, ← hb_def, ← hc_def, ← hd_def,
      ← hell_def, ← htot_def, ← hdel_def, ← he_def, ← hf_def]
  simp only [hpr_eq, hsex_eq] at hvalid
  rcases hvalid with ⟨h1t, ht0, hm0, hz0, hy0, hXN, hpsx, hx0, hx1, hms0, hms1,
    hr0, hq0, hp0, hg0, ha0, hu0, hv0,
    hell0, hellp1, hellm1, hen0, hfn0, hem0, hfm0,
    hm04, hm05, hm14, hm15, hm24, hm25, hm34, hm35,
    hv01, hv23, hv4, hv5, hU1, hU2, hex1, hex2⟩
  exact allSections_core h2 h3 t x y z w m n C N p vp tangent X Y slope sx sy chord q ord r a g u v
    b c d ell total delta e f
    hm_def hn_def hC_def hN_def hp_def hvp_def htan_def hX_def hY_def hsl_def hsx_def hsy_def
    hch_def hq_def hord_def hr_def ha_def hg_def hu_def hv_def hb_def hc_def hd_def hell_def
    htot_def hdel_def he_def hf_def
    hy hw h1t ht0 hm0 hz0 hy0 hXN hpsx hx0 hx1 hms0 hms1
    hr0 hq0 hp0 hg0 ha0 hu0 hv0 hell0 hellp1 hellm1 hen0 hfn0 hem0 hfm0
    hm04 hm05 hm14 hm15 hm24 hm25 hm34 hm35 hv01 hv23 hv4 hv5 hU1 hU2 hex1 hex2
end ProductsAndMain
end Identities
end ThreefoldIdentities

namespace OMA_Rank22Disproof
open OMA_ParamRank ThreefoldIdentities
def aM (p a b : ℕ) : ℕ := (a + b) % p
def nM (p a : ℕ) : ℕ := (p - a % p) % p
def sM (p a b : ℕ) : ℕ := (a + p - b % p) % p
def mM (p a b : ℕ) : ℕ := (a * b) % p
def pM (p a e : ℕ) : ℕ := modPow (a % p) e p 11
def iM (p a : ℕ) : ℕ := modPow (a % p) (p - 2) p 11
def dM (p a b : ℕ) : ℕ := (a * iM p b) % p
def ofIntM (p : ℕ) (z : ℤ) : ℕ := (z % (p : ℤ)).toNat
def GA (p : ℕ) (a : ℚ) (n : ℕ) : Prop := pInt p a ∧ redMod p a = (n : ZMod p)
lemma natCast_addM (p a b : ℕ) : ((aM p a b : ℕ) : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
  simp [aM]
lemma natCast_negM {p : ℕ} [Fact p.Prime] (a : ℕ) : ((nM p a : ℕ) : ZMod p) = -(a : ZMod p) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hlt : a % p ≤ p := (Nat.mod_lt a hp).le
  simp only [nM, ZMod.natCast_mod, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub]
lemma natCast_subM {p : ℕ} [Fact p.Prime] (a b : ℕ) : ((sM p a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hlt : b % p ≤ a + p := le_trans (Nat.mod_lt b hp).le (Nat.le_add_left _ _)
  simp only [sM, ZMod.natCast_mod, Nat.cast_sub hlt, Nat.cast_add, ZMod.natCast_self, add_zero]
lemma natCast_mulM (p a b : ℕ) : ((mM p a b : ℕ) : ZMod p) = (a : ZMod p) * (b : ZMod p) := by
  simp [mM]
lemma natCast_powM (p a e : ℕ) (he : e < 2048) :
    ((pM p a e : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  dsimp only [pM]
  rw [modPow_cast (a % p) e p 11 (by omega), ZMod.natCast_mod]
lemma natCast_invM {p : ℕ} [Fact p.Prime] (hp2048 : p < 2048) {b : ℕ} (hb : b % p ≠ 0) :
    ((iM p b : ℕ) : ZMod p) = (b : ZMod p)⁻¹ := by
  have hpP : Nat.Prime p := Fact.out
  have hbz : (b : ZMod p) ≠ 0 := fun h => hb (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b p).mp h))
  dsimp only [iM]
  rw [modPow_cast (b % p) (p - 2) p 11 (by omega), ZMod.natCast_mod]
  apply mul_left_cancel₀ hbz
  rw [mul_inv_cancel₀ hbz, ← pow_succ', show p - 2 + 1 = p - 1 by have := hpP.two_le; omega]
  exact ZMod.pow_card_sub_one_eq_one hbz
lemma natCast_ofIntM {p : ℕ} [Fact p.Prime] (z : ℤ) :
    ((ofIntM p z : ℕ) : ZMod p) = (z : ZMod p) := by
  have hp : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp.ne'
  dsimp only [ofIntM]
  rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hnn]
  exact (ZMod.intCast_eq_intCast_iff' _ _ p).mpr (Int.emod_emod z p)
lemma mod_ne_zero_to_zmod {p : ℕ} [Fact p.Prime] {a : ℕ} (h : a % p ≠ 0) : (a : ZMod p) ≠ 0 :=
  fun hz => h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp hz))
lemma GA.int {p : ℕ} [Fact p.Prime] (z : ℤ) : GA p (z : ℚ) (ofIntM p z) :=
  ⟨pInt_int z, (redMod_int z).trans (natCast_ofIntM z).symm⟩
lemma GA.nat {p : ℕ} [Fact p.Prime] (n : ℕ) : GA p (n : ℚ) n :=
  ⟨pInt_nat n, redMod_nat n⟩
lemma gZ {p : ℕ} [Fact p.Prime] : GA p 0 0 :=
  ⟨pInt_zero, by simp [redMod_zero]⟩
lemma g1 {p : ℕ} [Fact p.Prime] : GA p 1 1 :=
  ⟨pInt_one, by simp [redMod_one]⟩
lemma gN {p : ℕ} [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    GA p (OfNat.ofNat n : ℚ) n := by
  have h : (OfNat.ofNat n : ℚ) = (n : ℚ) := rfl
  rw [h]; exact GA.nat n
lemma GA.neg {p : ℕ} [Fact p.Prime] {a : ℚ} {x : ℕ}
    (ha : GA p a x) : GA p (-a) (nM p x) := by
  obtain ⟨h1, h2⟩ := pInt_neg ha.1
  exact ⟨h1, h2.trans (by rw [ha.2, natCast_negM])⟩
lemma GA.add {p : ℕ} [Fact p.Prime] {a b : ℚ} {x y : ℕ}
    (ha : GA p a x) (hb : GA p b y) : GA p (a + b) (aM p x y) := by
  obtain ⟨h1, h2⟩ := pInt_add ha.1 hb.1
  exact ⟨h1, h2.trans (by rw [ha.2, hb.2, natCast_addM])⟩
lemma GA.sub {p : ℕ} [Fact p.Prime] {a b : ℚ} {x y : ℕ}
    (ha : GA p a x) (hb : GA p b y) : GA p (a - b) (sM p x y) := by
  obtain ⟨h1, h2⟩ := pInt_sub ha.1 hb.1
  exact ⟨h1, h2.trans (by rw [ha.2, hb.2, natCast_subM])⟩
lemma GA.mul {p : ℕ} [Fact p.Prime] {a b : ℚ} {x y : ℕ}
    (ha : GA p a x) (hb : GA p b y) : GA p (a * b) (mM p x y) := by
  obtain ⟨h1, h2⟩ := pInt_mul ha.1 hb.1
  exact ⟨h1, h2.trans (by rw [ha.2, hb.2, natCast_mulM])⟩
lemma GA.pow {p : ℕ} [Fact p.Prime] {a : ℚ} {x : ℕ}
    (ha : GA p a x) (e : ℕ) (he : e < 2048 := by decide) : GA p (a ^ e) (pM p x e) := by
  obtain ⟨h1, h2⟩ := pInt_pow ha.1 e
  exact ⟨h1, h2.trans (by rw [ha.2, natCast_powM p x e he])⟩
lemma GA.div {p : ℕ} [Fact p.Prime] (hp2048 : p < 2048) {a b : ℚ} {x y : ℕ}
    (ha : GA p a x) (hb : GA p b y) (hy : y % p ≠ 0) : GA p (a / b) (dM p x y) := by
  have hyz : (y : ZMod p) ≠ 0 := mod_ne_zero_to_zmod hy
  obtain ⟨h1, h2⟩ := pInt_div ha.1 hb.1 (by rw [hb.2]; exact hyz)
  refine ⟨h1, h2.trans ?_⟩
  rw [ha.2, hb.2, div_eq_mul_inv, ← natCast_invM hp2048 hy]
  simp [dM]
lemma GA.ne_zero {p : ℕ} [Fact p.Prime] {a : ℚ} {x : ℕ}
    (ha : GA p a x) (hx : x % p ≠ 0) : a ≠ 0 :=
  ne_zero_of_redMod_ne_zero (by rw [ha.2]; exact mod_ne_zero_to_zmod hx)
def eval1M (p x : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: cs => aM p (ofIntM p c) (mM p x (eval1M p x cs))
def eval2M (p t h : ℕ) : List (List ℤ) → ℕ
  | [] => 0
  | r :: rs => aM p (eval1M p t r) (mM p h (eval2M p t h rs))
def eval3M (p t h a : ℕ) : List (List (List ℤ)) → ℕ
  | [] => 0
  | m :: ms => aM p (eval2M p t h m) (mM p a (eval3M p t h a ms))
lemma GA.eval1 {p : ℕ} [Fact p.Prime] {a : ℚ} {x : ℕ}
    (ha : GA p a x) (cs : List ℤ) : GA p (eval1 a cs) (eval1M p x cs) := by
  induction cs with
  | nil => exact gZ
  | cons c cs ih => exact (GA.int c).add (ha.mul ih)
lemma GA.eval2 {p : ℕ} [Fact p.Prime] {t h : ℚ} {t0 h0 : ℕ}
    (ht : GA p t t0) (hh : GA p h h0) (rows : List (List ℤ)) :
    GA p (eval2 t h rows) (eval2M p t0 h0 rows) := by
  induction rows with
  | nil => exact gZ
  | cons r rs ih => exact (ht.eval1 r).add (hh.mul ih)
lemma GA.eval3 {p : ℕ} [Fact p.Prime] {t h a : ℚ} {t0 h0 a0 : ℕ}
    (ht : GA p t t0) (hh : GA p h h0) (ha : GA p a a0) (mats : List (List (List ℤ))) :
    GA p (eval3 t h a mats) (eval3M p t0 h0 a0 mats) := by
  induction mats with
  | nil => exact gZ
  | cons m ms ih => exact (ht.eval2 hh m).add (ha.mul ih)
private lemma mSmNz {p : ℕ} (hp5 : 5 ≤ p) (hpP : Nat.Prime p) :
    2 % p ≠ 0 ∧ 3 % p ≠ 0 ∧ 4 % p ≠ 0 ∧ 6 % p ≠ 0 ∧ 8 % p ≠ 0 ∧ 32 % p ≠ 0 ∧ 128 % p ≠ 0 := by
  have hd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hd3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hd4 : ¬ p ∣ 4 := fun h => hd2 (hpP.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
  have hd6 : ¬ p ∣ 6 := fun h => by
    rcases hpP.dvd_mul.mp (show p ∣ 2 * 3 from h) with h2 | h3
    · exact hd2 h2
    · exact hd3 h3
  have hd8 : ¬ p ∣ 8 := fun h => hd2 (hpP.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))
  have hd32 : ¬ p ∣ 32 := fun h => hd2 (hpP.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from h))
  have hd128 : ¬ p ∣ 128 := fun h => hd2 (hpP.dvd_of_dvd_pow (show p ∣ 2 ^ 7 from h))
  exact ⟨fun h => hd2 (Nat.dvd_of_mod_eq_zero h), fun h => hd3 (Nat.dvd_of_mod_eq_zero h),
    fun h => hd4 (Nat.dvd_of_mod_eq_zero h), fun h => hd6 (Nat.dvd_of_mod_eq_zero h),
    fun h => hd8 (Nat.dvd_of_mod_eq_zero h), fun h => hd32 (Nat.dvd_of_mod_eq_zero h),
    fun h => hd128 (Nat.dvd_of_mod_eq_zero h)⟩
private lemma mNz {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a % p ≠ 0) (hb : b % p ≠ 0) : mM p a b % p ≠ 0 := by
  intro h
  have hz : (mM p a b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h)
  rw [natCast_mulM] at hz
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact mod_ne_zero_to_zmod ha h1
  · exact mod_ne_zero_to_zmod hb h2
private lemma pNz {p : ℕ} [Fact p.Prime] {a : ℕ} (e : ℕ)
    (he : e < 2048) (ha : a % p ≠ 0) : pM p a e % p ≠ 0 := by
  intro h
  have hz : (pM p a e : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h)
  rw [natCast_powM p a e he] at hz
  exact pow_ne_zero e (mod_ne_zero_to_zmod ha) hz
def IRF (S : Set ℚ) (f : ℚ → ℚ) : Prop :=
  ∃ num den : Polynomial ℚ, ∀ t ∈ S, den.eval t ≠ 0 ∧ f t = num.eval t / den.eval t
lemma IRF.const (S : Set ℚ) (c : ℚ) : IRF S (fun _ => c) :=
  ⟨Polynomial.C c, 1, fun _ _ => by simp⟩
lemma IRF.id (S : Set ℚ) : IRF S (fun t => t) :=
  ⟨Polynomial.X, 1, fun _ _ => by simp⟩
lemma IRF.neg {S : Set ℚ} {f : ℚ → ℚ} (hf : IRF S f) :
    IRF S (fun t => -f t) := by
  rcases hf with ⟨n, d, h⟩
  exact ⟨-n, d, fun t ht => by rcases h t ht with ⟨hd, heq⟩; exact ⟨hd, by simp [heq, neg_div]⟩⟩
lemma IRF.add {S : Set ℚ} {f g : ℚ → ℚ} (hf : IRF S f) (hg : IRF S g) :
    IRF S (fun t => f t + g t) := by
  rcases hf with ⟨n1, d1, h1⟩; rcases hg with ⟨n2, d2, h2⟩
  refine ⟨n1 * d2 + n2 * d1, d1 * d2, fun t ht => ?_⟩
  rcases h1 t ht with ⟨hd1, hf1⟩; rcases h2 t ht with ⟨hd2, hg2⟩
  refine ⟨by simp [hd1, hd2], ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, hf1, hg2]; field_simp [hd1, hd2]
lemma IRF.sub {S : Set ℚ} {f g : ℚ → ℚ} (hf : IRF S f) (hg : IRF S g) :
    IRF S (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
lemma IRF.mul {S : Set ℚ} {f g : ℚ → ℚ} (hf : IRF S f) (hg : IRF S g) :
    IRF S (fun t => f t * g t) := by
  rcases hf with ⟨n1, d1, h1⟩; rcases hg with ⟨n2, d2, h2⟩
  refine ⟨n1 * n2, d1 * d2, fun t ht => ?_⟩
  rcases h1 t ht with ⟨hd1, hf1⟩; rcases h2 t ht with ⟨hd2, hg2⟩
  refine ⟨by simp [hd1, hd2], ?_⟩
  simp only [Polynomial.eval_mul, hf1, hg2]; field_simp [hd1, hd2]
lemma IRF.pow {S : Set ℚ} {f : ℚ → ℚ} (hf : IRF S f) (k : ℕ) :
    IRF S (fun t => f t ^ k) := by
  induction k with
  | zero => simpa using IRF.const S 1
  | succ k ih => simpa [pow_succ] using ih.mul hf
lemma IRF.div {S : Set ℚ} {f g : ℚ → ℚ} (hf : IRF S f) (hg : IRF S g)
    (hgnz : ∀ t ∈ S, g t ≠ 0) : IRF S (fun t => f t / g t) := by
  rcases hf with ⟨n1, d1, h1⟩; rcases hg with ⟨n2, d2, h2⟩
  refine ⟨n1 * d2, d1 * n2, fun t ht => ?_⟩
  rcases h1 t ht with ⟨hd1, hf1⟩; rcases h2 t ht with ⟨hd2, hg2⟩
  have hn2 : n2.eval t ≠ 0 := fun h0 => hgnz t ht (by rw [hg2, h0, zero_div])
  refine ⟨by simp [hd1, hn2], ?_⟩
  simp only [Polynomial.eval_mul, hf1, hg2]; field_simp [hd1, hd2, hn2]
lemma poly_polyBounded (P : Polynomial ℚ) :
    ∃ C D : ℕ, 1 ≤ C ∧ ∀ t : ℚ, ratH (P.eval t) ≤ C * (ratH t + 1) ^ D := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Cp, Dp, hCp, hp⟩ := hp
    obtain ⟨Cq, Dq, hCq, hq⟩ := hq
    refine ⟨2 * Cp * Cq, Dp + Dq, by nlinarith, fun t => ?_⟩
    rw [Polynomial.eval_add]
    calc ratH (p.eval t + q.eval t)
        ≤ 2 * ratH (p.eval t) * ratH (q.eval t) := ratH_add _ _
      _ ≤ 2 * (Cp * (ratH t + 1) ^ Dp) * (Cq * (ratH t + 1) ^ Dq) := by gcongr; exact hp t; exact hq t
      _ = 2 * Cp * Cq * (ratH t + 1) ^ (Dp + Dq) := by rw [pow_add]; ring
  | monomial n a =>
    refine ⟨ratH a, n, ratH_pos a, fun t => ?_⟩
    rw [Polynomial.eval_monomial]
    calc ratH (a * t ^ n) ≤ ratH a * ratH (t ^ n) := ratH_mul _ _
      _ ≤ ratH a * ratH t ^ n := by gcongr; exact ratH_pow t n
      _ ≤ ratH a * (ratH t + 1) ^ n := by gcongr; exact Nat.le_succ _
lemma IRF.polyBounded {S : Set ℚ} {f : ℚ → ℚ} (hf : IRF S f) :
    ∃ C D : ℕ, 1 ≤ C ∧ ∀ t ∈ S, ratH (f t) ≤ C * (ratH t + 1) ^ D := by
  obtain ⟨num, den, hnd⟩ := hf
  obtain ⟨Cn, Dn, hCn, hn⟩ := poly_polyBounded num
  obtain ⟨Cd, Dd, hCd, hd⟩ := poly_polyBounded den
  refine ⟨Cn * Cd, Dn + Dd, Nat.mul_pos hCn hCd, fun t ht => ?_⟩
  rw [(hnd t ht).2]
  calc ratH (num.eval t / den.eval t)
      ≤ ratH (num.eval t) * ratH (den.eval t) := ratH_div _ _
    _ ≤ (Cn * (ratH t + 1) ^ Dn) * (Cd * (ratH t + 1) ^ Dd) := by gcongr; exact hn t; exact hd t
    _ = Cn * Cd * (ratH t + 1) ^ (Dn + Dd) := by rw [pow_add]; ring
section Surface
variable {K : Type*} [Field K]
def sfH2 (t : K) : K × K × K × K :=
  let (m, n, C) := parameters t
  let N := n ^ 2 - 1
  let Hx := N
  let Hy := m * n * N
  let W := phi C Hx (-Hy)
  (Hx, Hy, W.1, W.2)
def familyAt (t : K) : K × K × (Fin 22 → K × K) :=
  let (x, y, z, w) := sfH2 t
  allSections t x y z w
def familyAB (t : K) : K × K :=
  let (x, y, z, w) := sfH2 t
  let ((a, b, c, d, e, f), _) := sextuple t x y z w
  let (A, B, _, _) := coefficients (sym6 a b c d e f)
  (A, B)
lemma surfaceFirstNegH2_on_T (t : K)
    (hN1 : (parameters t).2.1 ^ 2 - 1 + 1 ≠ 0) :
    let C := (parameters t).2.2
    let (x, y, z, w) := sfH2 t
    y ^ 2 = x * (x + 1) * (x + C) ∧
    w ^ 2 = z * (z ^ 2 + (4 - 2 * C) * z + C ^ 2) := by
  dsimp only [sfH2, phi]
  set m := (parameters t).1
  set n := (parameters t).2.1
  set C := (parameters t).2.2
  have hC : C = (m ^ 2 - 1) * (n ^ 2 - 1) := rfl
  have hH : (m * n * (n ^ 2 - 1)) ^ 2 = (n ^ 2 - 1) * ((n ^ 2 - 1) + 1) * ((n ^ 2 - 1) + C) := by
    rw [hC]; ring
  refine ⟨hH, ?_⟩
  have hH' : m ^ 2 * n ^ 2 * (n ^ 2 - 1) ^ 2 = (n ^ 2 - 1) * ((n ^ 2 - 1) + 1) * ((n ^ 2 - 1) + C) := by
    linear_combination hH
  field_simp [hN1]
  rw [hH']
  ring
end Surface
def parametersM (p t : ℕ) : ℕ × ℕ × ℕ :=
  let m := sM p (dM p (mM p 2 t) (sM p 1 (pM p t 2))) 1
  let n := dM p m (aM p 1 m)
  (m, n, mM p (sM p (pM p m 2) 1) (sM p (pM p n 2) 1))
def phiM (p C x y : ℕ) : ℕ × ℕ :=
  (pM p (dM p y (aM p x 1)) 2,
   mM p y (sM p 1 (dM p (sM p 1 C) (pM p (aM p x 1) 2))))
def psiM (p C z w : ℕ) : ℕ × ℕ :=
  (sM p (pM p (dM p w (mM p 2 z)) 2) 1,
   dM p (mM p w (sM p 1 (dM p (pM p C 2) (pM p z 2)))) 8)
def abscissaM (p C x o s : ℕ) : ℕ :=
  sM p (sM p (sM p (pM p s 2) (aM p 1 C)) x) o
def sfH2M (p t : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (m, n, C) := parametersM p t
  let N := sM p (pM p n 2) 1
  let Hx := N
  let Hy := mM p (mM p m n) N
  let W := phiM p C Hx (nM p Hy)
  (Hx, Hy, W.1, W.2)
def productsM (p t x y z w : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (m, n, C) := parametersM p t
  let N := sM p (pM p n 2) 1
  let (p0, v0) := psiM p C z w
  let tangent := dM p (aM p (aM p (mM p 3 (pM p x 2))
    (mM p (mM p 2 (aM p 1 C)) x)) C) (mM p 2 y)
  let X := abscissaM p C x x tangent
  let Y := sM p (mM p tangent (sM p x X)) y
  let slope := dM p (sM p Y (mM p (mM p m n) N)) (sM p X N)
  let sx := abscissaM p C X N slope
  let sy := sM p (mM p slope (sM p N sx)) (mM p (mM p m n) N)
  let chord := dM p (aM p v0 sy) (sM p p0 sx)
  let q0 := abscissaM p C p0 sx chord
  let ord := sM p (mM p chord (sM p p0 q0)) v0
  let ratio (k : ℕ) : ℕ :=
    dM p (mM p (sM p v0 (mM p chord (aM p p0 k)))
      (sM p (dM p y (aM p x k)) tangent))
      (sM p (mM p (mM p m n) N) (mM p slope (aM p N k)))
  let a := ratio 0
  let r := dM p w (mM p 2 z)
  let g := dM p (mM p n (ratio 1)) r
  (p0, q0, a, r, g, dM p ord (mM p q0 g), dM p v0 (mM p p0 r))
def derivativeM (p i j k v partner : ℕ) : ℕ :=
  let s := aM p (aM p (aM p i j) k) v
  let c := aM p (mM p (mM p i j) k)
    (mM p (aM p (aM p (mM p i j) (mM p i k)) (mM p j k)) v)
  let d := mM p (mM p (mM p i j) k) v
  sM p (mM p (mM p 2 (aM p s (mM p partner (sM p 1 d)))) (sM p 1 d))
    (mM p 4 (aM p s c))
def lMM (p i j k partner v ell root marks : ℕ) : ℕ :=
  dM p (derivativeM p i j k v partner)
    (mM p (mM p (mM p 4 marks) root) (aM p (mM p v root) ell))
def sextupleM (p t x y z w : ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Marks ℕ :=
  let (m, n, _) := parametersM p t
  let (p0, q0, a, r, g, u, v) := productsM p t x y z w
  let b := dM p (sM p (pM p m 2) 1) a
  let c := dM p p0 a
  let d := dM p q0 a
  let ell := dM p (sM p (sM p (aM p a b) c) d) (mM p 2 (sM p m n))
  let total := sM p (aM p a b) (mM p (mM p 2 m) ell)
  let delta := dM p (mM p (mM p (mM p r g) u) v) (mM p m n)
  let e := dM p (aM p total delta) 2
  let f := dM p (sM p total delta) 2
  let mk : Marks ℕ :=
    { m01 := m, m02 := r, m03 := g,
       m04 := lMM p a c d b e ell n (mM p r g),
       m05 := lMM p a c d b f ell n (mM p r g),
       m12 := u, m13 := v,
       m14 := lMM p b c d a e ell n (mM p u v),
       m15 := lMM p b c d a f ell n (mM p u v),
       m23 := n,
       m24 := lMM p c a b d e ell m (mM p r u),
       m25 := lMM p c a b d f ell m (mM p r u),
       m34 := lMM p d a b c e ell m (mM p g v),
       m35 := lMM p d a b c f ell m (mM p g v),
       m45 := ell }
  ((a, b, c, d, e, f), mk)
def s4M (p a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (aM p (aM p (aM p a b) c) d,
   aM p (aM p (aM p (aM p (aM p (mM p a b) (mM p a c)) (mM p a d))
     (mM p b c)) (mM p b d)) (mM p c d),
   aM p (aM p (aM p (mM p (mM p a b) c) (mM p (mM p a b) d))
     (mM p (mM p a c) d)) (mM p (mM p b c) d),
   mM p (mM p (mM p a b) c) d)
def s5M (p a b c d e : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (aM p (aM p (aM p (aM p a b) c) d) e,
   aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (mM p a b)
     (mM p a c)) (mM p a d)) (mM p a e)) (mM p b c)) (mM p b d)) (mM p b e))
     (mM p c d)) (mM p c e)) (mM p d e),
   aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p
     (mM p (mM p a b) c) (mM p (mM p a b) d)) (mM p (mM p a b) e))
     (mM p (mM p a c) d)) (mM p (mM p a c) e)) (mM p (mM p a d) e))
     (mM p (mM p b c) d)) (mM p (mM p b c) e)) (mM p (mM p b d) e))
     (mM p (mM p c d) e),
   aM p (aM p (aM p (aM p (mM p (mM p (mM p a b) c) d)
     (mM p (mM p (mM p a b) c) e)) (mM p (mM p (mM p a b) d) e))
     (mM p (mM p (mM p a c) d) e)) (mM p (mM p (mM p b c) d) e),
   mM p (mM p (mM p (mM p a b) c) d) e)
def s6M (p a b c d e f : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (aM p (aM p (aM p (aM p (aM p a b) c) d) e) f,
   aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p
     (aM p (aM p (mM p a b) (mM p a c)) (mM p a d)) (mM p a e)) (mM p a f))
     (mM p b c)) (mM p b d)) (mM p b e)) (mM p b f))
     (mM p c d)) (mM p c e)) (mM p c f)) (mM p d e)) (mM p d f)) (mM p e f),
   aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p
     (aM p (aM p (aM p (aM p (aM p (aM p (aM p
     (mM p (mM p a b) c) (mM p (mM p a b) d)) (mM p (mM p a b) e)) (mM p (mM p a b) f))
     (mM p (mM p a c) d)) (mM p (mM p a c) e)) (mM p (mM p a c) f))
     (mM p (mM p a d) e)) (mM p (mM p a d) f)) (mM p (mM p a e) f))
     (mM p (mM p b c) d)) (mM p (mM p b c) e)) (mM p (mM p b c) f))
     (mM p (mM p b d) e)) (mM p (mM p b d) f)) (mM p (mM p b e) f))
     (mM p (mM p c d) e)) (mM p (mM p c d) f)) (mM p (mM p c e) f)) (mM p (mM p d e) f),
   aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p (aM p
     (aM p (aM p (mM p (mM p (mM p a b) c) d) (mM p (mM p (mM p a b) c) e))
     (mM p (mM p (mM p a b) c) f)) (mM p (mM p (mM p a b) d) e))
     (mM p (mM p (mM p a b) d) f)) (mM p (mM p (mM p a b) e) f))
     (mM p (mM p (mM p a c) d) e)) (mM p (mM p (mM p a c) d) f))
     (mM p (mM p (mM p a c) e) f)) (mM p (mM p (mM p a d) e) f))
     (mM p (mM p (mM p b c) d) e)) (mM p (mM p (mM p b c) d) f))
     (mM p (mM p (mM p b c) e) f)) (mM p (mM p (mM p b d) e) f))
     (mM p (mM p (mM p c d) e) f),
   aM p (aM p (aM p (aM p (aM p (mM p (mM p (mM p (mM p a b) c) d) e)
     (mM p (mM p (mM p (mM p a b) c) d) f))
     (mM p (mM p (mM p (mM p a b) c) e) f))
     (mM p (mM p (mM p (mM p a b) d) e) f))
     (mM p (mM p (mM p (mM p a c) d) e) f))
     (mM p (mM p (mM p (mM p b c) d) e) f),
   mM p (mM p (mM p (mM p (mM p a b) c) d) e) f)
def cfM (p : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, b, c, d, e, f) := s
  let u := sM p (mM p a a) (mM p 4 b)
  let X := dM p (mM p 3 (sM p (aM p (aM p (sM p (aM p (mM p (nM p u) u)
    (mM p (mM p 56 a) a)) (mM p 128 b)) (mM p 64 d)) (mM p 128 f)) 256)) 32
  let Y := dM p (mM p 27 (aM p (aM p (aM p (sM p (sM p (sM p (aM p
    (mM p (mM p (mM p (nM p 3) a) u) u) (mM p 16 (pM p a 3)))
    (mM p (mM p 32 u) c)) (mM p (mM p 128 a) b)) (mM p (mM p 64 a) d))
    (mM p 256 a)) (mM p 512 c)) (mM p 256 e))) 128
  let r := aM p (mM p a u) (mM p 8 c)
  let H := dM p (mM p 81 (aM p (sM p (aM p (mM p r r) (mM p (mM p 8 e) r))
    (mM p (mM p u u) f)) (mM p (mM p 64 f) (aM p d f)))) 4
  let m := dM p (mM p (nM p 3) a) 2
  let A := dM p (sM p (sM p (aM p (sM p (pM p m 4)
    (mM p (mM p 6 X) (pM p m 2))) (mM p (mM p 8 Y) m))
    (mM p 3 (pM p X 2))) H) 4
  let B := sM p (pM p Y 2) (mM p X (aM p (pM p X 2) A))
  (A, B, X, Y)
def qEvalM (p : ℕ) (F : ℕ × ℕ × ℕ × ℕ × ℕ) (u : ℕ) : ℕ :=
  aM p (aM p (aM p (aM p F.1 (mM p F.2.1 u)) (mM p F.2.2.1 (pM p u 2)))
    (mM p F.2.2.2.1 (pM p u 3))) (mM p F.2.2.2.2 (pM p u 4))
def qM (p a b : ℕ) (rest : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (s, j, v, pp) := rest
  let q0 := sM p (dM p (pM p a 2) 4) b
  let q1 := dM p (nM p a) 2
  let q2 := dM p 1 4
  let g0 := sM p (aM p (dM p (mM p (sM p s a) (sM p (nM p a) s)) 4) j) b
  let g1 := dM p (sM p s a) 2
  let c0 := aM p (mM p q0 (sM p (pM p g0 2) (mM p 4 pp))) (mM p (mM p 4 pp) (pM p q0 2))
  let c1 := aM p (aM p (aM p (sM p (mM p 4 v) (mM p (mM p 2 s) g0))
    (mM p q0 (sM p (mM p (mM p 2 g0) g1) (mM p 4 v))))
    (mM p q1 (sM p (pM p g0 2) (mM p 4 pp)))) (mM p (mM p (mM p 8 pp) q0) q1)
  let c2 := aM p (aM p (aM p (aM p (sM p (mM p 4 (aM p 1 j))
    (mM p 2 (aM p g0 (mM p s g1)))) (mM p q0 (pM p g1 2)))
    (mM p q1 (sM p (mM p (mM p 2 g0) g1) (mM p 4 v))))
    (mM p q2 (sM p (pM p g0 2) (mM p 4 pp))))
    (mM p (mM p 4 pp) (aM p (pM p q1 2) (mM p (mM p 2 q0) q2)))
  let c3 := aM p (aM p (aM p (mM p (nM p 2) g1) (mM p q1 (pM p g1 2)))
    (mM p q2 (sM p (mM p (mM p 2 g0) g1) (mM p 4 v)))) (mM p (mM p (mM p 8 pp) q1) q2)
  let c4 := aM p (mM p q2 (pM p g1 2)) (mM p (mM p 4 pp) (pM p q2 2))
  (c0, c1, c2, c3, c4)
def dfM (p : ℕ) (F : ℕ × ℕ × ℕ × ℕ × ℕ) (z v sc : ℕ) : ℕ × ℕ :=
  let f := qEvalM p F z
  let g := aM p (aM p (aM p F.2.1 (mM p (mM p 2 F.2.2.1) z))
    (mM p (mM p 3 F.2.2.2.1) (pM p z 2))) (mM p (mM p 4 F.2.2.2.2) (pM p z 3))
  let h := aM p (aM p (mM p 2 F.2.2.1) (mM p (mM p 6 F.2.2.2.1) z))
    (mM p (mM p 12 F.2.2.2.2) (pM p z 2))
  let j := aM p (mM p 6 F.2.2.2.1) (mM p (mM p 24 F.2.2.2.2) z)
  let x := sM p (dM p (mM p (mM p 9 g) g) (mM p 4 f)) (mM p 3 h)
  let y := dM p (mM p (mM p 3 v) (sM p (dM p (mM p (mM p 9 g)
    (sM p (mM p (mM p 2 h) f) (mM p g g))) (mM p (mM p 4 f) f)) (mM p 3 j))) 2
  (dM p x (pM p sc 2), dM p y (pM p sc 3))
def prM (p : ℕ) (F : ℕ × ℕ × ℕ × ℕ × ℕ) (a : ℕ) (rest : ℕ × ℕ × ℕ × ℕ) (mark : ℕ) : ℕ × ℕ :=
  let (s, j, _, _) := rest
  let r := mM p 2 mark
  let d := mM p r r
  let h0 := aM p (aM p (dM p (sM p (sM p (mM p 3 (aM p (mM p a a) d))
    (mM p (mM p 2 a) s)) (mM p s s)) 4) 1) j
  let h1 := dM p (sM p (mM p 3 a) s) 2
  let g2 := aM p (aM p F.2.2.1 (mM p (mM p 3 F.2.2.2.1) a)) (mM p (mM p 6 F.2.2.2.2) (pM p a 2))
  let g3 := aM p F.2.2.2.1 (mM p (mM p 4 F.2.2.2.2) a)
  let g4 := F.2.2.2.2
  let x := sM p (dM p (mM p 9 (pM p h0 2)) d) (mM p 6 g2)
  let y := dM p (mM p 27 (aM p (sM p (pM p h0 3) (mM p (mM p g2 h0) d))
    (mM p (mM p (sM p (mM p g3 h1) (mM p (mM p 2 g4) h0)) d) d))) (pM p r 3)
  (x, y)
def qnM (p : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) (f : ℕ) : ℕ × ℕ :=
  let (a, b, c, _, e) := s
  let g := sM p (sM p (sM p (sM p (sM p (aM p (aM p (sM p (aM p (aM p (aM p
    (mM p (nM p 2) (pM p a 3)) (mM p (mM p a a) e)) (mM p (mM p a a) f))
    (mM p (mM p (mM p 2 a) e) f)) (mM p (mM p (mM p 3 e) f) f)) (pM p f 3))
    (mM p (mM p 8 a) b)) (mM p (mM p 4 b) e)) (mM p (mM p 4 b) f))
    (mM p 16 c)) (mM p 24 e)) (mM p 8 f)
  (dM p (mM p 3 (aM p (sM p f a) (mM p 2 e))) 2, dM p (mM p 9 g) 4)
def xiM (p t h a : ℕ) : ℕ :=
  let (m, _, _) := parametersM p t
  let b := dM p (sM p (mM p m m) 1) a
  let u := aM p (aM p (mM p h h) (mM p (mM p 2 m) h)) 1
  dM p (mM p t (sM p (aM p (mM p (aM p (aM p (mM p (mM p t h) h)
    (mM p (mM p 2 m) h)) 1) a)
    (mM p (mM p (mM p 2 (sM p t 1)) h) (aM p (mM p m h) 1)))
    (mM p (aM p (aM p (mM p h h) (mM p (mM p (mM p 2 m) t) h)) t) b)))
    (mM p (sM p t 1) u)
def xrM (p t h a : ℕ) : ℕ :=
  let U := aM p (mM p (sM p 1 (pM p t 2)) (aM p (pM p h 2) 1))
    (mM p (mM p 2 (sM p (aM p (pM p t 2) (mM p 2 t)) 1)) h)
  dM p (eval3M p t h a extraRootGrid)
    (mM p (mM p (mM p (mM p (mM p 8 (pM p t 2)) (pM p (sM p t 1) 8))
      (pM p (aM p t 1) 5)) (pM p a 3)) (pM p U 3))
def famABM (p t : ℕ) : ℕ × ℕ :=
  let (x, y, z, w) := sfH2M p t
  let ((a, b, c, d, e, f), _) := sextupleM p t x y z w
  let (A, B, _, _) := cfM p (s6M p a b c d e f)
  (A, B)
def asOfM (p t0 a0 b0 c0 d0 e0 f0 : ℕ) (mk0 : Marks ℕ) : ℕ × ℕ × (Fin 22 → ℕ × ℕ) :=
  let (A0, B0, X0, Y0) := cfM p (s6M p a0 b0 c0 d0 e0 f0)
  let F010 := qM p (aM p a0 b0) (mM p a0 b0) (s4M p c0 d0 e0 f0)
  let F020 := qM p (aM p a0 c0) (mM p a0 c0) (s4M p b0 d0 e0 f0)
  let F030 := qM p (aM p a0 d0) (mM p a0 d0) (s4M p b0 c0 e0 f0)
  let F040 := qM p (aM p a0 e0) (mM p a0 e0) (s4M p b0 c0 d0 f0)
  let F050 := qM p (aM p a0 f0) (mM p a0 f0) (s4M p b0 c0 d0 e0)
  let F120 := qM p (aM p b0 c0) (mM p b0 c0) (s4M p a0 d0 e0 f0)
  let F130 := qM p (aM p b0 d0) (mM p b0 d0) (s4M p a0 c0 e0 f0)
  let F140 := qM p (aM p b0 e0) (mM p b0 e0) (s4M p a0 c0 d0 f0)
  let F150 := qM p (aM p b0 f0) (mM p b0 f0) (s4M p a0 c0 d0 e0)
  let F230 := qM p (aM p c0 d0) (mM p c0 d0) (s4M p a0 b0 e0 f0)
  let F240 := qM p (aM p c0 e0) (mM p c0 e0) (s4M p a0 b0 d0 f0)
  let F250 := qM p (aM p c0 f0) (mM p c0 f0) (s4M p a0 b0 d0 e0)
  let F340 := qM p (aM p d0 e0) (mM p d0 e0) (s4M p a0 b0 c0 f0)
  let F350 := qM p (aM p d0 f0) (mM p d0 f0) (s4M p a0 b0 c0 e0)
  let F450 := qM p (aM p e0 f0) (mM p e0 f0) (s4M p a0 b0 c0 d0)
  let chart0 := (nM p (aM p (mM p 3 (pM p X0 2)) (mM p 4 A0)), mM p 8 Y0, mM p (nM p 6) X0, 0, 1)
  let (z40, v40) := qnM p (s5M p a0 b0 c0 d0 f0) e0
  let (z50, v50) := qnM p (s5M p a0 b0 c0 d0 e0) f0
  let v010 := dM p (mM p (sM p a0 b0) (aM p (sM p (dM p (pM p (sM p a0 b0) 2) 4) 1)
    (mM p (mM p (mM p c0 d0) e0) f0))) 2
  let v230 := dM p (mM p (sM p c0 d0) (aM p (sM p (dM p (pM p (sM p c0 d0) 2) 4) 1)
    (mM p (mM p (mM p a0 b0) e0) f0))) 2
  let h10 := dM p e0 (aM p mk0.m45 1); let h20 := dM p f0 (aM p mk0.m45 1)
  let pts0 : Fin 22 → ℕ × ℕ := fun i => match i.val with
    | 0 => (X0, Y0)
    | 1 => prM p F010 (aM p a0 b0) (s4M p c0 d0 e0 f0) mk0.m01
    | 2 => prM p F020 (aM p a0 c0) (s4M p b0 d0 e0 f0) mk0.m02
    | 3 => prM p F030 (aM p a0 d0) (s4M p b0 c0 e0 f0) mk0.m03
    | 4 => prM p F040 (aM p a0 e0) (s4M p b0 c0 d0 f0) mk0.m04
    | 5 => prM p F050 (aM p a0 f0) (s4M p b0 c0 d0 e0) mk0.m05
    | 6 => prM p F120 (aM p b0 c0) (s4M p a0 d0 e0 f0) mk0.m12
    | 7 => prM p F130 (aM p b0 d0) (s4M p a0 c0 e0 f0) mk0.m13
    | 8 => prM p F140 (aM p b0 e0) (s4M p a0 c0 d0 f0) mk0.m14
    | 9 => prM p F150 (aM p b0 f0) (s4M p a0 c0 d0 e0) mk0.m15
    | 10 => prM p F230 (aM p c0 d0) (s4M p a0 b0 e0 f0) mk0.m23
    | 11 => prM p F240 (aM p c0 e0) (s4M p a0 b0 d0 f0) mk0.m24
    | 12 => prM p F250 (aM p c0 f0) (s4M p a0 b0 d0 e0) mk0.m25
    | 13 => prM p F340 (aM p d0 e0) (s4M p a0 b0 c0 f0) mk0.m34
    | 14 => prM p F350 (aM p d0 f0) (s4M p a0 b0 c0 e0) mk0.m35
    | 15 => prM p F450 (aM p e0 f0) (s4M p a0 b0 c0 d0) mk0.m45
    | 16 => dfM p F010 0 v010 1
    | 17 => dfM p F230 0 v230 1
    | 18 => dfM p chart0 z40 v40 6
    | 19 => dfM p chart0 z50 v50 6
    | 20 => dfM p F040 (xiM p t0 h10 a0) (xrM p t0 h10 a0) 1
    | _ => dfM p F050 (xiM p t0 h20 a0) (xrM p t0 h20 a0) 1
  (A0, B0, pts0)
def famAtM (p t : ℕ) : ℕ × ℕ × (Fin 22 → ℕ × ℕ) :=
  let (x, y, z, w) := sfH2M p t
  let ((a, b, c, d, e, f), mk) := sextupleM p t x y z w
  asOfM p t a b c d e f mk
def nzM (p a : ℕ) : Bool := (a % p) != 0
def vABC (p t0 m n N x y z X sx p0 slope r q0 g a u vk : ℕ) : Bool :=
  nzM p (sM p 1 (pM p t0 2)) && nzM p (aM p 1 m) && nzM p t0 && nzM p m && nzM p n &&
  nzM p (sM p m n) && nzM p (aM p N 1) && nzM p z && nzM p y && nzM p (sM p X N) &&
  nzM p (sM p p0 sx) && nzM p x && nzM p (aM p x 1) &&
  nzM p (sM p (mM p (mM p m n) N) (mM p slope N)) &&
  nzM p (sM p (mM p (mM p m n) N) (mM p slope (aM p N 1))) &&
  nzM p r && nzM p q0 && nzM p p0 && nzM p g && nzM p a && nzM p u && nzM p vk
private lemma vABCs {p t0 m n N x y z X sx p0 slope r q0 g a u vk : ℕ}
    (h : vABC p t0 m n N x y z X sx p0 slope r q0 g a u vk = true) :
    sM p 1 (pM p t0 2) % p ≠ 0 ∧ aM p 1 m % p ≠ 0 ∧ t0 % p ≠ 0 ∧ m % p ≠ 0 ∧ n % p ≠ 0 ∧
    sM p m n % p ≠ 0 ∧ aM p N 1 % p ≠ 0 ∧ z % p ≠ 0 ∧ y % p ≠ 0 ∧ sM p X N % p ≠ 0 ∧
    sM p p0 sx % p ≠ 0 ∧ x % p ≠ 0 ∧ aM p x 1 % p ≠ 0 ∧
    sM p (mM p (mM p m n) N) (mM p slope N) % p ≠ 0 ∧
    sM p (mM p (mM p m n) N) (mM p slope (aM p N 1)) % p ≠ 0 ∧
    r % p ≠ 0 ∧ q0 % p ≠ 0 ∧ p0 % p ≠ 0 ∧ g % p ≠ 0 ∧ a % p ≠ 0 ∧ u % p ≠ 0 ∧ vk % p ≠ 0 := by
  dsimp only [vABC, nzM] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
def chkABM (p t0 : ℕ) : Bool :=
  let (m, n, C) := parametersM p t0
  let N := sM p (pM p n 2) 1
  let (x, y, z, w) := sfH2M p t0
  let (p0, v0) := psiM p C z w
  let tangent := dM p (aM p (aM p (mM p 3 (pM p x 2))
    (mM p (mM p 2 (aM p 1 C)) x)) C) (mM p 2 y)
  let X := abscissaM p C x x tangent
  let Y := sM p (mM p tangent (sM p x X)) y
  let slope := dM p (sM p Y (mM p (mM p m n) N)) (sM p X N)
  let sx := abscissaM p C X N slope
  let sy := sM p (mM p slope (sM p N sx)) (mM p (mM p m n) N)
  let chord := dM p (aM p v0 sy) (sM p p0 sx)
  let q0 := abscissaM p C p0 sx chord
  let (_, _, a, r, g, u, vk) := productsM p t0 x y z w
  vABC p t0 m n N x y z X sx p0 slope r q0 g a u vk
def vAllS (p t0 a b c d e f : ℕ) (mk : Marks ℕ) : Bool :=
  let m := mk.m01; let n := mk.m23; let ell := mk.m45
  let (A, _, X, Y) := cfM p (s6M p a b c d e f)
  let h1 := dM p e (aM p ell 1); let h2 := dM p f (aM p ell 1)
  let U1 := aM p (mM p (sM p 1 (pM p t0 2)) (aM p (pM p h1 2) 1))
    (mM p (mM p 2 (sM p (aM p (pM p t0 2) (mM p 2 t0)) 1)) h1)
  let U2 := aM p (mM p (sM p 1 (pM p t0 2)) (aM p (pM p h2 2) 1))
    (mM p (mM p 2 (sM p (aM p (pM p t0 2) (mM p 2 t0)) 1)) h2)
  let u1 := aM p (aM p (mM p h1 h1) (mM p (mM p 2 m) h1)) 1
  let u2 := aM p (aM p (mM p h2 h2) (mM p (mM p 2 m) h2)) 1
  let F01 := qM p (aM p a b) (mM p a b) (s4M p c d e f)
  let F04 := qM p (aM p a e) (mM p a e) (s4M p b c d f)
  let F05 := qM p (aM p a f) (mM p a f) (s4M p b c d e)
  let F23 := qM p (aM p c d) (mM p c d) (s4M p a b e f)
  let chart := (nM p (aM p (mM p 3 (pM p X 2)) (mM p 4 A)), mM p 8 Y, mM p (nM p 6) X, 0, 1)
  let (z4, v4) := qnM p (s5M p a b c d f) e
  let (z5, v5) := qnM p (s5M p a b c d e) f
  let v01 := dM p (mM p (sM p a b) (aM p (sM p (dM p (pM p (sM p a b) 2) 4) 1)
    (mM p (mM p (mM p c d) e) f))) 2
  let v23 := dM p (mM p (sM p c d) (aM p (sM p (dM p (pM p (sM p c d) 2) 4) 1)
    (mM p (mM p (mM p a b) e) f))) 2
  nzM p (sM p t0 1) && nzM p (aM p t0 1) &&
  nzM p ell && nzM p (aM p ell 1) && nzM p (sM p ell 1) &&
  nzM p (aM p (mM p e n) ell) && nzM p (aM p (mM p f n) ell) &&
  nzM p (aM p (mM p e m) ell) && nzM p (aM p (mM p f m) ell) &&
  nzM p mk.m04 && nzM p mk.m05 && nzM p mk.m14 && nzM p mk.m15 &&
  nzM p mk.m24 && nzM p mk.m25 && nzM p mk.m34 && nzM p mk.m35 &&
  nzM p v01 && nzM p v23 && nzM p v4 && nzM p v5 &&
  nzM p U1 && nzM p U2 && nzM p u1 && nzM p u2 &&
  nzM p (xrM p t0 h1 a) && nzM p (xrM p t0 h2 a) &&
  nzM p (qEvalM p F01 0) && nzM p (qEvalM p F23 0) &&
  nzM p (qEvalM p chart z4) && nzM p (qEvalM p chart z5) &&
  nzM p (qEvalM p F04 (xiM p t0 h1 a)) && nzM p (qEvalM p F05 (xiM p t0 h2 a))
def chkAllM (p t0 : ℕ) : Bool :=
  let (x, y, z, w) := sfH2M p t0
  let ((a, b, c, d, e, f), mk) := sextupleM p t0 x y z w
  chkABM p t0 && vAllS p t0 a b c d e f mk
def ValidAB_Q (t : ℚ) : Prop :=
  let (m, n, C) := parameters t
  let N := n ^ 2 - 1
  let (x, y, z, w) := sfH2 t
  let (p0, v0) := psi C z w
  let tangent := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
  let X := abscissa C x x tangent
  let Y := tangent * (x - X) - y
  let slope := (Y - m * n * N) / (X - N)
  let sx := abscissa C X N slope
  let sy := slope * (N - sx) - m * n * N
  let chord := (v0 + sy) / (p0 - sx)
  let q0 := abscissa C p0 sx chord
  let (_, _, a, r, g, u, vk) := products t x y z w
  (1 - t ^ 2 ≠ 0) ∧ (1 + m ≠ 0) ∧ (t ≠ 0) ∧ (m ≠ 0) ∧ (n ≠ 0) ∧ (m - n ≠ 0) ∧
  (N + 1 ≠ 0) ∧ (z ≠ 0) ∧ (y ≠ 0) ∧ (X - N ≠ 0) ∧ (p0 - sx ≠ 0) ∧
  (x ≠ 0) ∧ (x + 1 ≠ 0) ∧
  (m * n * N - slope * N ≠ 0) ∧ (m * n * N - slope * (N + 1) ≠ 0) ∧
  (r ≠ 0) ∧ (q0 ≠ 0) ∧ (p0 ≠ 0) ∧ (g ≠ 0) ∧ (a ≠ 0) ∧ (u ≠ 0) ∧ (vk ≠ 0)
section GoodAtSteps
variable {p : ℕ} [Fact p.Prime]
private lemma parG (hp2048 : p < 2048) {t : ℚ} {t0 : ℕ}
    (ht : GA p t t0)
    (h1t : sM p 1 (pM p t0 2) % p ≠ 0)
    (h1m : aM p 1 (parametersM p t0).1 % p ≠ 0) :
    GA p (parameters t).1 (parametersM p t0).1 ∧
    GA p (parameters t).2.1 (parametersM p t0).2.1 ∧
    GA p (parameters t).2.2 (parametersM p t0).2.2 := by
  have hm : GA p (parameters t).1 (parametersM p t0).1 :=
    (((gN 2).mul ht).div hp2048 (g1.sub (ht.pow 2)) h1t).sub g1
  have hn : GA p (parameters t).2.1 (parametersM p t0).2.1 :=
    hm.div hp2048 (g1.add hm) h1m
  have hC : GA p (parameters t).2.2 (parametersM p t0).2.2 :=
    ((hm.pow 2).sub g1).mul ((hn.pow 2).sub g1)
  exact ⟨hm, hn, hC⟩
private lemma phi_goodAt (hp2048 : p < 2048) {C x y : ℚ} {C0 x0 y0 : ℕ}
    (hC : GA p C C0) (hx : GA p x x0) (hy : GA p y y0)
    (hx1 : aM p x0 1 % p ≠ 0) :
    GA p (phi C x y).1 (phiM p C0 x0 y0).1 ∧
    GA p (phi C x y).2 (phiM p C0 x0 y0).2 := by
  have hx1g := hx.add g1
  refine ⟨(hy.div hp2048 hx1g hx1).pow 2, ?_⟩
  exact hy.mul (g1.sub ((g1.sub hC).div hp2048 (hx1g.pow 2) (pNz 2 (by decide) hx1)))
private lemma psi_goodAt (hp5 : 5 ≤ p) (hp2048 : p < 2048) {C z w : ℚ} {C0 z0 w0 : ℕ}
    (hC : GA p C C0) (hz : GA p z z0) (hw : GA p w w0)
    (hz0 : z0 % p ≠ 0) :
    GA p (psi C z w).1 (psiM p C0 z0 w0).1 ∧
    GA p (psi C z w).2 (psiM p C0 z0 w0).2 := by
  have hs := mSmNz hp5 Fact.out
  have h2z := mNz hs.1 hz0
  refine ⟨((hw.div hp2048 ((gN 2).mul hz) h2z).pow 2).sub g1, ?_⟩
  exact (hw.mul (g1.sub ((hC.pow 2).div hp2048 (hz.pow 2) (pNz 2 (by decide) hz0)))).div
    hp2048 (gN 8) hs.2.2.2.2.1
private lemma abG {C x o s : ℚ} {C0 x0 o0 s0 : ℕ}
    (hC : GA p C C0) (hx : GA p x x0) (ho : GA p o o0) (hs : GA p s s0) :
    GA p (abscissa C x o s) (abscissaM p C0 x0 o0 s0) :=
  (((hs.pow 2).sub (g1.add hC)).sub hx).sub ho
private lemma s4G {a b c d : ℚ} {a0 b0 c0 d0 : ℕ}
    (ha : GA p a a0) (hb : GA p b b0) (hc : GA p c c0) (hd : GA p d d0) :
    GA p (sym4 a b c d).1 (s4M p a0 b0 c0 d0).1 ∧
    GA p (sym4 a b c d).2.1 (s4M p a0 b0 c0 d0).2.1 ∧
    GA p (sym4 a b c d).2.2.1 (s4M p a0 b0 c0 d0).2.2.1 ∧
    GA p (sym4 a b c d).2.2.2 (s4M p a0 b0 c0 d0).2.2.2 := by
  refine ⟨((ha.add hb).add hc).add hd, (((((ha.mul hb).add (ha.mul hc)).add (ha.mul hd)).add (hb.mul hc)).add (hb.mul hd)).add (hc.mul hd), ((((ha.mul hb).mul hc).add ((ha.mul hb).mul hd)).add ((ha.mul hc).mul hd)).add ((hb.mul hc).mul hd), ((ha.mul hb).mul hc).mul hd⟩
private lemma s5G {a b c d e : ℚ} {a0 b0 c0 d0 e0 : ℕ}
    (ha : GA p a a0) (hb : GA p b b0) (hc : GA p c c0)
    (hd : GA p d d0) (he : GA p e e0) :
    GA p (sym5 a b c d e).1 (s5M p a0 b0 c0 d0 e0).1 ∧
    GA p (sym5 a b c d e).2.1 (s5M p a0 b0 c0 d0 e0).2.1 ∧
    GA p (sym5 a b c d e).2.2.1 (s5M p a0 b0 c0 d0 e0).2.2.1 ∧
    GA p (sym5 a b c d e).2.2.2.1 (s5M p a0 b0 c0 d0 e0).2.2.2.1 ∧
    GA p (sym5 a b c d e).2.2.2.2 (s5M p a0 b0 c0 d0 e0).2.2.2.2 := by
  refine ⟨(((ha.add hb).add hc).add hd).add he, (((((((((ha.mul hb).add (ha.mul hc)).add (ha.mul hd)).add (ha.mul he)).add (hb.mul hc)).add (hb.mul hd)).add (hb.mul he)).add (hc.mul hd)).add (hc.mul he)).add (hd.mul he), ((((((((((ha.mul hb).mul hc).add ((ha.mul hb).mul hd)).add ((ha.mul hb).mul he)).add ((ha.mul hc).mul hd)).add ((ha.mul hc).mul he)).add ((ha.mul hd).mul he)).add ((hb.mul hc).mul hd)).add ((hb.mul hc).mul he)).add ((hb.mul hd).mul he)).add ((hc.mul hd).mul he), ((((((ha.mul hb).mul hc).mul hd).add (((ha.mul hb).mul hc).mul he)).add (((ha.mul hb).mul hd).mul he)).add (((ha.mul hc).mul hd).mul he)).add (((hb.mul hc).mul hd).mul he), (((ha.mul hb).mul hc).mul hd).mul he⟩
private lemma s6G {a b c d e f : ℚ} {a0 b0 c0 d0 e0 f0 : ℕ}
    (ha : GA p a a0) (hb : GA p b b0) (hc : GA p c c0)
    (hd : GA p d d0) (he : GA p e e0) (hf : GA p f f0) :
    GA p (sym6 a b c d e f).1 (s6M p a0 b0 c0 d0 e0 f0).1 ∧
    GA p (sym6 a b c d e f).2.1 (s6M p a0 b0 c0 d0 e0 f0).2.1 ∧
    GA p (sym6 a b c d e f).2.2.1 (s6M p a0 b0 c0 d0 e0 f0).2.2.1 ∧
    GA p (sym6 a b c d e f).2.2.2.1 (s6M p a0 b0 c0 d0 e0 f0).2.2.2.1 ∧
    GA p (sym6 a b c d e f).2.2.2.2.1 (s6M p a0 b0 c0 d0 e0 f0).2.2.2.2.1 ∧
    GA p (sym6 a b c d e f).2.2.2.2.2 (s6M p a0 b0 c0 d0 e0 f0).2.2.2.2.2 := by
  refine ⟨((((ha.add hb).add hc).add hd).add he).add hf, ((((((((((((((ha.mul hb).add (ha.mul hc)).add (ha.mul hd)).add (ha.mul he)).add (ha.mul hf)).add (hb.mul hc)).add (hb.mul hd)).add (hb.mul he)).add (hb.mul hf)).add (hc.mul hd)).add (hc.mul he)).add (hc.mul hf)).add (hd.mul he)).add (hd.mul hf)).add (he.mul hf), ((((((((((((((((((((ha.mul hb).mul hc).add ((ha.mul hb).mul hd)).add ((ha.mul hb).mul he)).add ((ha.mul hb).mul hf)).add ((ha.mul hc).mul hd)).add ((ha.mul hc).mul he)).add ((ha.mul hc).mul hf)).add ((ha.mul hd).mul he)).add ((ha.mul hd).mul hf)).add ((ha.mul he).mul hf)).add ((hb.mul hc).mul hd)).add ((hb.mul hc).mul he)).add ((hb.mul hc).mul hf)).add ((hb.mul hd).mul he)).add ((hb.mul hd).mul hf)).add ((hb.mul he).mul hf)).add ((hc.mul hd).mul he)).add ((hc.mul hd).mul hf)).add ((hc.mul he).mul hf)).add ((hd.mul he).mul hf), ((((((((((((((((ha.mul hb).mul hc).mul hd).add (((ha.mul hb).mul hc).mul he)).add (((ha.mul hb).mul hc).mul hf)).add (((ha.mul hb).mul hd).mul he)).add (((ha.mul hb).mul hd).mul hf)).add (((ha.mul hb).mul he).mul hf)).add (((ha.mul hc).mul hd).mul he)).add (((ha.mul hc).mul hd).mul hf)).add (((ha.mul hc).mul he).mul hf)).add (((ha.mul hd).mul he).mul hf)).add (((hb.mul hc).mul hd).mul he)).add (((hb.mul hc).mul hd).mul hf)).add (((hb.mul hc).mul he).mul hf)).add (((hb.mul hd).mul he).mul hf)).add (((hc.mul hd).mul he).mul hf), ((((((((ha.mul hb).mul hc).mul hd).mul he).add ((((ha.mul hb).mul hc).mul hd).mul hf)).add ((((ha.mul hb).mul hc).mul he).mul hf)).add ((((ha.mul hb).mul hd).mul he).mul hf)).add ((((ha.mul hc).mul hd).mul he).mul hf)).add ((((hb.mul hc).mul hd).mul he).mul hf), ((((ha.mul hb).mul hc).mul hd).mul he).mul hf⟩
private lemma cfG (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    {s : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ} {s0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (hs : GA p s.1 s0.1 ∧ GA p s.2.1 s0.2.1 ∧ GA p s.2.2.1 s0.2.2.1 ∧
      GA p s.2.2.2.1 s0.2.2.2.1 ∧ GA p s.2.2.2.2.1 s0.2.2.2.2.1 ∧ GA p s.2.2.2.2.2 s0.2.2.2.2.2) :
    GA p (coefficients s).1 (cfM p s0).1 ∧
    GA p (coefficients s).2.1 (cfM p s0).2.1 ∧
    GA p (coefficients s).2.2.1 (cfM p s0).2.2.1 ∧
    GA p (coefficients s).2.2.2 (cfM p s0).2.2.2 := by
  rcases hs with ⟨ha, hb, hc, hd, he, hf⟩
  have hm0 := mSmNz hp5 Fact.out
  have hu := (ha.mul ha).sub ((gN 4).mul hb)
  have hX := ((gN 3).mul ((((((hu.neg.mul hu).add (((gN 56).mul ha).mul ha)).sub
    ((gN 128).mul hb)).add ((gN 64).mul hd)).add
    ((gN 128).mul hf)).sub (gN 256))).div hp2048 (gN 32) hm0.2.2.2.2.2.1
  have hY := ((gN 27).mul ((((((((((((gN 3).neg).mul ha).mul hu).mul hu).add
    ((gN 16).mul (ha.pow 3))).sub (((gN 32).mul hu).mul hc)).sub
    (((gN 128).mul ha).mul hb)).sub (((gN 64).mul ha).mul hd)).add
    ((gN 256).mul ha)).add ((gN 512).mul hc)).add
    ((gN 256).mul he))).div hp2048 (gN 128) hm0.2.2.2.2.2.2
  have hr := (ha.mul hu).add ((gN 8).mul hc)
  have hH := ((gN 81).mul ((((hr.mul hr).add (((gN 8).mul he).mul hr)).sub
    ((hu.mul hu).mul hf)).add (((gN 64).mul hf).mul (hd.add hf)))).div
    hp2048 (gN 4) hm0.2.2.1
  have hm := (((gN 3).neg).mul ha).div hp2048 (gN 2) hm0.1
  have hA := (((((hm.pow 4).sub (((gN 6).mul hX).mul (hm.pow 2))).add
    (((gN 8).mul hY).mul hm)).sub ((gN 3).mul (hX.pow 2))).sub hH).div
    hp2048 (gN 4) hm0.2.2.1
  have hB := (hY.pow 2).sub (hX.mul ((hX.pow 2).add hA))
  exact ⟨hA, hB, hX, hY⟩
private lemma qG (hp5 : 5 ≤ p) (hp2048 : p < 2048) {a b : ℚ} {a0 b0 : ℕ}
    {rest : ℚ × ℚ × ℚ × ℚ} {rest0 : ℕ × ℕ × ℕ × ℕ}
    (ha : GA p a a0) (hb : GA p b b0)
    (hrest : GA p rest.1 rest0.1 ∧ GA p rest.2.1 rest0.2.1 ∧
      GA p rest.2.2.1 rest0.2.2.1 ∧ GA p rest.2.2.2 rest0.2.2.2) :
    GA p (quartic a b rest).1 (qM p a0 b0 rest0).1 ∧
    GA p (quartic a b rest).2.1 (qM p a0 b0 rest0).2.1 ∧
    GA p (quartic a b rest).2.2.1 (qM p a0 b0 rest0).2.2.1 ∧
    GA p (quartic a b rest).2.2.2.1 (qM p a0 b0 rest0).2.2.2.1 ∧
    GA p (quartic a b rest).2.2.2.2 (qM p a0 b0 rest0).2.2.2.2 := by
  rcases hrest with ⟨hs, hj, hv, hpp⟩
  have hm0 := mSmNz hp5 Fact.out
  have h2 := hm0.1; have h4 := hm0.2.2.1
  have hq0 := ((ha.pow 2).div hp2048 (gN 4) h4).sub hb
  have hq1 := ha.neg.div hp2048 (gN 2) h2
  have hq2 := g1.div hp2048 (gN 4) h4
  have hg0 := ((((hs.sub ha).mul (ha.neg.sub hs)).div hp2048 (gN 4) h4).add hj).sub hb
  have hg1 := (hs.sub ha).div hp2048 (gN 2) h2
  have hc0 := (hq0.mul ((hg0.pow 2).sub ((gN 4).mul hpp))).add
    (((gN 4).mul hpp).mul (hq0.pow 2))
  have hc1 := (((((gN 4).mul hv).sub (((gN 2).mul hs).mul hg0)).add
    (hq0.mul ((((gN 2).mul hg0).mul hg1).sub ((gN 4).mul hv)))).add
    (hq1.mul ((hg0.pow 2).sub ((gN 4).mul hpp)))).add
    ((((gN 8).mul hpp).mul hq0).mul hq1)
  have hc2 := ((((((gN 4).mul (g1.add hj)).sub
    ((gN 2).mul (hg0.add (hs.mul hg1)))).add (hq0.mul (hg1.pow 2))).add
    (hq1.mul ((((gN 2).mul hg0).mul hg1).sub ((gN 4).mul hv)))).add
    (hq2.mul ((hg0.pow 2).sub ((gN 4).mul hpp)))).add
    (((gN 4).mul hpp).mul ((hq1.pow 2).add (((gN 2).mul hq0).mul hq2)))
  have hc3 := (((((gN 2).neg).mul hg1).add (hq1.mul (hg1.pow 2))).add
    (hq2.mul ((((gN 2).mul hg0).mul hg1).sub ((gN 4).mul hv)))).add
    ((((gN 8).mul hpp).mul hq1).mul hq2)
  have hc4 := (hq2.mul (hg1.pow 2)).add (((gN 4).mul hpp).mul (hq2.pow 2))
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩
private lemma qEval_goodAt {F : ℚ × ℚ × ℚ × ℚ × ℚ} {F0 : ℕ × ℕ × ℕ × ℕ × ℕ}
    {u : ℚ} {u0 : ℕ}
    (hF : GA p F.1 F0.1 ∧ GA p F.2.1 F0.2.1 ∧ GA p F.2.2.1 F0.2.2.1 ∧
      GA p F.2.2.2.1 F0.2.2.2.1 ∧ GA p F.2.2.2.2 F0.2.2.2.2)
    (hu : GA p u u0) : GA p (qEval F u) (qEvalM p F0 u0) := by
  rcases hF with ⟨c0, c1, c2, c3, c4⟩
  exact (((c0.add (c1.mul hu)).add (c2.mul (hu.pow 2))).add (c3.mul (hu.pow 3))).add (c4.mul (hu.pow 4))
private lemma dG (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    {F : ℚ × ℚ × ℚ × ℚ × ℚ} {F0 : ℕ × ℕ × ℕ × ℕ × ℕ}
    {z v sc : ℚ} {z0 v0 sc0 : ℕ}
    (hF : GA p F.1 F0.1 ∧ GA p F.2.1 F0.2.1 ∧ GA p F.2.2.1 F0.2.2.1 ∧
      GA p F.2.2.2.1 F0.2.2.2.1 ∧ GA p F.2.2.2.2 F0.2.2.2.2)
    (hz : GA p z z0) (hv : GA p v v0) (hsc : GA p sc sc0)
    (hf0 : qEvalM p F0 z0 % p ≠ 0) (hsc0 : sc0 % p ≠ 0) :
    GA p (difference F z v sc).1 (dfM p F0 z0 v0 sc0).1 ∧
    GA p (difference F z v sc).2 (dfM p F0 z0 v0 sc0).2 := by
  have hf := qEval_goodAt hF hz
  rcases hF with ⟨_, c1, c2, c3, c4⟩
  have hm0 := mSmNz hp5 Fact.out
  have h2 := hm0.1; have h4 := hm0.2.2.1
  have hg := ((c1.add (((gN 2).mul c2).mul hz)).add (((gN 3).mul c3).mul (hz.pow 2))).add
    (((gN 4).mul c4).mul (hz.pow 3))
  have hh := (((gN 2).mul c2).add (((gN 6).mul c3).mul hz)).add
    (((gN 12).mul c4).mul (hz.pow 2))
  have hj := ((gN 6).mul c3).add (((gN 24).mul c4).mul hz)
  have h4f := mNz h4 hf0
  have h4ff := mNz h4f hf0
  have hx := ((((gN 9).mul hg).mul hg).div hp2048 ((gN 4).mul hf) h4f).sub ((gN 3).mul hh)
  have hy := (((gN 3).mul hv).mul
    (((((gN 9).mul hg).mul ((((gN 2).mul hh).mul hf).sub (hg.mul hg))).div hp2048
      (((gN 4).mul hf).mul hf) h4ff).sub ((gN 3).mul hj))).div hp2048 (gN 2) h2
  exact ⟨hx.div hp2048 (hsc.pow 2) (pNz 2 (by decide) hsc0),
    hy.div hp2048 (hsc.pow 3) (pNz 3 (by decide) hsc0)⟩
private lemma pG (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    {F : ℚ × ℚ × ℚ × ℚ × ℚ} {F0 : ℕ × ℕ × ℕ × ℕ × ℕ}
    {a mark : ℚ} {a0 mark0 : ℕ}
    {rest : ℚ × ℚ × ℚ × ℚ} {rest0 : ℕ × ℕ × ℕ × ℕ}
    (hF : GA p F.1 F0.1 ∧ GA p F.2.1 F0.2.1 ∧ GA p F.2.2.1 F0.2.2.1 ∧
      GA p F.2.2.2.1 F0.2.2.2.1 ∧ GA p F.2.2.2.2 F0.2.2.2.2)
    (ha : GA p a a0)
    (hrest : GA p rest.1 rest0.1 ∧ GA p rest.2.1 rest0.2.1 ∧
      GA p rest.2.2.1 rest0.2.2.1 ∧ GA p rest.2.2.2 rest0.2.2.2)
    (hmk : GA p mark mark0) (hmk0 : mark0 % p ≠ 0) :
    GA p (pair F a rest mark).1 (prM p F0 a0 rest0 mark0).1 ∧
    GA p (pair F a rest mark).2 (prM p F0 a0 rest0 mark0).2 := by
  rcases hF with ⟨_, _, c2, c3, c4⟩; rcases hrest with ⟨hs, hj, _, _⟩
  have hm0 := mSmNz hp5 Fact.out
  have h2 := hm0.1; have h4 := hm0.2.2.1
  have hr := (gN 2).mul hmk
  have hr0 := mNz h2 hmk0
  have hd := hr.mul hr
  have hd0 := mNz hr0 hr0
  have hh0 := ((((((gN 3).mul ((ha.mul ha).add hd)).sub (((gN 2).mul ha).mul hs)).sub
    (hs.mul hs)).div hp2048 (gN 4) h4).add g1).add hj
  have hh1 := (((gN 3).mul ha).sub hs).div hp2048 (gN 2) h2
  have hg2 := (c2.add (((gN 3).mul c3).mul ha)).add (((gN 6).mul c4).mul (ha.pow 2))
  have hg3 := c3.add (((gN 4).mul c4).mul ha)
  have hx := (((gN 9).mul (hh0.pow 2)).div hp2048 hd hd0).sub ((gN 6).mul hg2)
  have hy := ((gN 27).mul ((((hh0.pow 3).sub ((hg2.mul hh0).mul hd)).add
    ((((hg3.mul hh1).sub (((gN 2).mul c4).mul hh0)).mul hd).mul hd)))).div
    hp2048 (hr.pow 3) (pNz 3 (by decide) hr0)
  exact ⟨hx, hy⟩
private lemma qnG (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    {s : ℚ × ℚ × ℚ × ℚ × ℚ} {s0 : ℕ × ℕ × ℕ × ℕ × ℕ}
    {f : ℚ} {f0 : ℕ}
    (hs : GA p s.1 s0.1 ∧ GA p s.2.1 s0.2.1 ∧ GA p s.2.2.1 s0.2.2.1 ∧
      GA p s.2.2.2.1 s0.2.2.2.1 ∧ GA p s.2.2.2.2 s0.2.2.2.2)
    (hf : GA p f f0) :
    GA p (quintuple s f).1 (qnM p s0 f0).1 ∧
    GA p (quintuple s f).2 (qnM p s0 f0).2 := by
  rcases hs with ⟨ha, hb, hc, _, he⟩
  have hm0 := mSmNz hp5 Fact.out
  have hg := ((((((((((((gN 2).neg).mul (ha.pow 3)).add ((ha.mul ha).mul he)).add
    ((ha.mul ha).mul hf)).add ((((gN 2).mul ha).mul he).mul hf)).sub
    ((((gN 3).mul he).mul hf).mul hf)).add (hf.pow 3)).add
    (((gN 8).mul ha).mul hb)).sub (((gN 4).mul hb).mul he)).sub
    (((gN 4).mul hb).mul hf)).sub ((gN 16).mul hc)).sub
    ((gN 24).mul he) |>.sub ((gN 8).mul hf)
  refine ⟨(((gN 3).mul ((hf.sub ha).add ((gN 2).mul he))).div
    hp2048 (gN 2) hm0.1),
    ((gN 9).mul hg).div hp2048 (gN 4) hm0.2.2.1⟩
private lemma xiG (hp2048 : p < 2048) {t h a : ℚ} {t0 h0 a0 : ℕ}
    (ht : GA p t t0) (hh : GA p h h0) (ha : GA p a a0)
    (h1t : sM p 1 (pM p t0 2) % p ≠ 0) (ha0 : a0 % p ≠ 0) (htm1 : sM p t0 1 % p ≠ 0)
    (hu0 : aM p (aM p (mM p h0 h0) (mM p (mM p 2 (parametersM p t0).1) h0)) 1 % p ≠ 0) :
    GA p (extraInput t h a) (xiM p t0 h0 a0) := by
  have hm : GA p (parameters t).1 (parametersM p t0).1 :=
    (((gN 2).mul ht).div hp2048 (g1.sub (ht.pow 2)) h1t).sub g1
  have hb := ((hm.mul hm).sub g1).div hp2048 ha ha0
  have hu := ((hh.mul hh).add (((gN 2).mul hm).mul hh)).add g1
  have hnum := ht.mul (((((((ht.mul hh).mul hh).add (((gN 2).mul hm).mul hh)).add g1).mul ha).add
    (((((gN 2).mul (ht.sub g1)).mul hh).mul ((hm.mul hh).add g1)))).sub
    (((((hh.mul hh).add ((((gN 2).mul hm).mul ht).mul hh)).add ht)).mul hb))
  exact hnum.div hp2048 ((ht.sub g1).mul hu) (mNz htm1 hu0)
private lemma xrG (hp5 : 5 ≤ p) (hp2048 : p < 2048) {t h a : ℚ} {t0 h0 a0 : ℕ}
    (ht : GA p t t0) (hh : GA p h h0) (ha : GA p a a0)
    (ht0 : t0 % p ≠ 0) (htm1 : sM p t0 1 % p ≠ 0) (htp1 : aM p t0 1 % p ≠ 0) (ha0 : a0 % p ≠ 0)
    (hU0 : aM p (mM p (sM p 1 (pM p t0 2)) (aM p (pM p h0 2) 1))
      (mM p (mM p 2 (sM p (aM p (pM p t0 2) (mM p 2 t0)) 1)) h0) % p ≠ 0) :
    GA p (extraRoot t h a) (xrM p t0 h0 a0) := by
  have hm0 := mSmNz hp5 Fact.out
  have hU := ((g1.sub (ht.pow 2)).mul ((hh.pow 2).add g1)).add
    (((gN 2).mul (((ht.pow 2).add ((gN 2).mul ht)).sub g1)).mul hh)
  have hden := ((((((gN 8).mul (ht.pow 2)).mul ((ht.sub g1).pow 8)).mul
    ((ht.add g1).pow 5)).mul (ha.pow 3)).mul (hU.pow 3))
  have hden0 := mNz (mNz (mNz
    (mNz (mNz hm0.2.2.2.2.1 (pNz 2 (by decide) ht0))
      (pNz 8 (by decide) htm1)) (pNz 5 (by decide) htp1))
      (pNz 3 (by decide) ha0)) (pNz 3 (by decide) hU0)
  exact (ht.eval3 hh ha extraRootGrid).div hp2048 hden hden0
private lemma lMG (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    {i j k partner v ell root marks : ℚ}
    {i0 j0 k0 partner0 v0 ell0 root0 marks0 : ℕ}
    (hi : GA p i i0) (hj : GA p j j0) (hk : GA p k k0)
    (hpa : GA p partner partner0) (hv : GA p v v0) (hell : GA p ell ell0)
    (hro : GA p root root0) (hmk : GA p marks marks0)
    (hmk0 : marks0 % p ≠ 0) (hro0 : root0 % p ≠ 0) (hvr : aM p (mM p v0 root0) ell0 % p ≠ 0) :
    GA p (lastMark i j k partner v ell root marks) (lMM p i0 j0 k0 partner0 v0 ell0 root0 marks0) := by
  have hm0 := mSmNz hp5 Fact.out
  have hs := ((hi.add hj).add hk).add hv
  have hc := ((hi.mul hj).mul hk).add ((((hi.mul hj).add (hi.mul hk)).add (hj.mul hk)).mul hv)
  have hd := ((hi.mul hj).mul hk).mul hv
  have hder := (((gN 2).mul (hs.add (hpa.mul (g1.sub hd)))).mul
    (g1.sub hd)).sub ((gN 4).mul (hs.add hc))
  have hden0 := mNz (mNz (mNz hm0.2.2.1 hmk0) hro0) hvr
  exact hder.div hp2048 ((((gN 4).mul hmk).mul hro).mul ((hv.mul hro).add hell)) hden0
omit [Fact p.Prime] in
private lemma addM_zero_mod (a : ℕ) : aM p a 0 % p = a % p := by simp [aM]
omit [Fact p.Prime] in
private lemma subM_mulM_addM_zero (x y z : ℕ) :
    sM p x (mM p y (aM p z 0)) % p = sM p x (mM p y z) % p := by
  simp [aM, mM, sM, Nat.mul_mod]
private lemma fABEq {t x y z w a b c d e f A B X Y : ℚ} {mk : Marks ℚ}
    (hsf : sfH2 t = (x, y, z, w))
    (hsex : sextuple t x y z w = ((a, b, c, d, e, f), mk))
    (hcc : coefficients (sym6 a b c d e f) = (A, B, X, Y)) :
    familyAB t = (A, B) := by
  dsimp only [familyAB]; rw [hsf, hsex, hcc]
omit [Fact p.Prime] in
private lemma fABMEq {t0 x y z w a b c d e f A B X Y : ℕ} {mk : Marks ℕ}
    (hsf : sfH2M p t0 = (x, y, z, w))
    (hsex : sextupleM p t0 x y z w = ((a, b, c, d, e, f), mk))
    (hcc : cfM p (s6M p a b c d e f) = (A, B, X, Y)) :
    famABM p t0 = (A, B) := by
  dsimp only [famABM]; rw [hsf, hsex, hcc]
def asOf (t a b c d e f : ℚ) (mk : Marks ℚ) : ℚ × ℚ × (Fin 22 → ℚ × ℚ) :=
  let (A, B, X, Y) := coefficients (sym6 a b c d e f)
  let F01 := quartic (a + b) (a * b) (sym4 c d e f)
  let F02 := quartic (a + c) (a * c) (sym4 b d e f)
  let F03 := quartic (a + d) (a * d) (sym4 b c e f)
  let F04 := quartic (a + e) (a * e) (sym4 b c d f)
  let F05 := quartic (a + f) (a * f) (sym4 b c d e)
  let F12 := quartic (b + c) (b * c) (sym4 a d e f)
  let F13 := quartic (b + d) (b * d) (sym4 a c e f)
  let F14 := quartic (b + e) (b * e) (sym4 a c d f)
  let F15 := quartic (b + f) (b * f) (sym4 a c d e)
  let F23 := quartic (c + d) (c * d) (sym4 a b e f)
  let F24 := quartic (c + e) (c * e) (sym4 a b d f)
  let F25 := quartic (c + f) (c * f) (sym4 a b d e)
  let F34 := quartic (d + e) (d * e) (sym4 a b c f)
  let F35 := quartic (d + f) (d * f) (sym4 a b c e)
  let F45 := quartic (e + f) (e * f) (sym4 a b c d)
  let chart : ℚ × ℚ × ℚ × ℚ × ℚ := (-(3 * X ^ 2 + 4 * A), 8 * Y, -6 * X, 0, 1)
  let (z4, v4) := quintuple (sym5 a b c d f) e
  let (z5, v5) := quintuple (sym5 a b c d e) f
  let v01 := (a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2
  let v23 := (c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2
  let h1 := e / (mk.m45 + 1); let h2 := f / (mk.m45 + 1)
  let pts : Fin 22 → ℚ × ℚ := fun i => match i.val with
    | 0 => (X, Y)
    | 1 => pair F01 (a + b) (sym4 c d e f) mk.m01
    | 2 => pair F02 (a + c) (sym4 b d e f) mk.m02
    | 3 => pair F03 (a + d) (sym4 b c e f) mk.m03
    | 4 => pair F04 (a + e) (sym4 b c d f) mk.m04
    | 5 => pair F05 (a + f) (sym4 b c d e) mk.m05
    | 6 => pair F12 (b + c) (sym4 a d e f) mk.m12
    | 7 => pair F13 (b + d) (sym4 a c e f) mk.m13
    | 8 => pair F14 (b + e) (sym4 a c d f) mk.m14
    | 9 => pair F15 (b + f) (sym4 a c d e) mk.m15
    | 10 => pair F23 (c + d) (sym4 a b e f) mk.m23
    | 11 => pair F24 (c + e) (sym4 a b d f) mk.m24
    | 12 => pair F25 (c + f) (sym4 a b d e) mk.m25
    | 13 => pair F34 (d + e) (sym4 a b c f) mk.m34
    | 14 => pair F35 (d + f) (sym4 a b c e) mk.m35
    | 15 => pair F45 (e + f) (sym4 a b c d) mk.m45
    | 16 => difference F01 0 v01
    | 17 => difference F23 0 v23
    | 18 => difference chart z4 v4 6
    | 19 => difference chart z5 v5 6
    | 20 => difference F04 (extraInput t h1 a) (extraRoot t h1 a)
    | _ => difference F05 (extraInput t h2 a) (extraRoot t h2 a)
  (A, B, pts)
private lemma fAtEq {t x y z w a b c d e f : ℚ} {mk : Marks ℚ}
    (hsf : sfH2 t = (x, y, z, w))
    (hsex : sextuple t x y z w = ((a, b, c, d, e, f), mk)) :
    familyAt t = asOf t a b c d e f mk := by
  dsimp only [familyAt, allSections, asOf]; rw [hsf, hsex]
omit [Fact p.Prime] in
private lemma fAtMEq {t0 x y z w a b c d e f : ℕ} {mk : Marks ℕ}
    (hsf : sfH2M p t0 = (x, y, z, w))
    (hsex : sextupleM p t0 x y z w = ((a, b, c, d, e, f), mk)) :
    famAtM p t0 = asOfM p t0 a b c d e f mk := by
  dsimp only [famAtM]; rw [hsf, hsex]
omit [Fact p.Prime] in
private lemma chkAllEq {t0 x y z w a b c d e f : ℕ} {mk : Marks ℕ}
    (hsf : sfH2M p t0 = (x, y, z, w))
    (hsex : sextupleM p t0 x y z w = ((a, b, c, d, e, f), mk)) :
    chkAllM p t0 = (chkABM p t0 && vAllS p t0 a b c d e f mk) := by
  dsimp only [chkAllM]; rw [hsf, hsex]
private lemma sxQm (t x y z w : ℚ) :
    let sx := sextuple t x y z w
    let a := sx.1.1; let b := sx.1.2.1; let c := sx.1.2.2.1
    let d := sx.1.2.2.2.1; let e := sx.1.2.2.2.2.1; let f := sx.1.2.2.2.2.2
    let mk := sx.2
    (parameters t).1 = mk.m01 ∧ (parameters t).2.1 = mk.m23 ∧ (products t x y z w).2.2.1 = a ∧
    mk.m04 = lastMark a c d b e mk.m45 mk.m23 (mk.m02 * mk.m03) ∧
    mk.m05 = lastMark a c d b f mk.m45 mk.m23 (mk.m02 * mk.m03) ∧
    mk.m14 = lastMark b c d a e mk.m45 mk.m23 (mk.m12 * mk.m13) ∧
    mk.m15 = lastMark b c d a f mk.m45 mk.m23 (mk.m12 * mk.m13) ∧
    mk.m24 = lastMark c a b d e mk.m45 mk.m01 (mk.m02 * mk.m12) ∧
    mk.m25 = lastMark c a b d f mk.m45 mk.m01 (mk.m02 * mk.m12) ∧
    mk.m34 = lastMark d a b c e mk.m45 mk.m01 (mk.m03 * mk.m13) ∧
    mk.m35 = lastMark d a b c f mk.m45 mk.m01 (mk.m03 * mk.m13) := by
  dsimp only [sextuple]
  generalize parameters t = par; rcases par with ⟨m, n, C⟩
  generalize products t x y z w = pr; rcases pr with ⟨p0, q0, a, r, g, u, vk⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
omit [Fact p.Prime] in
private lemma sxMm (t0 x y z w : ℕ) :
    let sx := sextupleM p t0 x y z w
    let a := sx.1.1; let b := sx.1.2.1; let c := sx.1.2.2.1
    let d := sx.1.2.2.2.1; let e := sx.1.2.2.2.2.1; let f := sx.1.2.2.2.2.2
    let mk := sx.2
    (parametersM p t0).1 = mk.m01 ∧
    mk.m04 = lMM p a c d b e mk.m45 mk.m23 (mM p mk.m02 mk.m03) ∧
    mk.m05 = lMM p a c d b f mk.m45 mk.m23 (mM p mk.m02 mk.m03) ∧
    mk.m14 = lMM p b c d a e mk.m45 mk.m23 (mM p mk.m12 mk.m13) ∧
    mk.m15 = lMM p b c d a f mk.m45 mk.m23 (mM p mk.m12 mk.m13) ∧
    mk.m24 = lMM p c a b d e mk.m45 mk.m01 (mM p mk.m02 mk.m12) ∧
    mk.m25 = lMM p c a b d f mk.m45 mk.m01 (mM p mk.m02 mk.m12) ∧
    mk.m34 = lMM p d a b c e mk.m45 mk.m01 (mM p mk.m03 mk.m13) ∧
    mk.m35 = lMM p d a b c f mk.m45 mk.m01 (mM p mk.m03 mk.m13) := by
  dsimp only [sextupleM]
  generalize parametersM p t0 = par; rcases par with ⟨m, n, C⟩
  generalize productsM p t0 x y z w = pr; rcases pr with ⟨p0, q0, a, r, g, u, vk⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma cfSexG (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    {a b c d e f : ℚ} {a0 b0 c0 d0 e0 f0 : ℕ}
    (ha : GA p a a0) (hb : GA p b b0) (hc : GA p c c0)
    (hd : GA p d d0) (he : GA p e e0) (hf : GA p f f0) :
    GA p (coefficients (sym6 a b c d e f)).1 (cfM p (s6M p a0 b0 c0 d0 e0 f0)).1 ∧
    GA p (coefficients (sym6 a b c d e f)).2.1 (cfM p (s6M p a0 b0 c0 d0 e0 f0)).2.1 := by
  have h := cfG hp5 hp2048 (s6G ha hb hc hd he hf)
  exact ⟨h.1, h.2.1⟩
private lemma famSexG (hp5 : 5 ≤ p) (hp2048 : p < 2048) {t : ℚ} {t0 : ℕ}
    (hval : chkABM p t0 = true) (ht : GA p t t0) :
    let sf := sfH2 t; let sf0 := sfH2M p t0
    let sx := sextuple t sf.1 sf.2.1 sf.2.2.1 sf.2.2.2
    let sx0 := sextupleM p t0 sf0.1 sf0.2.1 sf0.2.2.1 sf0.2.2.2
    GA p sx.1.1 sx0.1.1 ∧ GA p sx.1.2.1 sx0.1.2.1 ∧ GA p sx.1.2.2.1 sx0.1.2.2.1 ∧
    GA p sx.1.2.2.2.1 sx0.1.2.2.2.1 ∧ GA p sx.1.2.2.2.2.1 sx0.1.2.2.2.2.1 ∧
    GA p sx.1.2.2.2.2.2 sx0.1.2.2.2.2.2 ∧
    GA p sx.2.m01 sx0.2.m01 ∧ GA p sx.2.m02 sx0.2.m02 ∧ GA p sx.2.m03 sx0.2.m03 ∧
    GA p sx.2.m12 sx0.2.m12 ∧ GA p sx.2.m13 sx0.2.m13 ∧ GA p sx.2.m23 sx0.2.m23 ∧
    GA p sx.2.m45 sx0.2.m45 ∧
    (sM p 1 (pM p t0 2) % p ≠ 0 ∧ t0 % p ≠ 0 ∧ sx0.2.m01 % p ≠ 0 ∧ sx0.2.m23 % p ≠ 0 ∧
     sx0.2.m02 % p ≠ 0 ∧ sx0.2.m03 % p ≠ 0 ∧ sx0.1.1 % p ≠ 0 ∧ sx0.2.m12 % p ≠ 0 ∧ sx0.2.m13 % p ≠ 0) ∧
    ValidAB_Q t := by
  have hm_s := mSmNz hp5 Fact.out
  have h2 := hm_s.1
  let m := (parameters t).1; let n := (parameters t).2.1; let C := (parameters t).2.2
  let m0 := (parametersM p t0).1; let n0 := (parametersM p t0).2.1; let C0 := (parametersM p t0).2.2
  let N := n ^ 2 - 1; let N0 := sM p (pM p n0 2) 1
  let x := (sfH2 t).1; let y := (sfH2 t).2.1
  let z := (sfH2 t).2.2.1; let w := (sfH2 t).2.2.2
  let x0 := (sfH2M p t0).1; let y0 := (sfH2M p t0).2.1
  let z0 := (sfH2M p t0).2.2.1; let w0 := (sfH2M p t0).2.2.2
  let pQ := (psi C z w).1; let vQ := (psi C z w).2
  let p0 := (psiM p C0 z0 w0).1; let v0 := (psiM p C0 z0 w0).2
  let tangent := (3 * x ^ 2 + 2 * (1 + C) * x + C) / (2 * y)
  let tangent0 := dM p (aM p (aM p (mM p 3 (pM p x0 2))
    (mM p (mM p 2 (aM p 1 C0)) x0)) C0) (mM p 2 y0)
  let X := abscissa C x x tangent; let X0 := abscissaM p C0 x0 x0 tangent0
  let Y := tangent * (x - X) - y; let Y0 := sM p (mM p tangent0 (sM p x0 X0)) y0
  let slope := (Y - m * n * N) / (X - N)
  let slope0 := dM p (sM p Y0 (mM p (mM p m0 n0) N0)) (sM p X0 N0)
  let sx := abscissa C X N slope; let sx0 := abscissaM p C0 X0 N0 slope0
  let sy := slope * (N - sx) - m * n * N; let sy0 := sM p (mM p slope0 (sM p N0 sx0)) (mM p (mM p m0 n0) N0)
  let chord := (vQ + sy) / (pQ - sx); let chord0 := dM p (aM p v0 sy0) (sM p p0 sx0)
  let qQ := abscissa C pQ sx chord; let q0 := abscissaM p C0 p0 sx0 chord0
  let ord := chord * (pQ - qQ) - vQ; let ord0 := sM p (mM p chord0 (sM p p0 q0)) v0
  let a := (products t x y z w).2.2.1; let a0 := (productsM p t0 x0 y0 z0 w0).2.2.1
  let r := (products t x y z w).2.2.2.1; let r0 := (productsM p t0 x0 y0 z0 w0).2.2.2.1
  let g := (products t x y z w).2.2.2.2.1; let g0 := (productsM p t0 x0 y0 z0 w0).2.2.2.2.1
  let u := (products t x y z w).2.2.2.2.2.1; let u0 := (productsM p t0 x0 y0 z0 w0).2.2.2.2.2.1
  let vk := (products t x y z w).2.2.2.2.2.2; let vk0 := (productsM p t0 x0 y0 z0 w0).2.2.2.2.2.2
  have hval' : vABC p t0 m0 n0 N0 x0 y0 z0 X0 sx0 p0 slope0 r0 q0 g0 a0 u0 vk0 = true := hval
  obtain ⟨h1t, h1m, ht0, hm0, hn0, hmn0, hN1, hz0, hy0, hXN, hpsx,
    hx0, hx1, hms0, hms1, hr0, hq0, hp0, hg0, ha0, hu0, hvk0⟩ := vABCs hval'
  obtain ⟨hm, hn, hC⟩ : GA p m m0 ∧ GA p n n0 ∧ GA p C C0 :=
    parG hp2048 ht h1t h1m
  have hN : GA p N N0 := (hn.pow 2).sub g1
  have hHx : GA p x x0 := hN
  have hHy : GA p y y0 := (hm.mul hn).mul hN
  obtain ⟨hWz, hWw⟩ : GA p z z0 ∧ GA p w w0 := phi_goodAt hp2048 hC hHx hHy.neg hN1
  obtain ⟨hp_g, hv_g⟩ : GA p pQ p0 ∧ GA p vQ v0 := psi_goodAt hp5 hp2048 hC hWz hWw hz0
  have htan : GA p tangent tangent0 :=
    (((((gN 3).mul (hHx.pow 2)).add
      (((gN 2).mul (g1.add hC)).mul hHx)).add hC)).div hp2048
      ((gN 2).mul hHy) (mNz h2 hy0)
  have hX : GA p X X0 := abG hC hHx hHx htan
  have hY : GA p Y Y0 := (htan.mul (hHx.sub hX)).sub hHy
  have hsl : GA p slope slope0 := (hY.sub ((hm.mul hn).mul hN)).div hp2048 (hX.sub hN) hXN
  have hsx : GA p sx sx0 := abG hC hX hN hsl
  have hsy : GA p sy sy0 := (hsl.mul (hN.sub hsx)).sub ((hm.mul hn).mul hN)
  have hch : GA p chord chord0 := (hv_g.add hsy).div hp2048 (hp_g.sub hsx) hpsx
  have hq : GA p qQ q0 := abG hC hp_g hsx hch
  have hord : GA p ord ord0 := (hch.mul (hp_g.sub hq)).sub hv_g
  have ha_g : GA p a a0 := ((hv_g.sub (hch.mul (hp_g.add gZ))).mul
    ((hHy.div hp2048 (hHx.add gZ) (by rw [addM_zero_mod]; exact hx0)).sub htan)).div hp2048
    (((hm.mul hn).mul hN).sub (hsl.mul (hN.add gZ))) (by rw [subM_mulM_addM_zero]; exact hms0)
  have hrat1 := ((hv_g.sub (hch.mul (hp_g.add g1))).mul
    ((hHy.div hp2048 (hHx.add g1) hx1).sub htan)).div hp2048
    (((hm.mul hn).mul hN).sub (hsl.mul (hN.add g1))) hms1
  have hr_g : GA p r r0 := hWw.div hp2048 ((gN 2).mul hWz) (mNz h2 hz0)
  have hg_g : GA p g g0 := (hn.mul hrat1).div hp2048 hr_g hr0
  have hu_g : GA p u u0 := hord.div hp2048 (hq.mul hg_g) (mNz hq0 hg0)
  have hvk_g : GA p vk vk0 := hv_g.div hp2048 (hp_g.mul hr_g) (mNz hp0 hr0)
  have ha_s : GA p (sextuple t x y z w).1.1 (sextupleM p t0 x0 y0 z0 w0).1.1 := ha_g
  let b := (sextuple t x y z w).1.2.1; let b0 := (sextupleM p t0 x0 y0 z0 w0).1.2.1
  let c := (sextuple t x y z w).1.2.2.1; let c0 := (sextupleM p t0 x0 y0 z0 w0).1.2.2.1
  let d := (sextuple t x y z w).1.2.2.2.1; let d0 := (sextupleM p t0 x0 y0 z0 w0).1.2.2.2.1
  let ell := (sextuple t x y z w).2.m45; let ell0 := (sextupleM p t0 x0 y0 z0 w0).2.m45
  let e := (sextuple t x y z w).1.2.2.2.2.1; let e0 := (sextupleM p t0 x0 y0 z0 w0).1.2.2.2.2.1
  let f := (sextuple t x y z w).1.2.2.2.2.2; let f0 := (sextupleM p t0 x0 y0 z0 w0).1.2.2.2.2.2
  have hb_g : GA p b b0 := ((hm.pow 2).sub g1).div hp2048 ha_g ha0
  have hc_g : GA p c c0 := hp_g.div hp2048 ha_g ha0
  have hd_g : GA p d d0 := hq.div hp2048 ha_g ha0
  have hell_g : GA p ell ell0 := (((ha_g.add hb_g).sub hc_g).sub hd_g).div hp2048
    ((gN 2).mul (hm.sub hn)) (mNz h2 hmn0)
  let tot := a + b - 2 * m * ell; let tot0 := sM p (aM p a0 b0) (mM p (mM p 2 m0) ell0)
  let del := r * g * u * vk / (m * n); let del0 := dM p (mM p (mM p (mM p r0 g0) u0) vk0) (mM p m0 n0)
  have htot_g : GA p tot tot0 := (ha_g.add hb_g).sub (((gN 2).mul hm).mul hell_g)
  have hdel_g : GA p del del0 := (((hr_g.mul hg_g).mul hu_g).mul hvk_g).div hp2048 (hm.mul hn) (mNz hm0 hn0)
  have he_g : GA p e e0 := (htot_g.add hdel_g).div hp2048 (gN 2) h2
  have hf_g : GA p f f0 := (htot_g.sub hdel_g).div hp2048 (gN 2) h2
  refine ⟨ha_s, hb_g, hc_g, hd_g, he_g, hf_g, hm, hr_g, hg_g, hu_g, hvk_g, hn, hell_g,
    ⟨h1t, ht0, hm0, hn0, hr0, hg0, ha0, hu0, hvk0⟩, ?_⟩
  exact ⟨(g1.sub (ht.pow 2)).ne_zero h1t,
    (g1.add hm).ne_zero h1m, ht.ne_zero ht0, hm.ne_zero hm0, hn.ne_zero hn0,
    (hm.sub hn).ne_zero hmn0, (hN.add g1).ne_zero hN1,
    hWz.ne_zero hz0, hHy.ne_zero hy0, (hX.sub hN).ne_zero hXN, (hp_g.sub hsx).ne_zero hpsx,
    hHx.ne_zero hx0, (hHx.add g1).ne_zero hx1,
    (((hm.mul hn).mul hN).sub (hsl.mul hN)).ne_zero hms0,
    (((hm.mul hn).mul hN).sub (hsl.mul (hN.add g1))).ne_zero hms1,
    hr_g.ne_zero hr0, hq.ne_zero hq0, hp_g.ne_zero hp0, hg_g.ne_zero hg0,
    ha_g.ne_zero ha0, hu_g.ne_zero hu0, hvk_g.ne_zero hvk0⟩
lemma famABG (hp5 : 5 ≤ p) (hp2048 : p < 2048) {t : ℚ} {t0 : ℕ}
    (hval : chkABM p t0 = true) (ht : GA p t t0) :
    GA p (familyAB t).1 (famABM p t0).1 ∧
    GA p (familyAB t).2 (famABM p t0).2 ∧
    ValidAB_Q t := by
  have hfs := famSexG hp5 hp2048 hval ht
  dsimp only at hfs
  generalize hsf : sfH2 t = sf at hfs
  rcases sf with ⟨x, y, z, w⟩
  generalize hsf0 : sfH2M p t0 = sf0 at hfs
  rcases sf0 with ⟨x0, y0, z0, w0⟩
  generalize hsex : sextuple t x y z w = sx at hfs
  rcases sx with ⟨⟨a, b, c, d, e, f⟩, mk⟩
  generalize hsex0 : sextupleM p t0 x0 y0 z0 w0 = sx0 at hfs
  rcases sx0 with ⟨⟨a0, b0, c0, d0, e0, f0⟩, mk0⟩
  obtain ⟨ha, hb, hc, hd, he, hf, _, _, _, _, _, _, _, _, hvQ⟩ := hfs
  have hcoeff := cfSexG hp5 hp2048 ha hb hc hd he hf
  generalize hcc : coefficients (sym6 a b c d e f) = cc at hcoeff
  rcases cc with ⟨A, B, X, Y⟩
  generalize hcc0 : cfM p (s6M p a0 b0 c0 d0 e0 f0) = cc0 at hcoeff
  rcases cc0 with ⟨A0, B0, X0, Y0⟩
  rw [fABEq hsf hsex hcc, fABMEq hsf0 hsex0 hcc0]
  exact ⟨hcoeff.1, hcoeff.2, hvQ⟩
private lemma asSexG (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    {t a b c d e f : ℚ} {mk : Marks ℚ}
    {t0 a0 b0 c0 d0 e0 f0 : ℕ} {mk0 : Marks ℕ}
    (ht : GA p t t0) (ha : GA p a a0) (hb : GA p b b0) (hc : GA p c c0)
    (hd : GA p d d0) (he : GA p e e0) (hf : GA p f f0)
    (hm : GA p mk.m01 mk0.m01) (hr : GA p mk.m02 mk0.m02) (hg : GA p mk.m03 mk0.m03)
    (hu : GA p mk.m12 mk0.m12) (hvk : GA p mk.m13 mk0.m13)
    (hn : GA p mk.m23 mk0.m23) (hell : GA p mk.m45 mk0.m45)
    (h1t : sM p 1 (pM p t0 2) % p ≠ 0) (ht0 : t0 % p ≠ 0)
    (hm0 : mk0.m01 % p ≠ 0) (hn0 : mk0.m23 % p ≠ 0) (hr0 : mk0.m02 % p ≠ 0) (hg0 : mk0.m03 % p ≠ 0)
    (ha0 : a0 % p ≠ 0) (hu0 : mk0.m12 % p ≠ 0) (hvk0 : mk0.m13 % p ≠ 0)
    (hAll : vAllS p t0 a0 b0 c0 d0 e0 f0 mk0 = true)
    (hm0_eq : (parametersM p t0).1 = mk0.m01)
    (h04e : mk.m04 = lastMark a c d b e mk.m45 mk.m23 (mk.m02 * mk.m03))
    (h05e : mk.m05 = lastMark a c d b f mk.m45 mk.m23 (mk.m02 * mk.m03))
    (h14e : mk.m14 = lastMark b c d a e mk.m45 mk.m23 (mk.m12 * mk.m13))
    (h15e : mk.m15 = lastMark b c d a f mk.m45 mk.m23 (mk.m12 * mk.m13))
    (h24e : mk.m24 = lastMark c a b d e mk.m45 mk.m01 (mk.m02 * mk.m12))
    (h25e : mk.m25 = lastMark c a b d f mk.m45 mk.m01 (mk.m02 * mk.m12))
    (h34e : mk.m34 = lastMark d a b c e mk.m45 mk.m01 (mk.m03 * mk.m13))
    (h35e : mk.m35 = lastMark d a b c f mk.m45 mk.m01 (mk.m03 * mk.m13))
    (h04m : mk0.m04 = lMM p a0 c0 d0 b0 e0 mk0.m45 mk0.m23 (mM p mk0.m02 mk0.m03))
    (h05m : mk0.m05 = lMM p a0 c0 d0 b0 f0 mk0.m45 mk0.m23 (mM p mk0.m02 mk0.m03))
    (h14m : mk0.m14 = lMM p b0 c0 d0 a0 e0 mk0.m45 mk0.m23 (mM p mk0.m12 mk0.m13))
    (h15m : mk0.m15 = lMM p b0 c0 d0 a0 f0 mk0.m45 mk0.m23 (mM p mk0.m12 mk0.m13))
    (h24m : mk0.m24 = lMM p c0 a0 b0 d0 e0 mk0.m45 mk0.m01 (mM p mk0.m02 mk0.m12))
    (h25m : mk0.m25 = lMM p c0 a0 b0 d0 f0 mk0.m45 mk0.m01 (mM p mk0.m02 mk0.m12))
    (h34m : mk0.m34 = lMM p d0 a0 b0 c0 e0 mk0.m45 mk0.m01 (mM p mk0.m03 mk0.m13))
    (h35m : mk0.m35 = lMM p d0 a0 b0 c0 f0 mk0.m45 mk0.m01 (mM p mk0.m03 mk0.m13)) :
    let ell := mk.m45; let h1 := e / (ell + 1); let h2 := f / (ell + 1)
    GA p (asOf t a b c d e f mk).1 (asOfM p t0 a0 b0 c0 d0 e0 f0 mk0).1 ∧
    GA p (asOf t a b c d e f mk).2.1 (asOfM p t0 a0 b0 c0 d0 e0 f0 mk0).2.1 ∧
    (∀ i : Fin 22, GA p ((asOf t a b c d e f mk).2.2 i).1 ((asOfM p t0 a0 b0 c0 d0 e0 f0 mk0).2.2 i).1 ∧
      GA p ((asOf t a b c d e f mk).2.2 i).2 ((asOfM p t0 a0 b0 c0 d0 e0 f0 mk0).2.2 i).2) ∧
    (ell ≠ 0 ∧ ell + 1 ≠ 0 ∧ ell - 1 ≠ 0 ∧
     e * mk.m23 + ell ≠ 0 ∧ f * mk.m23 + ell ≠ 0 ∧ e * mk.m01 + ell ≠ 0 ∧ f * mk.m01 + ell ≠ 0 ∧
     mk.m04 ≠ 0 ∧ mk.m05 ≠ 0 ∧ mk.m14 ≠ 0 ∧ mk.m15 ≠ 0 ∧
     mk.m24 ≠ 0 ∧ mk.m25 ≠ 0 ∧ mk.m34 ≠ 0 ∧ mk.m35 ≠ 0 ∧
     (a - b) * ((a - b) ^ 2 / 4 - 1 + c * d * e * f) / 2 ≠ 0 ∧
     (c - d) * ((c - d) ^ 2 / 4 - 1 + a * b * e * f) / 2 ≠ 0 ∧
     (quintuple (sym5 a b c d f) e).2 ≠ 0 ∧ (quintuple (sym5 a b c d e) f).2 ≠ 0 ∧
     (1 - t ^ 2) * (h1 ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h1 ≠ 0 ∧
     (1 - t ^ 2) * (h2 ^ 2 + 1) + 2 * (t ^ 2 + 2 * t - 1) * h2 ≠ 0 ∧
     extraRoot t h1 a ≠ 0 ∧ extraRoot t h2 a ≠ 0) := by
  dsimp only [vAllS, nzM] at hAll
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hAll
  rcases hAll with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htm1, htp1⟩, hell0⟩, hellp1⟩, hellm1⟩,
    hen0⟩, hfn0⟩, hem0⟩, hfm0⟩, hm04⟩, hm05⟩, hm14⟩, hm15⟩, hm24⟩, hm25⟩, hm34⟩, hm35⟩,
    hv01⟩, hv23⟩, hv4⟩, hv5⟩, hU1⟩, hU2⟩, hu1⟩, hu2⟩, hex1⟩, hex2⟩, hF01⟩, hF23⟩,
    hch4⟩, hch5⟩, hF04⟩, hF05⟩
  have hm_s := mSmNz hp5 Fact.out
  have h2 := hm_s.1; have h4 := hm_s.2.2.1; have h6 := hm_s.2.2.2.1
  have h1p : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega : 1 < p)]; omega
  have hm04_g : GA p mk.m04 mk0.m04 := by rw [h04e, h04m]; exact lMG hp5 hp2048 ha hc hd hb he hell hn (hr.mul hg) (mNz hr0 hg0) hn0 hen0
  have hm05_g : GA p mk.m05 mk0.m05 := by rw [h05e, h05m]; exact lMG hp5 hp2048 ha hc hd hb hf hell hn (hr.mul hg) (mNz hr0 hg0) hn0 hfn0
  have hm14_g : GA p mk.m14 mk0.m14 := by rw [h14e, h14m]; exact lMG hp5 hp2048 hb hc hd ha he hell hn (hu.mul hvk) (mNz hu0 hvk0) hn0 hen0
  have hm15_g : GA p mk.m15 mk0.m15 := by rw [h15e, h15m]; exact lMG hp5 hp2048 hb hc hd ha hf hell hn (hu.mul hvk) (mNz hu0 hvk0) hn0 hfn0
  have hm24_g : GA p mk.m24 mk0.m24 := by rw [h24e, h24m]; exact lMG hp5 hp2048 hc ha hb hd he hell hm (hr.mul hu) (mNz hr0 hu0) hm0 hem0
  have hm25_g : GA p mk.m25 mk0.m25 := by rw [h25e, h25m]; exact lMG hp5 hp2048 hc ha hb hd hf hell hm (hr.mul hu) (mNz hr0 hu0) hm0 hfm0
  have hm34_g : GA p mk.m34 mk0.m34 := by rw [h34e, h34m]; exact lMG hp5 hp2048 hd ha hb hc he hell hm (hg.mul hvk) (mNz hg0 hvk0) hm0 hem0
  have hm35_g : GA p mk.m35 mk0.m35 := by rw [h35e, h35m]; exact lMG hp5 hp2048 hd ha hb hc hf hell hm (hg.mul hvk) (mNz hg0 hvk0) hm0 hfm0
  have hcoeff := cfG hp5 hp2048 (s6G ha hb hc hd he hf)
  have hF01_g := qG hp5 hp2048 (ha.add hb) (ha.mul hb) (s4G hc hd he hf)
  have hF02_g := qG hp5 hp2048 (ha.add hc) (ha.mul hc) (s4G hb hd he hf)
  have hF03_g := qG hp5 hp2048 (ha.add hd) (ha.mul hd) (s4G hb hc he hf)
  have hF04_g := qG hp5 hp2048 (ha.add he) (ha.mul he) (s4G hb hc hd hf)
  have hF05_g := qG hp5 hp2048 (ha.add hf) (ha.mul hf) (s4G hb hc hd he)
  have hF12_g := qG hp5 hp2048 (hb.add hc) (hb.mul hc) (s4G ha hd he hf)
  have hF13_g := qG hp5 hp2048 (hb.add hd) (hb.mul hd) (s4G ha hc he hf)
  have hF14_g := qG hp5 hp2048 (hb.add he) (hb.mul he) (s4G ha hc hd hf)
  have hF15_g := qG hp5 hp2048 (hb.add hf) (hb.mul hf) (s4G ha hc hd he)
  have hF23_g := qG hp5 hp2048 (hc.add hd) (hc.mul hd) (s4G ha hb he hf)
  have hF24_g := qG hp5 hp2048 (hc.add he) (hc.mul he) (s4G ha hb hd hf)
  have hF25_g := qG hp5 hp2048 (hc.add hf) (hc.mul hf) (s4G ha hb hd he)
  have hF34_g := qG hp5 hp2048 (hd.add he) (hd.mul he) (s4G ha hb hc hf)
  have hF35_g := qG hp5 hp2048 (hd.add hf) (hd.mul hf) (s4G ha hb hc he)
  have hF45_g := qG hp5 hp2048 (he.add hf) (he.mul hf) (s4G ha hb hc hd)
  have hch0 := (((gN 3).mul (hcoeff.2.2.1.pow 2)).add ((gN 4).mul hcoeff.1)).neg
  have hch1 := (gN 8).mul hcoeff.2.2.2
  have hch2 := ((gN 6).neg).mul hcoeff.2.2.1
  have hchart_g := And.intro hch0 (And.intro hch1 (And.intro hch2 (And.intro (gZ (p := p)) (g1 (p := p)))))
  have hq4_g := qnG hp5 hp2048 (s5G ha hb hc hd hf) he
  have hq5_g := qnG hp5 hp2048 (s5G ha hb hc hd he) hf
  have hv01_g := ((ha.sub hb).mul (((((ha.sub hb).pow 2).div hp2048 (gN 4) h4).sub g1).add
    (((hc.mul hd).mul he).mul hf))).div hp2048 (gN 2) h2
  have hv23_g := ((hc.sub hd).mul (((((hc.sub hd).pow 2).div hp2048 (gN 4) h4).sub g1).add
    (((ha.mul hb).mul he).mul hf))).div hp2048 (gN 2) h2
  have hh1_g := he.div hp2048 (hell.add g1) hellp1
  have hh2_g := hf.div hp2048 (hell.add g1) hellp1
  have hU1_g := ((g1.sub (ht.pow 2)).mul ((hh1_g.pow 2).add g1)).add
    (((gN 2).mul (((ht.pow 2).add ((gN 2).mul ht)).sub g1)).mul hh1_g)
  have hU2_g := ((g1.sub (ht.pow 2)).mul ((hh2_g.pow 2).add g1)).add
    (((gN 2).mul (((ht.pow 2).add ((gN 2).mul ht)).sub g1)).mul hh2_g)
  have hxi1_g := xiG hp2048 ht hh1_g ha h1t ha0 htm1 (by rw [hm0_eq]; exact hu1)
  have hxi2_g := xiG hp2048 ht hh2_g ha h1t ha0 htm1 (by rw [hm0_eq]; exact hu2)
  have hxr1_g := xrG hp5 hp2048 ht hh1_g ha ht0 htm1 htp1 ha0 hU1
  have hxr2_g := xrG hp5 hp2048 ht hh2_g ha ht0 htm1 htp1 ha0 hU2
  dsimp only [asOf, asOfM]
  refine ⟨hcoeff.1, hcoeff.2.1, fun i => ?_,
    hell.ne_zero hell0, (hell.add g1).ne_zero hellp1, (hell.sub g1).ne_zero hellm1,
    ((he.mul hn).add hell).ne_zero hen0, ((hf.mul hn).add hell).ne_zero hfn0,
    ((he.mul hm).add hell).ne_zero hem0, ((hf.mul hm).add hell).ne_zero hfm0,
    hm04_g.ne_zero hm04, hm05_g.ne_zero hm05, hm14_g.ne_zero hm14, hm15_g.ne_zero hm15,
    hm24_g.ne_zero hm24, hm25_g.ne_zero hm25, hm34_g.ne_zero hm34, hm35_g.ne_zero hm35,
    hv01_g.ne_zero hv01, hv23_g.ne_zero hv23, hq4_g.2.ne_zero hv4, hq5_g.2.ne_zero hv5,
    hU1_g.ne_zero hU1, hU2_g.ne_zero hU2, hxr1_g.ne_zero hex1, hxr2_g.ne_zero hex2⟩
  fin_cases i
  · exact ⟨hcoeff.2.2.1, hcoeff.2.2.2⟩
  · exact pG hp5 hp2048 hF01_g (ha.add hb) (s4G hc hd he hf) hm hm0
  · exact pG hp5 hp2048 hF02_g (ha.add hc) (s4G hb hd he hf) hr hr0
  · exact pG hp5 hp2048 hF03_g (ha.add hd) (s4G hb hc he hf) hg hg0
  · exact pG hp5 hp2048 hF04_g (ha.add he) (s4G hb hc hd hf) hm04_g hm04
  · exact pG hp5 hp2048 hF05_g (ha.add hf) (s4G hb hc hd he) hm05_g hm05
  · exact pG hp5 hp2048 hF12_g (hb.add hc) (s4G ha hd he hf) hu hu0
  · exact pG hp5 hp2048 hF13_g (hb.add hd) (s4G ha hc he hf) hvk hvk0
  · exact pG hp5 hp2048 hF14_g (hb.add he) (s4G ha hc hd hf) hm14_g hm14
  · exact pG hp5 hp2048 hF15_g (hb.add hf) (s4G ha hc hd he) hm15_g hm15
  · exact pG hp5 hp2048 hF23_g (hc.add hd) (s4G ha hb he hf) hn hn0
  · exact pG hp5 hp2048 hF24_g (hc.add he) (s4G ha hb hd hf) hm24_g hm24
  · exact pG hp5 hp2048 hF25_g (hc.add hf) (s4G ha hb hd he) hm25_g hm25
  · exact pG hp5 hp2048 hF34_g (hd.add he) (s4G ha hb hc hf) hm34_g hm34
  · exact pG hp5 hp2048 hF35_g (hd.add hf) (s4G ha hb hc he) hm35_g hm35
  · exact pG hp5 hp2048 hF45_g (he.add hf) (s4G ha hb hc hd) hell hell0
  · exact dG hp5 hp2048 hF01_g gZ hv01_g g1 hF01 h1p
  · exact dG hp5 hp2048 hF23_g gZ hv23_g g1 hF23 h1p
  · exact dG hp5 hp2048 hchart_g hq4_g.1 hq4_g.2 (gN 6) hch4 h6
  · exact dG hp5 hp2048 hchart_g hq5_g.1 hq5_g.2 (gN 6) hch5 h6
  · exact dG hp5 hp2048 hF04_g hxi1_g hxr1_g g1 hF04 h1p
  · exact dG hp5 hp2048 hF05_g hxi2_g hxr2_g g1 hF05 h1p
lemma famAtG (hp5 : 5 ≤ p) (hp2048 : p < 2048) {t : ℚ} {t0 : ℕ}
    (hval : chkAllM p t0 = true) (ht : GA p t t0) :
    GA p (familyAt t).1 (famAtM p t0).1 ∧
    GA p (familyAt t).2.1 (famAtM p t0).2.1 ∧
    (∀ i : Fin 22,
      GA p ((familyAt t).2.2 i).1 ((famAtM p t0).2.2 i).1 ∧
      GA p ((familyAt t).2.2 i).2 ((famAtM p t0).2.2 i).2) ∧
    ThreefoldValid t (sfH2 t).1 (sfH2 t).2.1
      (sfH2 t).2.2.1 (sfH2 t).2.2.2 ∧
    ((parameters t).2.1 ^ 2 - 1 + 1 ≠ 0) := by
  generalize hsf0 : sfH2M p t0 = sf0
  rcases sf0 with ⟨x0, y0, z0, w0⟩
  generalize hsex0 : sextupleM p t0 x0 y0 z0 w0 = sx0
  rcases sx0 with ⟨⟨a0, b0, c0, d0, e0, f0⟩, mk0⟩
  rw [chkAllEq hsf0 hsex0] at hval
  obtain ⟨hAB, hAll⟩ := Bool.and_eq_true_iff.mp hval
  have hfs := famSexG hp5 hp2048 hAB ht
  dsimp only at hfs
  rw [hsf0, hsex0] at hfs
  generalize hsf : sfH2 t = sf at hfs ⊢
  rcases sf with ⟨x, y, z, w⟩
  generalize hsex : sextuple t x y z w = sx at hfs
  rcases sx with ⟨⟨a, b, c, d, e, f⟩, mk⟩
  obtain ⟨ha, hb, hc, hd, he, hf, hm, hr, hg, hu, hvk, hn, hell,
    ⟨h1t, ht0, hm0, hn0, hr0, hg0, ha0, hu0, hvk0⟩, hvQ⟩ := hfs
  have hmkQ := sxQm t x y z w; dsimp only at hmkQ; rw [hsex] at hmkQ
  obtain ⟨hm_eq, hn_eq, ha_eq, e04, e05, e14, e15, e24, e25, e34, e35⟩ := hmkQ
  have hmkM := sxMm (p := p) t0 x0 y0 z0 w0; dsimp only at hmkM; rw [hsex0] at hmkM
  obtain ⟨hm0eq, m04, m05, m14, m15, m24, m25, m34, m35⟩ := hmkM
  have has := asSexG hp5 hp2048 ht ha hb hc hd he hf
    hm hr hg hu hvk hn hell h1t ht0 hm0 hn0 hr0 hg0 ha0 hu0 hvk0 hAll hm0eq
    e04 e05 e14 e15 e24 e25 e34 e35 m04 m05 m14 m15 m24 m25 m34 m35
  rw [fAtEq hsf hsex, fAtMEq hsf0 hsex0]
  generalize asOf t a b c d e f mk = res at has ⊢
  generalize asOfM p t0 a0 b0 c0 d0 e0 f0 mk0 = res0 at has ⊢
  obtain ⟨hA_g, hB_g, hpts_g, hRest⟩ := has
  dsimp only [ValidAB_Q] at hvQ
  rw [hsf] at hvQ
  dsimp only [ThreefoldValid]
  rw [hsex]
  rcases hvQ with ⟨q1, _, q3, q4, _, _, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22⟩
  rcases hRest with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23⟩
  refine ⟨hA_g, hB_g, hpts_g, ?_, q7⟩
  rw [← hn_eq] at r4 r5
  rw [← hm_eq] at r6 r7
  rw [← ha_eq] at r16 r17 r18 r19 r22 r23
  exact ⟨q1, q3, q4, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23⟩
end GoodAtSteps
private lemma cfS6RF {S : Set ℚ} {a b c d e f : ℚ → ℚ}
    (ha : IRF S a) (hb : IRF S b) (hc : IRF S c)
    (hd : IRF S d) (he : IRF S e) (hf : IRF S f) :
    IRF S (fun t => (coefficients (sym6 (a t) (b t) (c t) (d t) (e t) (f t))).1) ∧
    IRF S (fun t => (coefficients (sym6 (a t) (b t) (c t) (d t) (e t) (f t))).2.1) := by
  let K := IRF.const S
  let s1 := fun t => (sym6 (a t) (b t) (c t) (d t) (e t) (f t)).1
  let s2 := fun t => (sym6 (a t) (b t) (c t) (d t) (e t) (f t)).2.1
  let s3 := fun t => (sym6 (a t) (b t) (c t) (d t) (e t) (f t)).2.2.1
  let s4 := fun t => (sym6 (a t) (b t) (c t) (d t) (e t) (f t)).2.2.2.1
  let s5 := fun t => (sym6 (a t) (b t) (c t) (d t) (e t) (f t)).2.2.2.2.1
  let s6 := fun t => (sym6 (a t) (b t) (c t) (d t) (e t) (f t)).2.2.2.2.2
  have hs1 : IRF S s1 := ((((ha.add hb).add hc).add hd).add he).add hf
  have hs2 : IRF S s2 := ((((((((((((((ha.mul hb).add (ha.mul hc)).add (ha.mul hd)).add (ha.mul he)).add (ha.mul hf)).add (hb.mul hc)).add (hb.mul hd)).add (hb.mul he)).add (hb.mul hf)).add (hc.mul hd)).add (hc.mul he)).add (hc.mul hf)).add (hd.mul he)).add (hd.mul hf)).add (he.mul hf)
  have hs3 : IRF S s3 := ((((((((((((((((((((ha.mul hb).mul hc).add ((ha.mul hb).mul hd)).add ((ha.mul hb).mul he)).add ((ha.mul hb).mul hf)).add ((ha.mul hc).mul hd)).add ((ha.mul hc).mul he)).add ((ha.mul hc).mul hf)).add ((ha.mul hd).mul he)).add ((ha.mul hd).mul hf)).add ((ha.mul he).mul hf)).add ((hb.mul hc).mul hd)).add ((hb.mul hc).mul he)).add ((hb.mul hc).mul hf)).add ((hb.mul hd).mul he)).add ((hb.mul hd).mul hf)).add ((hb.mul he).mul hf)).add ((hc.mul hd).mul he)).add ((hc.mul hd).mul hf)).add ((hc.mul he).mul hf)).add ((hd.mul he).mul hf)
  have hs4 : IRF S s4 := ((((((((((((((((ha.mul hb).mul hc).mul hd).add (((ha.mul hb).mul hc).mul he)).add (((ha.mul hb).mul hc).mul hf)).add (((ha.mul hb).mul hd).mul he)).add (((ha.mul hb).mul hd).mul hf)).add (((ha.mul hb).mul he).mul hf)).add (((ha.mul hc).mul hd).mul he)).add (((ha.mul hc).mul hd).mul hf)).add (((ha.mul hc).mul he).mul hf)).add (((ha.mul hd).mul he).mul hf)).add (((hb.mul hc).mul hd).mul he)).add (((hb.mul hc).mul hd).mul hf)).add (((hb.mul hc).mul he).mul hf)).add (((hb.mul hd).mul he).mul hf)).add (((hc.mul hd).mul he).mul hf)
  have hs5 : IRF S s5 := ((((((((ha.mul hb).mul hc).mul hd).mul he).add ((((ha.mul hb).mul hc).mul hd).mul hf)).add ((((ha.mul hb).mul hc).mul he).mul hf)).add ((((ha.mul hb).mul hd).mul he).mul hf)).add ((((ha.mul hc).mul hd).mul he).mul hf)).add ((((hb.mul hc).mul hd).mul he).mul hf)
  have hs6 : IRF S s6 := ((((ha.mul hb).mul hc).mul hd).mul he).mul hf
  let cu := fun t => s1 t * s1 t - 4 * s2 t
  have hcu : IRF S cu := (hs1.mul hs1).sub ((K 4).mul hs2)
  let cX := fun t => 3 * (-cu t * cu t + 56 * s1 t * s1 t - 128 * s2 t + 64 * s4 t + 128 * s6 t - 256) / 32
  have hcX : IRF S cX := ((K 3).mul ((((((hcu.neg.mul hcu).add (((K 56).mul hs1).mul hs1)).sub
    ((K 128).mul hs2)).add ((K 64).mul hs4)).add
    ((K 128).mul hs6)).sub (K 256))).div (K 32) (fun _ _ => by norm_num)
  let cY := fun t => 27 * (-3 * s1 t * cu t * cu t + 16 * s1 t ^ 3 - 32 * cu t * s3 t - 128 * s1 t * s2 t -
    64 * s1 t * s4 t + 256 * s1 t + 512 * s3 t + 256 * s5 t) / 128
  have hcY : IRF S cY := ((K 27).mul (((((((((((K (-3)).mul hs1).mul hcu).mul hcu).add
    ((K 16).mul (hs1.pow 3))).sub (((K 32).mul hcu).mul hs3)).sub
    (((K 128).mul hs1).mul hs2)).sub (((K 64).mul hs1).mul hs4)).add
    ((K 256).mul hs1)).add ((K 512).mul hs3)).add
    ((K 256).mul hs5))).div (K 128) (fun _ _ => by norm_num)
  let cr := fun t => s1 t * cu t + 8 * s3 t
  have hcr : IRF S cr := (hs1.mul hcu).add ((K 8).mul hs3)
  let cH := fun t => 81 * (cr t * cr t + 8 * s5 t * cr t - cu t * cu t * s6 t + 64 * s6 t * (s4 t + s6 t)) / 4
  have hcH : IRF S cH := ((K 81).mul ((((hcr.mul hcr).add (((K 8).mul hs5).mul hcr)).sub
    ((hcu.mul hcu).mul hs6)).add (((K 64).mul hs6).mul (hs4.add hs6)))).div
    (K 4) (fun _ _ => by norm_num)
  let cm := fun t => -3 * s1 t / 2
  have hcm : IRF S cm := ((K (-3)).mul hs1).div (K 2) (fun _ _ => by norm_num)
  let cA := fun t => (cm t ^ 4 - 6 * cX t * cm t ^ 2 + 8 * cY t * cm t - 3 * cX t ^ 2 - cH t) / 4
  have hcA : IRF S cA := (((((hcm.pow 4).sub (((K 6).mul hcX).mul (hcm.pow 2))).add
    (((K 8).mul hcY).mul hcm)).sub ((K 3).mul (hcX.pow 2))).sub hcH).div
    (K 4) (fun _ _ => by norm_num)
  have hcB := (hcY.pow 2).sub (hcX.mul ((hcX.pow 2).add hcA))
  exact ⟨hcA, hcB⟩
lemma famABRF {S : Set ℚ} (hval : ∀ t ∈ S, ValidAB_Q t) :
    IRF S (fun t => (familyAB t).1) ∧ IRF S (fun t => (familyAB t).2) := by
  let K := IRF.const S
  let sf := sfH2 (K := ℚ)
  let pr := fun t : ℚ => products t (sf t).1 (sf t).2.1 (sf t).2.2.1 (sf t).2.2.2
  let sx := fun t : ℚ => sextuple t (sf t).1 (sf t).2.1 (sf t).2.2.1 (sf t).2.2.2
  have ht : IRF S (fun t => t) := IRF.id S
  have hm : IRF S (fun t => (parameters t).1) :=
    (((K 2).mul ht).div ((K 1).sub (ht.pow 2)) (fun t htS => (hval t htS).1)).sub (K 1)
  have hn : IRF S (fun t => (parameters t).2.1) :=
    hm.div ((K 1).add hm) (fun t htS => (hval t htS).2.1)
  have hC : IRF S (fun t => (parameters t).2.2) :=
    ((hm.pow 2).sub (K 1)).mul ((hn.pow 2).sub (K 1))
  have hN : IRF S (fun t => (parameters t).2.1 ^ 2 - 1) := (hn.pow 2).sub (K 1)
  have hx : IRF S (fun t => (sf t).1) := hN
  have hy : IRF S (fun t => (sf t).2.1) := (hm.mul hn).mul hN
  have hz : IRF S (fun t => (sf t).2.2.1) :=
    (hy.neg.div (hx.add (K 1)) (fun t htS => (hval t htS).2.2.2.2.2.2.1)).pow 2
  have hw : IRF S (fun t => (sf t).2.2.2) :=
    hy.neg.mul ((K 1).sub (((K 1).sub hC).div ((hx.add (K 1)).pow 2)
      (fun t htS => pow_ne_zero 2 (hval t htS).2.2.2.2.2.2.1)))
  have hp0 : IRF S (fun t => (psi (parameters t).2.2 (sf t).2.2.1 (sf t).2.2.2).1) :=
    ((hw.div ((K 2).mul hz) (fun t htS => mul_ne_zero (by norm_num) (hval t htS).2.2.2.2.2.2.2.1)).pow 2).sub (K 1)
  have hv0 : IRF S (fun t => (psi (parameters t).2.2 (sf t).2.2.1 (sf t).2.2.2).2) :=
    (hw.mul ((K 1).sub ((hC.pow 2).div (hz.pow 2)
      (fun t htS => pow_ne_zero 2 (hval t htS).2.2.2.2.2.2.2.1)))).div (K 8) (fun _ _ => by norm_num)
  let tanF : ℚ → ℚ := fun t => (3 * (sf t).1 ^ 2 + 2 * (1 + (parameters t).2.2) * (sf t).1 + (parameters t).2.2) / (2 * (sf t).2.1)
  have htan : IRF S tanF :=
    ((((K 3).mul (hx.pow 2)).add (((K 2).mul ((K 1).add hC)).mul hx)).add hC).div
      ((K 2).mul hy) (fun t htS => mul_ne_zero (by norm_num) (hval t htS).2.2.2.2.2.2.2.2.1)
  let XF : ℚ → ℚ := fun t => abscissa (parameters t).2.2 (sf t).1 (sf t).1 (tanF t)
  have hX : IRF S XF := (((htan.pow 2).sub ((K 1).add hC)).sub hx).sub hx
  let YF : ℚ → ℚ := fun t => tanF t * ((sf t).1 - XF t) - (sf t).2.1
  have hY : IRF S YF := (htan.mul (hx.sub hX)).sub hy
  let slF : ℚ → ℚ := fun t => let (m, n, _) := parameters t; let N := n ^ 2 - 1; (YF t - m * n * N) / (XF t - N)
  have hsl : IRF S slF :=
    (hY.sub ((hm.mul hn).mul hN)).div (hX.sub hN) (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.1)
  let sxF : ℚ → ℚ := fun t => abscissa (parameters t).2.2 (XF t) ((parameters t).2.1 ^ 2 - 1) (slF t)
  have hsx : IRF S sxF := (((hsl.pow 2).sub ((K 1).add hC)).sub hX).sub hN
  let syF : ℚ → ℚ := fun t => let (m, n, _) := parameters t; let N := n ^ 2 - 1; slF t * (N - sxF t) - m * n * N
  have hsy : IRF S syF := (hsl.mul (hN.sub hsx)).sub ((hm.mul hn).mul hN)
  let chF : ℚ → ℚ := fun t => let (p0, v0) := psi (parameters t).2.2 (sf t).2.2.1 (sf t).2.2.2; (v0 + syF t) / (p0 - sxF t)
  have hch : IRF S chF :=
    (hv0.add hsy).div (hp0.sub hsx) (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.2.1)
  let qF : ℚ → ℚ := fun t => abscissa (parameters t).2.2 (psi (parameters t).2.2 (sf t).2.2.1 (sf t).2.2.2).1 (sxF t) (chF t)
  have hq0 : IRF S qF := (((hch.pow 2).sub ((K 1).add hC)).sub hp0).sub hsx
  let ordF : ℚ → ℚ := fun t => let (p0, v0) := psi (parameters t).2.2 (sf t).2.2.1 (sf t).2.2.2; chF t * (p0 - qF t) - v0
  have hord : IRF S ordF := (hch.mul (hp0.sub hq0)).sub hv0
  have ha : IRF S (fun t => (sx t).1.1) :=
    ((hv0.sub (hch.mul (hp0.add (K 0)))).mul
      ((hy.div (hx.add (K 0)) (fun t htS => by rw [add_zero]; exact (hval t htS).2.2.2.2.2.2.2.2.2.2.2.1)).sub htan)).div
      (((hm.mul hn).mul hN).sub (hsl.mul (hN.add (K 0))))
      (fun t htS => by rw [add_zero]; exact (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hr : IRF S (fun t => (pr t).2.2.2.1) :=
    hw.div ((K 2).mul hz) (fun t htS => mul_ne_zero (by norm_num) (hval t htS).2.2.2.2.2.2.2.1)
  have hg : IRF S (fun t => (pr t).2.2.2.2.1) :=
    (hn.mul (((hv0.sub (hch.mul (hp0.add (K 1)))).mul
      ((hy.div (hx.add (K 1)) (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.1)).sub htan)).div
      (((hm.mul hn).mul hN).sub (hsl.mul (hN.add (K 1))))
      (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))).div hr
      (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hu : IRF S (fun t => (pr t).2.2.2.2.2.1) :=
    hord.div (hq0.mul hg) (fun t htS => mul_ne_zero (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hvk : IRF S (fun t => (pr t).2.2.2.2.2.2) :=
    hv0.div (hp0.mul hr) (fun t htS => mul_ne_zero (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hb : IRF S (fun t => (sx t).1.2.1) :=
    ((hm.pow 2).sub (K 1)).div ha (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hc : IRF S (fun t => (sx t).1.2.2.1) :=
    hp0.div ha (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hd : IRF S (fun t => (sx t).1.2.2.2.1) :=
    hq0.div ha (fun t htS => (hval t htS).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hell : IRF S (fun t => (sx t).2.m45) :=
    (((ha.add hb).sub hc).sub hd).div ((K 2).mul (hm.sub hn)) (fun t htS => mul_ne_zero (by norm_num) (hval t htS).2.2.2.2.2.1)
  have htot := (ha.add hb).sub (((K 2).mul hm).mul hell)
  have hdel := (((hr.mul hg).mul hu).mul hvk).div (hm.mul hn) (fun t htS => mul_ne_zero (hval t htS).2.2.2.1 (hval t htS).2.2.2.2.1)
  have he : IRF S (fun t => (sx t).1.2.2.2.2.1) := (htot.add hdel).div (K 2) (fun _ _ => by norm_num)
  have hf : IRF S (fun t => (sx t).1.2.2.2.2.2) := (htot.sub hdel).div (K 2) (fun _ _ => by norm_num)
  exact cfS6RF ha hb hc hd he hf
def M_cert : ℕ := 12111266477459416283655454862911030382907236048278394263
def tSeq (k : ℕ) : ℚ := ((2 + k * M_cert : ℕ) : ℚ)
lemma tSeq_injective : Function.Injective tSeq := by
  intro k1 k2 h
  have h1 : (2 + k1 * M_cert : ℕ) = (2 + k2 * M_cert : ℕ) := Nat.cast_injective h
  have hM : 0 < M_cert := by decide
  exact Nat.eq_of_mul_eq_mul_right hM (by omega)
lemma goodAt_tSeq {p : ℕ} [Fact p.Prime] (hdiv : p ∣ M_cert) (k : ℕ) :
    GA p (tSeq k) 2 := by
  refine ⟨pInt_nat _, ?_⟩
  dsimp only [tSeq]; rw [redMod_nat]
  rcases hdiv with ⟨c, hc⟩; rw [hc]; push_cast; simp
private def prm_0 : Ell3Prime := ⟨103,43,41,120,39,79,3,[[12,7,49,30,25,22,0,43,42,22,21,30,15,4,20,21,40,36,40,39,51,27,20,42,35,40,35,39,13,37,11,33],[35,27,15,50,12,8,0,24,48,43,22,9,44,35,28,1,18,27,24,26,22,44,4,43,9,15,14,0,40,26,18,38],[28,44,11,12,33,28,4,14,34,30,19,36,3,14,9,29,1,19,4,23,8,9,17,43,48,30,13,28,20,46,26,3],[18,44,37,41,20,16,10]]⟩
private def prm_1 : Ell3Prime := ⟨113,93,112,114,6,35,3,[[15,36,50,24,47,33,35,43,6,47,11,36,40,44,48,42,5,39,49,26,49,34,26,38,3,35,52,19,21,11,53,4],[52,25,48,5,31,24,53,2,22,30,42,26,44,29,34,39,17,39,1,18,6,6,45,54,42,38,4,32,41,41,37,28],[8,48,8,56,20,28,0,38,26,24,35,50,22,7,22,17,54,51,35,43,41,23,56,40,4,21,48,30,56,14,30,8],[8,46,38,17,47,36,40,14,44,41,19,4,55,44,22,12,40]]⟩
private def prm_2 : Ell3Prime := ⟨131,111,107,150,107,16,2,[[32,62,59,27,22,1,12,21,1,1,11,63,35,17,65,13,52,37,48,6,41,39,60,21,58,6,2,36,43,27,62,14],[3,40,33,10,18,41,25,58,54,62,11,35,15,43,32,21,61,29,10,64,53,5,48,45,22,57,21,48,38,21,63,16],[13,64,21,8,58,28,37,4,55,64,41,59,35,55,53,34,0,65,40,47,37,32,46,6,45,62,11,7,16,14,57,26],[30,16,20,27,6,13,3,23,7,9,15,16,37,36,49,57,15,55,32,28,62,1,2,45,31,29,65,54,64,50,65,56],[3,4,11]]⟩
private def prm_3 : Ell3Prime := ⟨137,55,56,150,33,74,3,[[59,48,41,14,46,51,5,28,7,2,28,38,65,37,62,3,10,54,24,39,43,34,56,7,33,43,29,20,11,21,22,20],[34,63,33,50,50,37,30,12,23,35,62,31,25,23,7,17,20,43,56,29,23,29,36,57,60,3,16,19,29,55,20,23],[25,3,50,63,43,51,61,24,68,67,16,64,47,40,48,33,68,62,52,7,34,9,40,45,51,64,47,36,9,56,59,60],[42,9,67,11,32,24,24,16,38,29,22,54,13,26,64,40,27,16,18,25,29,51,57,65,28,6,68,60,36,26,60,54],[32,36,54,41,8,1,1,15,0]]⟩
private def prm_4 : Ell3Prime := ⟨149,142,116,165,78,2,2,[[50,40,40,63,30,73,27,74,42,22,30,25,11,47,26,31,68,69,52,42,3,27,39,65,8,17,68,35,72,46,58,28],[25,71,12,70,8,44,28,3,8,43,30,59,71,6,34,40,74,13,65,14,2,48,56,57,50,1,3,50,22,23,73,61],[67,38,59,18,24,45,1,3,71,46,53,28,65,41,2,4,28,38,73,74,19,8,54,18,41,24,5,2,23,50,74,15],[37,9,62,46,64,57,37,65,14,41,25,68,52,67,44,45,67,20,10,45,41,59,45,21,51,73,27,30,18,67,46,36],[35,2,63,12,39,30,71,30,29,64,59,26,33,16,57,35,18,26,40,63,63]]⟩
private def prm_5 : Ell3Prime := ⟨173,34,81,186,32,78,2,[[9,17,26,27,40,38,39,74,0,50,27,70,52,58,35,81,10,6,41,11,7,56,34,48,4,11,38,21,29,5,82,85],[78,34,34,66,46,28,46,51,77,37,13,80,61,4,5,64,70,15,64,69,50,58,31,72,44,15,34,50,52,55,77,6],[24,17,28,15,41,81,47,77,59,9,38,39,64,69,18,29,68,15,34,26,2,23,80,63,26,81,23,61,77,6,1,56],[12,42,5,66,9,52,24,3,2,10,84,17,28,27,68,24,50,59,65,61,84,34,26,48,36,55,64,42,84,21,42,39],[57,54,49,32,2,24,32,83,60,45,75,44,61,47,38,1,39,79,76,85,53,43,53,44,60,33,19,62,68,33,2,54],[27,59,25,58,55,18,62,35,85,20,58,23,28]]⟩
private def prm_6 : Ell3Prime := ⟨181,51,58,201,122,180,2,[[72,43,63,64,67,40,47,45,39,35,56,68,81,15,71,34,85,74,78,5,31,39,44,2,85,46,90,22,84,62,60,29],[90,28,3,83,59,17,45,75,24,69,79,39,44,25,3,65,71,15,33,5,50,61,1,33,8,68,64,7,17,68,53,68],[56,67,58,42,22,48,70,26,90,31,38,74,33,17,49,10,24,37,32,90,17,25,22,30,31,74,69,22,34,30,11,13],[16,4,60,84,80,3,4,33,65,81,34,56,30,60,50,5,76,13,35,44,79,38,45,15,45,4,1,2,45,41,81,5],[86,32,70,81,53,18,52,24,45,58,52,36,38,85,47,25,4,87,36,24,57,49,19,44,39,82,13,60,57,24,62,58],[62,30,70,27,34,24,9,43,53,88,26,38,77,62,25,21,73,40,56,55,66]]⟩
private def prm_7 : Ell3Prime := ⟨251,28,93,282,214,232,2,[[120,97,125,63,6,88,47,3,34,89,108,47,20,12,79,25,118,100,107,74,118,116,56,75,28,75,24,47,27,52,12,3],[25,37,38,104,103,34,83,55,63,39,37,22,62,19,24,125,121,89,95,5,51,119,11,66,49,5,48,7,77,11,47,94],[74,25,90,110,13,59,44,73,83,106,4,42,21,74,96,11,90,58,94,121,84,49,55,20,46,35,30,20,112,66,95,116],[105,33,6,24,48,68,33,66,1,90,89,95,53,2,46,11,40,81,72,105,16,29,95,88,19,35,59,27,62,115,55,88],[13,107,92,70,62,98,14,92,89,111,60,23,124,77,86,5,85,105,34,78,52,6,64,17,20,33,58,74,113,85,52,106],[57,15,47,55,24,115,29,124,17,117,32,34,124,99,105,69,37,66,96,24,16,42,113,45,123,34,91,65,81,35,124,78],[104,28,53,93,52,0,9,21,53,85,43,75,25,83,34,71,63,42,68,22,115,3,19,118,122,112,42,125,83,37,69,82],[35,83,121,54,121,56,98,103,105,8,47,103,125,38,109,24,100,90,105,19,83,100,62,33,22,73,8]]⟩
private def prm_8 : Ell3Prime := ⟨263,139,139,276,22,13,5,[[13,4,62,40,93,18,20,107,98,115,62,2,37,120,44,88,102,83,40,131,98,22,13,81,97,48,17,83,16,81,46,7],[3,4,118,117,27,53,131,60,2,129,61,66,21,16,112,78,47,48,29,128,13,4,58,110,80,117,99,17,107,67,91,64],[17,40,113,123,78,47,42,35,97,73,114,129,43,63,78,27,51,78,62,38,113,13,88,62,7,115,58,66,118,44,62,122],[52,3,0,110,9,2,8,74,77,83,49,24,75,110,55,102,31,113,78,69,23,61,116,57,124,73,19,10,36,56,26,32],[33,100,111,83,63,46,3,68,41,118,78,85,28,30,100,74,7,32,77,129,27,43,50,2,14,97,15,121,5,36,63,82],[59,96,31,34,15,115,100,97,103,121,56,26,106,17,0,57,121,4,13,50,82,121,43,34,69,56,84,131,23,13,16,52],[104,108,93,43,107,50,16,58,114,26,8,123,7,1,59,24,15,99,88,114,29,54,128,35,56,89,73,10,85,6,23,96],[119,43,25,69,110,26,88,100,57,23,103,73,63,58,123,52,113,114,40,45,3,22,95,38,22,112,20,62,31,37,0,57],[123,53,125,15,22,37,28]]⟩
private def prm_9 : Ell3Prime := ⟨269,247,139,291,219,168,2,[[3,103,60,10,121,31,56,103,120,110,61,48,127,123,31,15,99,81,11,101,123,64,9,46,117,42,14,127,61,73,99,14],[121,130,94,77,2,80,88,67,115,134,1,48,100,7,44,112,121,46,90,76,59,13,113,26,91,83,66,7,109,25,94,128],[131,90,63,84,94,66,106,113,109,65,43,60,7,38,72,28,21,126,58,122,2,42,1,38,30,59,66,128,20,125,1,2],[50,54,74,127,73,10,10,95,25,38,61,56,13,15,16,87,87,18,80,101,78,22,80,112,86,69,32,74,44,110,35,43],[93,89,19,126,88,1,7,98,120,55,2,129,73,118,66,127,52,15,27,96,38,57,99,123,6,61,90,123,56,80,92,42],[44,73,18,78,122,10,133,94,25,89,35,102,64,132,126,120,40,62,124,54,5,108,122,4,16,52,98,45,33,121,8,118],[122,98,19,124,39,46,22,34,43,10,15,114,101,8,29,83,27,11,98,43,14,41,77,48,73,29,107,101,109,21,111,99],[53,89,113,120,56,71,68,21,123,126,105,10,123,21,83,44,89,79,35,83,16,37,109,92,32,130,31,78,119,44,44,101],[130,17,113,78,125,12,13,18,101,47,25,9,68]]⟩
private def prm_10 : Ell3Prime := ⟨271,31,194,291,263,167,3,[[103,48,122,20,89,107,51,36,35,25,110,125,111,87,38,125,85,10,132,51,56,86,56,61,45,92,31,25,122,79,32,88],[86,9,93,87,57,49,21,17,130,7,14,33,70,113,47,41,132,78,27,84,117,83,43,82,47,94,30,30,21,22,107,94],[66,126,120,74,54,128,129,21,135,85,45,79,107,103,134,119,99,33,73,24,133,126,13,69,98,134,44,15,21,106,68,38],[129,123,77,98,88,113,109,29,74,129,41,89,130,90,124,17,86,114,24,114,107,19,68,21,123,105,116,130,58,113,65,91],[32,48,51,97,36,107,125,3,18,131,62,110,88,48,51,127,124,109,76,33,52,101,107,94,58,10,30,105,20,14,11,1],[89,70,21,52,17,5,121,79,61,47,76,97,23,45,43,121,29,92,104,58,71,47,35,52,65,46,31,96,25,95,58,34],[108,84,60,62,74,77,77,7,90,121,39,2,50,132,40,66,123,62,42,58,19,19,123,109,26,45,86,75,62,50,16,120],[89,109,76,37,58,56,64,52,53,90,56,25,48,118,19,83,97,116,74,42,57,125,51,77,67,14,83,14,92,120,101,76],[31,57,53,100,31,63,57,104,110,92,105,17,133,128,51]]⟩
private def prm_11 : Ell3Prime := ⟨293,52,268,312,113,50,2,[[104,39,110,47,80,52,33,125,84,0,71,142,139,117,78,39,132,61,2,81,15,69,67,118,114,130,3,15,23,79,98,126],[88,36,126,104,47,33,29,113,92,87,52,95,96,101,134,135,59,60,142,61,89,66,128,102,99,57,62,28,78,65,55,138],[116,41,80,79,100,56,17,4,13,120,100,30,52,76,98,55,18,84,47,115,56,64,89,23,146,32,139,64,59,119,114,121],[137,4,25,5,91,99,92,9,138,27,105,51,59,26,75,110,15,50,46,127,143,29,82,88,90,37,0,22,10,4,138,118],[120,81,31,85,6,138,43,137,99,114,29,93,82,12,88,118,5,83,99,145,123,60,26,122,7,59,43,140,22,103,144,106],[87,15,0,109,16,20,26,119,109,85,1,85,94,2,122,114,140,107,23,8,110,6,50,40,28,98,68,135,10,119,39,139],[103,75,27,91,109,79,117,82,125,82,61,92,84,96,127,112,130,136,72,62,32,9,7,59,19,88,145,78,83,21,109,80],[124,61,137,17,126,66,119,21,142,100,12,65,58,103,67,45,143,129,100,65,133,82,52,63,80,146,38,135,11,144,47,140],[139,113,133,41,112,122,41,59,137,127,34,105,79,82,26,14,113,6,25,101,100,39,132,100,8,92,65,96,85,32,1,97],[135,17,113,50,132]]⟩
private def prm_12 : Ell3Prime := ⟨311,303,262,318,294,164,11,[[116,95,58,24,43,6,71,21,103,108,101,85,31,76,62,69,135,109,105,48,4,5,99,47,144,124,84,93,86,52,63,142],[71,2,150,46,32,63,120,60,135,149,122,149,70,145,1,89,71,82,130,42,82,117,102,137,56,24,49,86,19,6,60,85],[47,71,9,109,106,53,32,48,40,16,25,72,149,107,55,40,75,76,82,155,147,112,31,143,133,112,80,100,97,133,103,85],[117,122,20,45,29,109,12,14,132,48,125,73,65,69,70,99,78,138,34,7,58,24,68,152,132,79,98,26,18,118,12,117],[46,42,133,42,116,64,77,13,91,112,119,144,151,114,35,150,47,21,108,60,46,33,107,146,6,85,57,3,108,75,102,21],[40,49,117,98,15,3,6,148,141,86,68,32,122,0,137,113,22,82,99,116,127,133,127,98,72,66,90,48,45,125,111,155],[149,58,128,68,101,123,71,153,64,17,44,81,126,32,18,129,88,124,60,114,140,140,144,33,102,76,133,11,139,36,137,133],[86,122,137,109,67,77,103,80,146,146,65,152,9,115,127,146,139,125,33,22,147,6,138,37,102,109,9,24,143,61,19,135],[152,5,33,77,127,59,93,138,92,126,17,104,152,144,20,56,109,71,83,125,98,87,28,120,87,118,36,143,15,61,84,25],[148,64,145,96,18,56,147,56,54,26,103,13,120,55,3,37,6,120,9,73,19,68,99]]⟩
private def prm_13 : Ell3Prime := ⟨317,281,248,336,166,267,2,[[42,119,67,22,52,142,42,19,150,104,133,83,66,28,81,123,50,92,131,20,129,58,94,90,86,103,74,16,77,120,148,109],[149,133,24,104,94,61,42,109,26,55,70,15,124,26,58,118,8,92,120,116,33,154,11,157,43,3,11,132,60,152,42,30],[103,123,88,122,99,124,77,90,36,46,79,8,111,51,111,19,30,44,133,8,25,35,1,54,55,90,135,134,22,57,135,34],[153,53,120,30,0,28,141,136,87,119,56,104,75,23,3,95,2,46,122,33,112,71,116,12,84,91,7,6,49,35,16,131],[111,18,14,46,82,135,39,50,52,129,107,59,149,61,76,110,94,88,86,86,116,31,33,60,105,157,20,30,93,24,151,8],[129,153,125,111,16,112,50,84,13,107,39,39,131,9,155,12,29,52,147,2,24,149,60,13,37,72,105,56,55,81,88,157],[92,38,143,102,1,58,46,107,145,89,84,36,105,90,80,96,85,78,106,119,56,62,21,144,117,42,125,77,77,115,99,37],[127,133,64,37,2,18,83,62,26,121,151,22,18,123,120,20,115,20,151,87,105,63,155,120,130,82,58,92,30,148,125,0],[97,137,54,94,4,98,121,117,10,84,107,19,88,123,51,122,35,104,15,119,18,35,110,0,21,11,124,130,65,40,145,31],[19,120,157,125,86,39,2,11,122,24,41,88,88,60,30,141,65,45,43,22,124,138,129,42,17,149,138,47,56]]⟩
private def prm_14 : Ell3Prime := ⟨331,125,111,357,135,275,2,[[80,102,71,73,41,27,49,98,31,17,95,13,148,65,77,46,120,23,120,121,130,9,83,143,58,126,49,75,71,68,90,19],[40,28,142,52,151,104,22,129,107,41,3,50,99,114,16,128,113,129,153,123,29,93,76,128,19,117,35,8,67,71,16,110],[48,93,85,162,48,87,4,76,58,38,156,125,134,80,122,97,64,53,118,95,137,39,102,165,88,156,24,35,99,5,10,157],[98,162,154,55,134,52,96,156,63,86,27,143,112,106,4,55,49,140,35,50,15,71,24,143,46,117,123,24,117,133,35,65],[48,59,119,9,127,124,37,56,145,13,9,48,90,130,159,152,57,133,94,39,66,57,117,4,51,107,156,134,119,33,123,97],[78,90,91,30,69,26,154,162,31,72,12,33,9,84,103,25,131,7,58,61,144,82,114,13,5,150,71,79,24,43,147,12],[78,97,66,81,46,138,25,151,4,143,105,78,83,132,76,82,89,84,34,56,67,89,133,72,45,132,77,74,27,144,88,16],[119,55,116,15,7,128,1,131,141,131,69,58,27,145,95,135,132,89,101,129,19,108,17,122,5,20,28,14,36,64,1,131],[89,7,18,98,133,144,70,158,69,96,100,78,71,112,110,6,7,68,82,165,96,133,29,152,84,54,88,32,96,112,41,11],[109,162,114,60,88,20,21,92,43,120,10,49,165,12,35,133,47,40,159,98,119,51,97,62,60,142,149,142,56,59,113,155],[66,5,157,138,161,40,55,114,61,110,115]]⟩
private def prm_15 : Ell3Prime := ⟨367,219,287,399,365,93,3,[[108,39,167,139,129,22,57,121,57,61,62,69,152,78,15,17,104,118,55,60,56,128,83,135,83,44,91,78,179,49,131,177],[157,163,58,149,12,147,69,85,43,4,143,146,23,101,30,8,46,95,53,27,118,5,92,118,34,84,6,63,137,135,8,25],[153,68,14,26,52,94,62,86,83,79,48,112,131,5,86,92,106,122,120,118,168,66,123,19,58,17,95,114,175,27,61,128],[113,65,30,8,183,114,123,25,68,37,156,87,85,56,72,14,10,50,137,80,72,1,52,73,162,151,136,27,50,143,119,167],[62,130,133,49,149,42,159,40,105,54,20,104,157,72,12,142,103,91,45,81,22,112,132,84,178,23,70,9,11,28,162,136],[158,41,167,102,93,177,89,90,2,16,23,151,21,120,99,114,108,20,141,123,21,52,1,125,99,148,23,51,158,12,14,108],[86,27,75,157,91,183,68,135,149,25,133,167,129,93,96,49,6,157,180,25,104,97,183,40,35,51,86,71,85,8,151,110],[89,141,80,21,9,62,31,24,15,115,159,90,158,149,56,20,111,38,69,147,99,58,150,165,141,23,124,80,166,173,182,42],[20,80,130,81,118,131,144,16,89,158,86,118,45,170,77,83,74,45,78,70,86,88,11,136,41,158,166,135,183,59,28,127],[161,112,87,156,65,104,85,113,112,140,155,23,180,20,16,103,89,98,168,181,81,36,77,49,87,144,174,87,99,43,69,163],[45,96,124,183,175,14,73,78,81,95,148,141,90,136,98,21,75,156,158,126,43,151,145,113,168,74,130,130,160,34,183,9],[168,57,43,76,95,20,44,15,2,15,109,9,160,93,165]]⟩
private def prm_16 : Ell3Prime := ⟨373,145,53,372,38,3,2,[[35,5,152,88,18,114,164,183,52,44,57,51,110,8,152,4,16,47,17,84,42,10,127,50,5,186,85,56,153,15,44,106],[180,160,79,107,110,11,3,37,140,57,6,82,156,166,43,153,81,15,117,91,150,153,40,70,79,144,159,92,55,184,12,0],[63,37,7,176,105,16,128,40,144,47,141,118,7,3,103,46,77,100,9,101,112,160,54,12,96,36,175,112,157,98,179,118],[56,107,157,119,64,120,57,32,87,3,114,67,85,103,10,180,156,109,109,149,178,161,128,29,104,46,136,166,166,165,106,78],[87,61,153,127,81,21,86,15,135,164,105,115,10,87,49,45,110,184,109,18,129,123,57,140,53,50,91,61,94,124,121,169],[146,141,160,48,119,71,91,105,91,92,100,131,43,46,8,83,154,14,160,152,131,147,140,157,41,128,20,133,162,53,76,2],[50,123,172,19,153,50,112,97,124,65,99,36,166,145,13,157,167,15,95,19,10,57,132,80,106,110,130,145,154,58,2,146],[148,27,117,90,67,94,57,7,177,141,138,13,48,133,119,85,28,107,65,14,144,177,151,124,40,92,56,64,124,169,142,162],[154,74,3,90,90,75,114,111,114,86,52,180,24,177,39,45,66,120,137,76,81,166,173,168,20,76,83,79,140,135,72,147],[60,83,38,5,153,159,124,126,149,49,27,19,143,61,165,162,95,13,88,49,129,158,35,21,179,42,144,41,61,175,90,165],[100,128,145,174,74,165,14,62,92,11,108,93,45,2,72,149,33,151,81,175,19,109,124,93,119,100,166,86,5,186,154,4],[141,33,145,58,148,152,14,16,68,94,22,146,94,137,1,163,180,181,122,16,186]]⟩
private def prm_17 : Ell3Prime := ⟨443,442,39,438,166,68,2,[[79,79,166,90,80,196,99,91,10,164,27,159,176,4,221,215,183,135,184,5,166,94,130,1,97,197,127,33,16,152,187,134],[128,125,78,206,12,215,78,20,156,100,151,133,218,95,127,215,64,83,90,25,44,159,104,5,182,1,172,129,65,27,156,182],[13,207,55,177,164,163,199,115,169,175,217,155,66,36,125,205,179,22,26,155,208,9,95,124,48,97,119,94,157,54,188,185],[4,56,212,32,201,183,74,15,121,0,95,74,68,112,124,6,145,187,43,167,200,166,75,150,138,113,206,213,61,132,12,13],[46,183,12,190,9,88,174,62,203,116,68,97,20,54,174,137,67,134,206,170,180,81,38,27,152,67,185,46,93,77,44,198],[46,80,72,215,72,181,68,174,57,68,21,177,76,22,41,197,9,8,171,11,156,201,9,18,142,218,197,91,176,22,33,102],[55,182,108,73,53,50,204,209,179,99,76,184,85,177,153,139,71,54,40,69,122,183,218,59,191,154,99,39,124,84,184,156],[102,52,127,17,216,29,143,214,197,44,58,47,99,57,112,178,84,110,139,75,116,25,124,195,208,91,144,86,13,80,38,120],[108,69,29,195,148,47,152,124,20,215,30,47,45,147,38,180,112,82,131,2,2,131,80,103,171,12,181,61,98,40,206,17],[61,186,34,201,70,66,125,192,141,173,50,87,128,2,58,11,5,194,138,108,211,2,86,31,95,101,143,61,102,72,3,181],[26,77,158,106,182,194,94,35,14,1,97,94,125,50,4,131,21,96,158,60,114,19,143,167,3,148,23,112,126,199,58,154],[145,91,187,163,50,190,47,215,173,24,38,161,32,6,164,174,105,5,7,127,27,63,214,36,112,93,110,102,150,162,115,218],[40,45,43,150,217,178,90,40,35,159,221,92,208,169,190,29,168,204,209,124,11,85,208,72,77,14,6,77,109,104,201,122],[196,169,69,187,191,166,145,130,217,84,4,141,171,36,112,192,202,115,36,117,108,139,189,181,159,130,79]]⟩
private def prm_18 : Ell3Prime := ⟨491,92,18,516,195,417,2,[[6,137,206,199,30,75,157,111,61,87,227,57,229,227,90,53,26,75,220,89,23,30,198,172,26,176,185,100,188,67,143,234],[96,125,75,30,229,89,150,122,108,176,28,216,88,135,161,205,207,62,180,204,154,118,79,224,14,129,223,204,109,47,111,10],[73,142,115,67,169,133,105,201,146,147,183,148,110,71,74,188,42,61,139,45,150,105,55,27,217,35,245,79,109,120,71,3],[155,4,220,108,236,126,114,127,159,14,42,97,108,180,106,114,43,167,28,59,138,167,195,170,230,101,55,6,87,46,182,48],[183,201,228,118,216,31,98,72,143,231,43,112,193,120,222,129,217,33,108,23,78,166,230,162,189,107,240,48,242,187,193,112],[139,204,93,211,118,106,58,94,103,214,0,177,116,213,123,5,206,173,241,216,156,210,223,54,37,142,1,87,14,159,176,2],[243,193,125,74,91,227,159,41,218,157,19,183,121,152,168,221,200,212,129,20,124,20,10,125,69,127,74,59,137,230,199,90],[129,226,123,7,115,64,24,22,232,50,121,24,214,233,237,207,161,43,140,125,228,107,108,14,174,46,95,223,54,153,147,151],[132,120,209,217,176,167,229,225,190,126,39,81,74,11,10,186,104,119,51,162,174,44,60,204,40,81,77,219,157,60,50,244],[38,183,221,201,191,169,7,87,119,245,130,232,8,22,169,228,91,215,113,118,202,161,179,3,45,206,135,241,216,16,175,84],[71,6,65,200,23,143,102,85,221,43,124,21,5,130,209,28,105,190,62,109,11,10,131,108,94,107,79,232,244,88,121,130],[191,95,218,58,17,133,102,5,37,25,218,19,95,64,76,124,6,150,51,10,110,40,24,220,188,242,24,95,231,243,192,78],[188,99,211,169,165,65,230,36,107,138,208,67,152,177,121,189,33,165,61,232,17,22,48,55,21,181,35,171,97,119,177,189],[212,19,86,100,218,48,111,217,155,160,192,12,44,133,143,189,82,161,81,228,76,33,37,198,124,32,159,229,164,34,104,154],[5,242,22,78,30,55,38,207,122,57,174,103,171,58,155,97,49,128,178,96,227,75,196,94,52,138,198,69,185,150,172,207],[178,172,91,35,133,221,198,122,130,241,82]]⟩
private def prm_19 : Ell3Prime := ⟨499,144,160,528,479,393,2,[[99,166,122,46,40,158,22,158,244,119,179,9,98,82,139,80,155,6,195,7,110,44,2,121,164,184,229,219,14,198,95,231],[166,19,233,29,64,79,249,15,46,69,122,55,35,54,223,161,171,27,249,37,51,116,31,205,128,233,8,97,1,233,193,36],[8,120,57,197,212,145,148,136,150,143,178,109,201,89,235,190,132,94,180,112,190,168,171,6,131,42,60,37,217,78,107,54],[206,34,238,210,175,157,102,221,112,57,240,72,213,39,204,78,8,79,163,43,54,66,114,65,192,27,1,2,220,239,15,161],[231,45,99,34,145,109,141,167,168,130,86,207,139,108,208,101,49,68,157,88,60,82,145,36,192,201,97,15,197,184,129,174],[70,84,93,179,60,182,152,51,84,191,84,103,98,240,131,32,16,150,233,99,140,20,84,243,241,243,216,164,7,132,99,191],[37,107,174,55,227,165,26,55,10,81,180,56,150,106,89,229,169,77,100,19,107,47,114,148,89,135,205,42,22,200,93,248],[120,24,125,192,18,238,132,87,244,232,50,30,218,129,17,111,196,230,231,156,5,60,102,101,230,71,150,215,157,203,47,90],[37,43,53,244,233,55,65,114,85,247,52,196,161,33,25,34,222,22,74,177,197,48,168,125,51,194,169,142,151,36,97,241],[132,195,88,109,7,142,222,78,226,228,145,69,211,172,138,3,17,147,241,156,136,0,33,229,58,56,137,98,74,1,73,1],[0,111,71,8,113,161,179,241,57,28,185,28,42,149,15,47,240,82,28,234,231,189,146,248,170,47,123,222,114,79,93,212],[163,101,2,188,213,245,63,54,40,70,197,200,115,171,169,81,18,0,183,174,131,182,121,193,68,84,199,222,126,218,153,91],[12,157,145,16,150,11,48,242,38,31,103,6,154,117,101,35,227,21,18,171,139,241,150,246,233,47,89,249,112,141,200,162],[115,194,130,33,96,83,142,26,169,38,127,71,76,149,81,155,248,103,51,16,114,215,111,84,47,24,37,133,4,226,104,42],[156,131,86,141,131,134,139,122,17,35,58,206,182,131,145,117,36,37,165,52,174,144,176,110,87,91,185,111,152,68,208,106],[229,221,112,178,61,237,93,241,85,240,247,196,137,125,248,176,20,35,23]]⟩
private def prm_20 : Ell3Prime := ⟨503,367,116,519,446,69,5,[[119,22,97,206,156,8,108,221,231,135,17,240,121,129,104,175,87,2,235,199,236,163,229,157,144,210,64,184,211,21,54,146],[80,224,175,232,249,62,214,217,159,33,133,219,242,171,187,233,131,21,90,9,205,243,65,165,171,222,167,152,60,147,101,184],[142,158,70,193,235,210,125,152,32,74,114,219,61,4,53,106,69,85,98,226,177,223,104,234,249,83,157,186,227,39,146,106],[68,91,63,35,96,56,87,232,121,139,88,49,149,44,238,133,214,159,194,236,10,19,235,244,223,141,101,211,81,113,193,144],[31,217,196,175,185,218,42,181,206,220,124,250,225,168,115,221,225,31,200,132,225,105,123,75,234,164,49,159,130,84,231,251],[168,218,136,50,9,177,52,15,211,183,246,49,67,8,243,204,33,241,245,7,222,185,135,168,40,29,160,82,76,43,185,117],[151,79,229,214,69,17,74,109,236,90,168,139,171,192,227,150,206,218,31,198,211,126,197,173,5,218,51,225,237,167,140,30],[167,49,203,69,226,81,31,187,74,221,152,40,64,69,6,208,46,64,130,75,80,231,208,97,129,251,250,11,90,46,193,220],[201,27,18,176,47,70,122,221,234,56,222,122,165,18,46,17,198,224,142,155,209,43,58,189,29,237,189,236,172,247,33,229],[9,72,215,116,206,88,222,198,17,128,223,132,5,219,11,237,209,17,150,209,159,5,193,20,135,7,158,63,112,94,191,101],[93,117,7,69,85,8,114,218,120,106,245,102,58,145,180,116,55,231,175,173,13,27,222,219,110,52,110,137,214,161,133,208],[144,214,123,66,163,166,224,172,244,55,219,172,23,89,68,78,151,136,222,7,177,152,106,224,75,79,146,249,116,40,169,192],[108,219,19,121,183,174,157,123,164,44,103,230,58,127,160,10,66,23,171,213,38,182,178,41,243,113,229,3,118,159,92,81],[208,235,192,71,105,25,95,209,243,21,242,125,235,202,17,143,196,25,77,104,79,240,197,196,119,40,241,154,196,189,69,56],[13,169,176,116,173,11,53,26,143,60,56,21,235,164,218,214,144,123,161,81,170,177,153,58,113,201,53,20,65,122,203,75],[159,5,99,237,150,104,34,180,36,239,146,10,28,150,117,52,46,131,245,67,198,216,111]]⟩
private def prm_21 : Ell3Prime := ⟨509,256,450,534,502,37,2,[[30,170,156,246,198,112,29,46,90,103,146,4,92,144,43,141,45,113,250,108,105,210,98,118,25,61,115,213,128,14,3,2],[118,68,130,15,29,2,173,23,144,67,205,157,144,220,104,235,212,13,239,120,89,141,135,222,6,170,74,96,236,208,160,119],[193,25,71,55,233,39,203,74,20,133,102,116,60,114,116,53,229,236,181,115,9,175,217,94,39,180,144,120,39,245,90,128],[237,174,36,203,215,125,60,208,33,32,51,245,46,244,33,58,251,97,108,37,67,43,14,225,228,88,168,76,60,21,83,113],[135,25,80,71,137,195,63,5,122,89,235,141,53,51,197,249,181,16,86,86,48,174,179,78,74,13,19,44,103,162,45,172],[140,59,166,124,91,48,130,10,161,142,112,97,109,219,212,178,56,36,55,30,143,35,95,226,166,34,200,72,44,95,110,89],[245,38,198,107,48,127,107,244,24,32,215,32,189,224,115,215,220,70,1,13,209,211,92,52,86,160,149,3,115,5,15,243],[245,97,152,33,185,131,160,55,92,164,36,30,86,176,14,160,147,34,14,165,147,154,229,233,155,13,213,138,15,208,184,198],[28,64,69,187,150,17,51,174,55,92,89,57,43,101,122,57,47,16,30,153,76,147,222,196,119,77,163,60,12,164,74,64],[188,20,53,41,196,11,50,33,65,22,150,114,221,94,78,20,126,189,252,78,252,130,238,198,192,243,177,107,84,164,165,121],[106,230,237,207,235,79,126,135,228,154,0,154,153,88,112,11,68,157,12,178,203,135,47,24,243,208,162,223,230,79,138,66],[39,129,21,141,116,243,167,183,229,243,11,11,148,113,139,120,233,3,19,34,111,48,165,144,108,117,43,85,28,95,181,1],[231,152,128,113,241,134,149,234,71,179,46,195,12,252,9,92,199,37,58,233,252,92,91,152,59,78,142,153,229,248,76,156],[164,251,197,63,25,162,209,32,130,128,20,249,242,253,3,13,227,132,13,7,246,254,243,142,162,146,154,54,180,118,117,196],[91,226,131,170,74,125,118,95,144,165,197,46,150,73,34,53,171,63,51,150,49,141,54,186,204,132,64,24,218,222,121,254],[57,76,91,134,219,180,222,173,99,241,195,201,181,250,19,71,141,147,196,81,161,19,37,15,178,107,112,84,74]]⟩
def prms_cert : List Ell3Prime := [prm_0,prm_1,prm_2,prm_3,prm_4,prm_5,prm_6,prm_7,prm_8,prm_9,prm_10,prm_11,prm_12,prm_13,prm_14,prm_15,prm_16,prm_17,prm_18,prm_19,prm_20,prm_21]
def xP_cert : List (List ℕ) := [[14,71,49,42,48,28,165,52,108,72,205,230,309,286,134,348,177,39,453,335,204,152],[12,40,63,42,78,153,162,121,214,159,133,161,43,217,160,41,153,310,484,333,302,423],[35,21,36,110,140,27,151,152,140,40,190,281,25,303,172,347,241,360,401,71,126,40],[100,0,10,60,31,63,96,241,43,132,218,130,200,3,311,84,37,322,450,121,290,324],[37,95,59,24,134,148,162,55,192,145,109,83,133,61,233,309,201,156,132,173,304,293],[6,49,66,48,22,31,162,76,64,30,8,54,238,288,103,135,172,76,276,243,290,218],[60,26,53,34,31,94,56,169,113,225,233,143,193,205,166,122,222,41,374,238,408,161],[32,24,81,33,125,81,26,116,197,95,142,209,225,286,34,348,269,322,424,327,147,409],[87,17,32,43,102,46,6,48,64,176,176,225,43,113,71,107,325,27,425,324,396,87],[56,36,63,16,78,31,149,72,182,134,16,225,290,177,219,284,59,216,441,333,147,110],[95,89,94,134,14,29,179,246,60,171,228,6,26,276,299,273,27,376,51,85,97,217],[75,10,58,33,1,168,163,151,73,218,153,66,25,122,294,207,52,436,482,424,501,8],[2,12,36,24,121,81,56,135,44,125,216,218,148,313,142,141,132,72,94,197,97,405],[74,90,69,109,68,36,46,93,251,36,209,205,200,306,0,363,220,354,238,325,377,352],[67,59,10,41,12,162,26,107,202,248,134,262,169,153,92,184,234,427,105,190,301,497],[32,107,59,91,146,78,6,58,112,43,118,156,238,175,273,291,70,331,211,463,377,193],[5,69,57,122,1,98,57,58,16,151,21,227,200,145,183,332,314,287,191,25,49,137],[12,107,39,54,39,8,48,183,112,90,142,218,24,77,123,216,288,206,321,70,300,409],[14,111,24,103,9,162,63,150,74,86,57,6,228,192,99,330,170,366,423,432,15,22],[35,38,128,26,28,36,102,236,65,208,88,60,217,185,150,269,175,215,477,281,289,152],[77,39,111,51,9,3,26,45,130,213,77,242,236,15,170,338,306,442,269,13,279,87],[12,43,9,47,134,77,60,97,251,175,59,149,5,184,60,103,14,294,279,475,476,66]]
def yP_cert : List (List ℕ) := [[83,75,29,75,75,144,24,200,188,109,139,119,68,172,37,207,14,423,436,452,332,435],[15,91,115,75,2,140,70,216,135,227,164,278,149,275,78,4,50,357,133,149,492,32],[53,34,113,73,116,152,44,20,235,154,213,92,124,176,9,130,107,270,326,363,310,144],[83,98,120,108,28,167,165,161,66,181,86,31,247,22,269,199,11,285,22,472,288,274],[8,8,48,33,71,53,111,185,159,254,90,115,64,165,131,331,65,350,216,259,209,498],[0,39,21,20,39,85,70,230,246,99,236,128,184,19,156,327,330,377,174,343,288,149],[40,52,126,104,28,1,8,117,113,180,90,118,253,90,177,136,2,100,24,17,260,450],[35,110,65,63,67,15,91,235,213,267,51,157,189,145,142,207,196,285,336,241,132,431],[60,39,3,106,112,5,134,130,17,229,29,61,162,271,76,87,208,410,160,113,445,415],[94,82,115,10,2,88,132,168,43,7,85,61,166,52,257,183,281,191,32,149,371,33],[100,92,74,136,26,168,55,189,107,167,58,260,84,299,282,322,56,112,287,168,412,349],[36,11,110,63,40,88,27,234,190,107,10,213,124,7,21,49,223,108,400,330,216,419],[49,40,18,104,76,158,173,92,21,110,245,148,265,149,159,72,292,274,71,334,91,417],[19,48,28,111,24,46,3,185,201,2,209,96,247,274,251,358,219,187,254,338,79,470],[12,32,120,102,11,25,91,156,8,32,125,252,225,157,99,99,235,141,14,99,284,362],[35,109,83,101,40,18,47,48,232,221,68,22,127,305,68,156,128,349,471,117,79,471],[81,28,57,69,40,5,113,203,102,123,185,17,247,229,13,90,229,426,2,315,21,89],[15,4,58,36,146,0,71,45,232,203,220,145,167,266,307,332,60,290,6,351,5,431],[20,12,73,121,22,25,113,187,114,1,177,33,244,225,55,148,100,279,274,248,328,98],[50,53,3,29,72,127,177,126,40,242,173,215,235,72,214,170,83,384,150,194,431,435],[14,111,57,29,127,27,90,19,111,41,103,193,9,123,12,209,285,79,480,417,189,415],[15,87,130,120,71,69,17,33,201,120,241,233,6,37,67,25,152,125,287,388,438,71]]
def mat_cert : List (List ℕ) := [[1,1,1,2,0,0,1,0,2,2,0,0,2,0,2,0,2,1,2,2,1,1],[1,0,0,2,0,1,1,1,2,0,0,0,0,2,2,2,2,1,2,0,0,1],[1,0,2,1,2,0,1,1,1,0,2,2,1,2,1,1,0,1,0,1,2,1],[1,1,1,2,1,1,2,1,0,2,0,1,2,1,2,0,2,2,0,2,0,1],[0,1,0,2,1,2,2,1,0,1,0,1,0,1,2,0,1,1,2,1,1,1],[1,0,1,0,2,2,0,1,1,1,2,0,2,1,2,1,1,0,2,2,1,0],[1,2,1,1,1,2,0,1,0,2,2,2,0,0,1,0,2,2,0,1,2,2],[1,1,0,2,0,2,2,1,2,2,2,1,2,1,2,1,2,0,1,0,0,0],[1,1,0,0,2,0,0,1,0,1,0,1,1,0,2,0,2,0,1,2,2,0],[1,0,1,2,2,2,2,2,0,2,2,2,0,0,0,2,0,1,2,2,0,0],[0,0,1,0,0,1,0,2,0,2,1,2,2,0,1,0,1,1,1,2,0,1],[1,0,0,2,1,1,1,2,1,1,2,1,2,1,1,2,1,1,1,1,1,0],[1,0,1,2,2,2,1,0,0,0,0,1,0,2,0,1,2,0,0,1,0,2],[1,1,1,1,2,0,1,2,1,0,1,2,0,0,1,0,2,0,1,2,2,2],[0,0,1,0,0,1,0,2,1,0,2,1,0,1,1,0,1,1,2,2,2,0],[1,1,2,2,2,0,2,1,0,2,0,2,2,0,0,0,2,0,1,2,0,1],[0,1,0,1,0,0,0,2,1,2,2,0,2,2,0,0,2,0,0,1,0,2],[1,2,2,0,0,1,2,0,2,2,1,0,1,1,1,2,1,0,1,1,0,0],[0,1,2,1,2,0,0,1,1,1,2,0,2,1,1,0,2,1,0,2,0,0],[1,1,0,2,0,2,0,1,2,1,0,0,0,2,0,0,2,0,2,1,2,1],[0,0,1,0,1,0,1,2,2,1,1,1,2,2,1,2,0,0,0,2,0,2],[1,0,0,0,2,1,1,1,0,2,2,1,1,1,2,0,0,1,0,1,0,0]]
def inv_cert : List (List ℕ) := [[1,0,0,1,1,0,0,2,0,1,2,1,2,1,2,0,2,1,2,1,0,1],[2,0,2,1,2,1,0,2,0,2,2,1,0,1,1,0,0,1,1,2,0,2],[1,0,1,1,2,0,2,2,1,2,1,0,2,0,2,0,2,0,1,0,2,2],[0,0,2,0,2,1,1,1,1,0,0,2,0,1,0,1,0,0,1,2,0,1],[2,2,0,2,2,0,2,2,2,2,2,0,1,1,2,2,2,0,0,0,0,2],[1,1,2,0,0,1,0,1,1,0,2,0,1,2,1,2,1,0,0,0,2,1],[0,2,1,0,1,2,1,1,1,2,0,2,1,2,1,1,1,1,1,0,0,2],[1,1,0,1,2,2,1,0,2,2,2,1,0,2,2,2,2,0,2,1,0,0],[1,2,2,0,0,0,2,1,1,2,1,2,1,0,2,0,2,1,2,0,0,2],[1,0,1,1,1,0,0,1,1,0,2,2,2,1,2,1,2,0,1,1,1,1],[2,1,0,0,1,1,1,2,0,1,1,0,2,2,0,0,1,2,0,0,0,1],[1,1,0,0,1,0,2,1,2,0,1,1,2,0,2,2,2,0,2,0,0,0],[1,1,0,2,2,0,0,2,0,0,2,0,0,1,2,0,2,0,0,2,2,1],[2,0,1,1,0,1,1,2,2,0,0,1,1,1,1,0,2,2,0,2,1,2],[1,2,2,2,0,0,1,1,1,1,2,1,1,0,1,0,0,1,1,1,0,1],[1,2,0,0,0,2,0,1,2,1,2,1,0,2,0,0,2,2,2,0,0,2],[0,0,0,0,0,1,2,0,2,0,2,2,1,2,0,1,0,1,0,2,1,1],[0,2,2,1,0,0,2,1,1,2,2,1,1,0,2,0,2,1,0,0,0,2],[1,0,0,0,2,0,0,0,0,0,0,0,2,0,0,2,0,2,2,0,0,1],[0,1,1,2,1,1,0,2,2,2,0,2,0,1,0,2,0,2,2,1,1,1],[0,0,1,1,2,2,2,0,0,0,0,2,1,0,0,0,1,1,2,0,2,2],[0,2,0,1,0,1,0,1,1,2,2,1,2,0,1,1,2,1,1,0,0,1]]
private def chkE3 (j : ℕ) (e : Ell3Prime) : Bool :=
  checkEll3Prime 22 e (xP_cert.map fun r => r.getD j 0) (yP_cert.map fun r => r.getD j 0) (mat_cert.getD j [])
private def chkM (p a b j : ℕ) : Bool :=
  chkAllM p 2 && (famAtM p 2).1 == a && (famAtM p 2).2.1 == b &&
  (List.finRange 22).all (fun i =>
    ((famAtM p 2).2.2 i).1 == (xP_cert.getD i.val []).getD j 0 &&
    ((famAtM p 2).2.2 i).2 == (yP_cert.getD i.val []).getD j 0)
private lemma mp (p a b j : ℕ) (hp5 : 5 ≤ p) (hp2048 : p < 2048)
    (hp2 : 2 ≤ p) (hk : p < 23 * 23) (hnd : noDivAux p 23 = true)
    (hdvd : p ∣ M_cert) (hm : chkM p a b j = true) (k : ℕ) :
    pInt p (familyAB (tSeq k)).1 ∧ pInt p (familyAB (tSeq k)).2 ∧
    redMod p (familyAB (tSeq k)).1 = (a : ZMod p) ∧
    redMod p (familyAB (tSeq k)).2 = (b : ZMod p) ∧
    ∀ i : Fin 22, pInt p ((familyAt (tSeq k)).2.2 i).1 ∧
      redMod p ((familyAt (tSeq k)).2.2 i).1 = ((xP_cert.getD i.val []).getD j 0 : ZMod p) ∧
      redMod p ((familyAt (tSeq k)).2.2 i).2 = ((yP_cert.getD i.val []).getD j 0 : ZMod p) := by
  have : Fact p.Prime := ⟨prime_of_noDiv hp2 hk hnd⟩
  dsimp only [chkM] at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨hval, hA⟩, hB⟩, hpts⟩
  have hg := famAtG hp5 hp2048 hval (goodAt_tSeq hdvd k)
  refine ⟨hg.1.1, hg.2.1.1, hg.1.2.trans (by rw [hA]), hg.2.1.2.trans (by rw [hB]), fun i => ?_⟩
  have hi := List.all_eq_true.mp hpts i (List.mem_finRange _)
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  exact ⟨(hg.2.2.1 i).1.1, (hg.2.2.1 i).1.2.trans (by rw [hi.1]), (hg.2.2.1 i).2.2.trans (by rw [hi.2])⟩
private lemma cert_q_prime : Nat.Prime 71 := prime_of_noDiv (k := 23) (by decide) (by decide) (by decide)
private lemma cert_q_dvd : 71 ∣ M_cert := by decide
set_option maxRecDepth 4096 in
private lemma cert_q_valid :
    chkAllM 71 2 = true ∧ (famAtM 71 2).1 = 66 ∧ (famAtM 71 2).2.1 = 45 := by
  decide
private lemma cert_q_no3 :
    (4 * 66 ^ 3 + 27 * 45 ^ 2) % 71 ≠ 0 ∧
    (List.range 71).all (fun r =>
      ((3 * r ^ 4 + 6 * 66 * r ^ 2 + 12 * 45 * r + 71 * 66 ^ 2 - 66 ^ 2) % 71) != 0) = true := by
  decide
private lemma cert_ell3_0 : chkE3 0 prm_0 = true := by decide
private lemma cert_ell3_1 : chkE3 1 prm_1 = true := by decide
private lemma cert_ell3_2 : chkE3 2 prm_2 = true := by decide
private lemma cert_ell3_3 : chkE3 3 prm_3 = true := by decide
private lemma cert_ell3_4 : chkE3 4 prm_4 = true := by decide
private lemma cert_ell3_5 : chkE3 5 prm_5 = true := by decide
private lemma cert_ell3_6 : chkE3 6 prm_6 = true := by decide
private lemma cert_ell3_7 : chkE3 7 prm_7 = true := by decide
private lemma cert_ell3_8 : chkE3 8 prm_8 = true := by decide
private lemma cert_ell3_9 : chkE3 9 prm_9 = true := by decide
private lemma cert_ell3_10 : chkE3 10 prm_10 = true := by decide
private lemma cert_ell3_11 : chkE3 11 prm_11 = true := by decide
private lemma cert_ell3_12 : chkE3 12 prm_12 = true := by decide
private lemma cert_ell3_13 : chkE3 13 prm_13 = true := by decide
private lemma cert_ell3_14 : chkE3 14 prm_14 = true := by decide
private lemma cert_ell3_15 : chkE3 15 prm_15 = true := by decide
private lemma cert_ell3_16 : chkE3 16 prm_16 = true := by decide
private lemma cert_ell3_17 : chkE3 17 prm_17 = true := by decide
private lemma cert_ell3_18 : chkE3 18 prm_18 = true := by decide
private lemma cert_ell3_19 : chkE3 19 prm_19 = true := by decide
private lemma cert_ell3_20 : chkE3 20 prm_20 = true := by decide
private lemma cert_ell3_21 : chkE3 21 prm_21 = true := by decide
private lemma cert_ell3_ok : ∀ j : Fin 22,
    checkEll3Prime 22 (prms_cert[j.cast rfl])
      (xP_cert.map fun r => r.getD j.val 0)
      (yP_cert.map fun r => r.getD j.val 0)
      (mat_cert.getD j.val []) = true := by
  intro j; fin_cases j
  · exact cert_ell3_0
  · exact cert_ell3_1
  · exact cert_ell3_2
  · exact cert_ell3_3
  · exact cert_ell3_4
  · exact cert_ell3_5
  · exact cert_ell3_6
  · exact cert_ell3_7
  · exact cert_ell3_8
  · exact cert_ell3_9
  · exact cert_ell3_10
  · exact cert_ell3_11
  · exact cert_ell3_12
  · exact cert_ell3_13
  · exact cert_ell3_14
  · exact cert_ell3_15
  · exact cert_ell3_16
  · exact cert_ell3_17
  · exact cert_ell3_18
  · exact cert_ell3_19
  · exact cert_ell3_20
  · exact cert_ell3_21
private lemma cert_inv3_ok : checkInv3 22 mat_cert inv_cert = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_0 : chkM 103 43 41 0 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_1 : chkM 113 93 112 1 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_2 : chkM 131 111 107 2 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_3 : chkM 137 55 56 3 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_4 : chkM 149 142 116 4 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_5 : chkM 173 34 81 5 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_6 : chkM 181 51 58 6 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_7 : chkM 251 28 93 7 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_8 : chkM 263 139 139 8 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_9 : chkM 269 247 139 9 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_10 : chkM 271 31 194 10 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_11 : chkM 293 52 268 11 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_12 : chkM 311 303 262 12 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_13 : chkM 317 281 248 13 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_14 : chkM 331 125 111 14 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_15 : chkM 367 219 287 15 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_16 : chkM 373 145 53 16 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_17 : chkM 443 442 39 17 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_18 : chkM 491 92 18 18 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_19 : chkM 499 144 160 19 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_20 : chkM 503 367 116 20 = true := by decide
set_option maxRecDepth 4096 in
private lemma cert_m_21 : chkM 509 256 450 21 = true := by decide
private lemma cert_pJ_prime : Nat.Prime 47 := prime_of_noDiv (k := 23) (by decide) (by decide) (by decide)
set_option maxRecDepth 4096 in
private lemma cert_J_distinct :
    chkABM 47 2 = true ∧ chkABM 47 7 = true ∧
    let A0 := (famABM 47 2).1; let B0 := (famABM 47 2).2
    let A1 := (famABM 47 7).1; let B1 := (famABM 47 7).2
    let D0 := aM 47 (mM 47 4 (pM 47 A0 3)) (mM 47 27 (pM 47 B0 2))
    let D1 := aM 47 (mM 47 4 (pM 47 A1 3)) (mM 47 27 (pM 47 B1 2))
    D0 % 47 ≠ 0 ∧ D1 % 47 ≠ 0 ∧
    dM 47 (mM 47 4 (pM 47 A0 3)) D0 ≠
    dM 47 (mM 47 4 (pM 47 A1 3)) D1 := by
  decide
private lemma cert_tSeq_alt_mod_pJ :
    ((2 + 41 * M_cert : ℕ) : ZMod 47) = (7 : ZMod 47) := by decide
lemma exists_family_member (k : ℕ) :
    let A_q := (familyAB (tSeq k)).1; let B_q := (familyAB (tSeq k)).2
    let d : ℕ := A_q.den * B_q.den
    ∃ (E : EllipticCurveRank.RatEllipticCurve) (u : ℕ), 0 < u ∧
      (E.A : ℚ) * (u : ℚ) ^ 4 = (d : ℚ) ^ 4 * A_q ∧
      (E.B : ℚ) * (u : ℚ) ^ 6 = (d : ℚ) ^ 6 * B_q ∧
      22 ≤ E.rank ∧ E.naiveHeight ≤ 27 * (ratH A_q) ^ 12 * (ratH B_q) ^ 12 := by
  have : Fact (Nat.Prime 71) := ⟨cert_q_prime⟩
  obtain ⟨hqVal, hqA_eq, hqB_eq⟩ := cert_q_valid
  have hgq := famAtG (p := 71) (by decide) (by decide) hqVal (goodAt_tSeq cert_q_dvd k)
  have honT := surfaceFirstNegH2_on_T (tSeq k) hgq.2.2.2.2
  have hpts_eq : ∀ i : Fin 22,
      ((familyAt (tSeq k)).2.2 i).2 ^ 2 =
      ((familyAt (tSeq k)).2.2 i).1 ^ 3 + (familyAB (tSeq k)).1 * ((familyAt (tSeq k)).2.2 i).1 + (familyAB (tSeq k)).2 :=
    allSections_on_curve (by norm_num) (by norm_num) honT.1 honT.2 hgq.2.2.2.1
  have hMatch : ∀ j : Fin 22,
      let e := prms_cert[j.cast rfl]
      pInt e.p (familyAB (tSeq k)).1 ∧ pInt e.p (familyAB (tSeq k)).2 ∧
      redMod e.p (familyAB (tSeq k)).1 = (e.a : ZMod e.p) ∧
      redMod e.p (familyAB (tSeq k)).2 = (e.b : ZMod e.p) ∧
      ∀ i : Fin 22, pInt e.p ((familyAt (tSeq k)).2.2 i).1 ∧
        redMod e.p ((familyAt (tSeq k)).2.2 i).1 = ((xP_cert.getD i.val []).getD j.val 0 : ZMod e.p) ∧
        redMod e.p ((familyAt (tSeq k)).2.2 i).2 = ((yP_cert.getD i.val []).getD j.val 0 : ZMod e.p) := by
    intro j; fin_cases j
    · exact mp 103 43 41 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_0 k
    · exact mp 113 93 112 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_1 k
    · exact mp 131 111 107 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_2 k
    · exact mp 137 55 56 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_3 k
    · exact mp 149 142 116 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_4 k
    · exact mp 173 34 81 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_5 k
    · exact mp 181 51 58 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_6 k
    · exact mp 251 28 93 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_7 k
    · exact mp 263 139 139 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_8 k
    · exact mp 269 247 139 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_9 k
    · exact mp 271 31 194 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_10 k
    · exact mp 293 52 268 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_11 k
    · exact mp 311 303 262 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_12 k
    · exact mp 317 281 248 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_13 k
    · exact mp 331 125 111 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_14 k
    · exact mp 367 219 287 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_15 k
    · exact mp 373 145 53 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_16 k
    · exact mp 443 442 39 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_17 k
    · exact mp 491 92 18 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_18 k
    · exact mp 499 144 160 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_19 k
    · exact mp 503 367 116 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_20 k
    · exact mp 509 256 450 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) cert_m_21 k
  exact exists_reduced_rank_ge_of_ell3_cert
    (A_q := (familyAB (tSeq k)).1) (B_q := (familyAB (tSeq k)).2) (k := 22) (q := 71)
    (familyAt (tSeq k)).2.2 hpts_eq cert_q_prime (by decide)
    hgq.1.1 hgq.2.1.1 66 45
    (hgq.1.2.trans (by rw [hqA_eq])) (hgq.2.1.2.trans (by rw [hqB_eq]))
    cert_q_no3.1 cert_q_no3.2
    prms_cert xP_cert yP_cert mat_cert inv_cert rfl
    cert_ell3_ok cert_inv3_ok hMatch
noncomputable def famE (k : ℕ) : EllipticCurveRank.RatEllipticCurve :=
  Classical.choose (exists_family_member k)
lemma famE_spec (k : ℕ) :
    let A_q := (familyAB (tSeq k)).1; let B_q := (familyAB (tSeq k)).2
    let d : ℕ := A_q.den * B_q.den
    ∃ u : ℕ, 0 < u ∧
      ((famE k).A : ℚ) * (u : ℚ) ^ 4 = (d : ℚ) ^ 4 * A_q ∧
      ((famE k).B : ℚ) * (u : ℚ) ^ 6 = (d : ℚ) ^ 6 * B_q ∧
      22 ≤ (famE k).rank ∧ (famE k).naiveHeight ≤ 27 * (ratH A_q) ^ 12 * (ratH B_q) ^ 12 :=
  Classical.choose_spec (exists_family_member k)
lemma famE_rank (k : ℕ) : 22 ≤ (famE k).rank := (famE_spec k).choose_spec.2.2.2.1
lemma famE_ratJ (k : ℕ) :
    ratJ (famE k) = 4 * (familyAB (tSeq k)).1 ^ 3 /
      (4 * (familyAB (tSeq k)).1 ^ 3 + 27 * (familyAB (tSeq k)).2 ^ 2) := by
  obtain ⟨u, hu, hA, hB, _, _⟩ := famE_spec k
  exact ratJ_eq_of_scaled hu (Nat.mul_pos (familyAB (tSeq k)).1.pos (familyAB (tSeq k)).2.pos) hA hB
lemma famE_validS : ∀ t ∈ Set.range tSeq, ValidAB_Q t := by
  rintro _ ⟨k, rfl⟩
  have : Fact (Nat.Prime 71) := ⟨cert_q_prime⟩
  have hAB_q : chkABM 71 2 = true := by decide
  exact (famABG (by decide) (by decide) hAB_q (goodAt_tSeq cert_q_dvd k)).2.2
lemma famE_height_poly :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ k : ℕ, (famE k).naiveHeight ≤ C * (k + 1) ^ D := by
  obtain ⟨rA, rB⟩ := famABRF famE_validS
  obtain ⟨CA, DA, hCA, hA⟩ := rA.polyBounded
  obtain ⟨CB, DB, hCB, hB⟩ := rB.polyBounded
  let K0 : ℕ := M_cert + 3
  have hK0_pos : 0 < K0 := by dsimp [K0]; omega
  refine ⟨27 * CA ^ 12 * CB ^ 12 * K0 ^ (12 * DA + 12 * DB), 12 * DA + 12 * DB + 1,
    Nat.one_le_iff_ne_zero.mpr (by positivity), by omega, fun k => ?_⟩
  obtain ⟨_, _, _, _, _, hh⟩ := famE_spec k
  have hrt : ratH (tSeq k) + 1 ≤ K0 * (k + 1) := by
    have h1 : ratH (tSeq k) = max (2 + k * M_cert) 1 := by
      dsimp only [tSeq, ratH]; rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    rw [h1]; dsimp [K0]
    have h2 : max (2 + k * M_cert) 1 = 2 + k * M_cert := max_eq_left (by omega)
    rw [h2]
    calc 2 + k * M_cert + 1 = k * M_cert + 3 := by ring
      _ ≤ k * (M_cert + 3) + (M_cert + 3) := by
          have : k * M_cert ≤ k * (M_cert + 3) := Nat.mul_le_mul_left k (by omega)
          omega
      _ = (M_cert + 3) * (k + 1) := by ring
  have hpow_le : (k + 1) ^ (12 * DA + 12 * DB) ≤ (k + 1) ^ (12 * DA + 12 * DB + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  calc (famE k).naiveHeight
      ≤ 27 * ratH (familyAB (tSeq k)).1 ^ 12 * ratH (familyAB (tSeq k)).2 ^ 12 := hh
    _ ≤ 27 * (CA * (ratH (tSeq k) + 1) ^ DA) ^ 12 * (CB * (ratH (tSeq k) + 1) ^ DB) ^ 12 := by
        gcongr; exact hA _ ⟨k, rfl⟩; exact hB _ ⟨k, rfl⟩
    _ = 27 * CA ^ 12 * CB ^ 12 * (ratH (tSeq k) + 1) ^ (12 * DA + 12 * DB) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    _ ≤ 27 * CA ^ 12 * CB ^ 12 * (K0 * (k + 1)) ^ (12 * DA + 12 * DB) := by gcongr
    _ = 27 * CA ^ 12 * CB ^ 12 * K0 ^ (12 * DA + 12 * DB) * (k + 1) ^ (12 * DA + 12 * DB) := by
        rw [mul_pow]; ring
    _ ≤ 27 * CA ^ 12 * CB ^ 12 * K0 ^ (12 * DA + 12 * DB) * (k + 1) ^ (12 * DA + 12 * DB + 1) :=
        Nat.mul_le_mul_left _ hpow_le
lemma famE_fiber_bound [DecidableEq EllipticCurveRank.RatEllipticCurve] :
    ∃ degJ : ℕ, 1 ≤ degJ ∧ ∀ K : ℕ, K ≤ degJ * ((Finset.range K).image famE).card := by
  let S : Set ℚ := Set.range tSeq
  have hΔS : ∀ t ∈ S, 4 * (familyAB t).1 ^ 3 + 27 * (familyAB t).2 ^ 2 ≠ 0 := by
    rintro _ ⟨k, rfl⟩
    have : Fact (Nat.Prime 71) := ⟨cert_q_prime⟩
    obtain ⟨hqVal, hqA, hqB⟩ := cert_q_valid
    have hgq := famAtG (p := 71) (by decide) (by decide) hqVal (goodAt_tSeq cert_q_dvd k)
    have gΔ := ((gN 4).mul (hgq.1.pow 3)).add ((gN 27).mul (hgq.2.1.pow 2))
    refine gΔ.ne_zero ?_
    intro h0
    have hz : (((4 * 66 ^ 3 + 27 * 45 ^ 2 : ℕ) : ZMod 71)) = 0 := by
      have h1 : (aM 71 (mM 71 4 (pM 71 (famAtM 71 2).1 3))
          (mM 71 27 (pM 71 (famAtM 71 2).2.1 2)) : ZMod 71) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 71).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [natCast_addM, natCast_mulM, natCast_mulM, natCast_powM _ _ 3 (by decide),
        natCast_powM _ _ 2 (by decide), hqA, hqB] at h1
      push_cast; exact h1
    exact cert_q_no3.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 71).mp hz))
  obtain ⟨rA, rB⟩ := famABRF famE_validS
  have rJ : IRF S (fun t => 4 * (familyAB t).1 ^ 3 / (4 * (familyAB t).1 ^ 3 + 27 * (familyAB t).2 ^ 2)) :=
    ((IRF.const S 4).mul (rA.pow 3)).div
      (((IRF.const S 4).mul (rA.pow 3)).add ((IRF.const S 27).mul (rB.pow 2))) hΔS
  rcases rJ with ⟨num, den, hJ⟩
  have hne : ∃ k1 k2, ratJ (famE k1) ≠ ratJ (famE k2) := by
    refine ⟨0, 41, fun heq => ?_⟩
    have : Fact (Nat.Prime 47) := ⟨cert_pJ_prime⟩
    obtain ⟨hv0, hv1, hΔ0, hΔ1, hJne⟩ := cert_J_distinct
    have ht0 : GA 47 (tSeq 0) 2 := by
      refine ⟨pInt_nat _, ?_⟩; dsimp only [tSeq]; rw [redMod_nat]; simp
    have ht1 : GA 47 (tSeq 41) 7 := by
      refine ⟨pInt_nat _, ?_⟩; dsimp only [tSeq]; rw [redMod_nat]; exact cert_tSeq_alt_mod_pJ
    obtain ⟨gA0, gB0, _⟩ := famABG (by decide) (by decide) hv0 ht0
    obtain ⟨gA1, gB1, _⟩ := famABG (by decide) (by decide) hv1 ht1
    have gJ0 := ((gN 4).mul (gA0.pow 3)).div (by decide)
      (((gN 4).mul (gA0.pow 3)).add ((gN 27).mul (gB0.pow 2))) hΔ0
    have gJ1 := ((gN 4).mul (gA1.pow 3)).div (by decide)
      (((gN 4).mul (gA1.pow 3)).add ((gN 27).mul (gB1.pow 2))) hΔ1
    rw [famE_ratJ 0, famE_ratJ 41] at heq
    have hz : ((dM 47 (mM 47 4 (pM 47 (famABM 47 2).1 3))
        (aM 47 (mM 47 4 (pM 47 (famABM 47 2).1 3))
          (mM 47 27 (pM 47 (famABM 47 2).2 2))) : ℕ) : ZMod 47) =
        ((dM 47 (mM 47 4 (pM 47 (famABM 47 7).1 3))
        (aM 47 (mM 47 4 (pM 47 (famABM 47 7).1 3))
          (mM 47 27 (pM 47 (famABM 47 7).2 2))) : ℕ) : ZMod 47) := by
      rw [← gJ0.2, heq, gJ1.2]
    have hlt0 : dM 47 (mM 47 4 (pM 47 (famABM 47 2).1 3))
        (aM 47 (mM 47 4 (pM 47 (famABM 47 2).1 3))
          (mM 47 27 (pM 47 (famABM 47 2).2 2))) < 47 :=
      Nat.mod_lt _ (by decide)
    have hlt1 : dM 47 (mM 47 4 (pM 47 (famABM 47 7).1 3))
        (aM 47 (mM 47 4 (pM 47 (famABM 47 7).1 3))
          (mM 47 27 (pM 47 (famABM 47 7).2 2))) < 47 :=
      Nat.mod_lt _ (by decide)
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hlt0, ZMod.val_natCast_of_lt hlt1] at hv
    exact hJne hv
  let degJ := max num.natDegree den.natDegree
  refine ⟨max degJ 1, le_max_right _ _, ?_⟩
  exact fiber_card_le_of_polyFrac num den degJ ⟨le_max_left _ _, le_max_right _ _⟩
    tSeq tSeq_injective (fun k => ratJ (famE k))
    (fun k => by
      obtain ⟨hd, hval⟩ := hJ (tSeq k) ⟨k, rfl⟩
      exact ⟨hd, (famE_ratJ k).trans hval⟩)
    hne (fun k1 k2 h => by rw [h])
theorem disproof_asymptotic :
    ¬ (type_of% @EllipticCurveRank.RatEllipticCurve.twentyone_le_rank_height_count_asymptotic) := by
  classical
  exact not_asymptotic_of_family famE famE_rank famE_height_poly famE_fiber_bound
end OMA_Rank22Disproof
theorem OMA.disproof : ¬ (type_of% @EllipticCurveRank.RatEllipticCurve.twentyone_le_rank_height_count_asymptotic) :=
  OMA_Rank22Disproof.disproof_asymptotic
