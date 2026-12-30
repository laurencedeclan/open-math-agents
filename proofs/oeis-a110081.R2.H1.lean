import OMAReductions.R_oeis_a110081_R2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Proof of H1 for OEIS A110081

Follows the audited 10-lemma blueprint (balanced-ternary exact collision for `k % 3 = 1`,
minimal QMF + finite Bessel + DCT for `volume (T k) = 1`, and mod-6 fixed-point exclusion).

Self-contained file: defines `IsTerm` identically to `OMA.S_oeis_a110081.IsTerm`,
and proves `H1_list` matching `OMA.R_oeis_a110081_R1.H1`, plus `H1_mod3`, `H1_int_fin`,
`H1_orbit`, and `H1_mod6`.
-/

namespace OEIS_A110081_H1

open Filter MeasureTheory Set BigOperators
open scoped ENNReal Topology

/-- Every real has a base-3 expansion with digits in `{0, 1, -k}` (matches `OMA.S_oeis_a110081.IsTerm`). -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ x : ℝ, ∃ (N : ℕ) (e : ℕ → ℤ),
    (∀ i, e i = 0 ∨ e i = 1 ∨ e i = -(k : ℤ)) ∧
    HasSum (fun i : ℕ => (e i : ℝ) * (3 : ℝ) ^ ((N : ℤ) - 1 - i)) x

/-- Indexed digit map `Fin 3 → ℤ` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -k`. -/
def digitVal (k : ℕ) : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -(k : ℤ)

private lemma digitVal_mem (k : ℕ) (d : Fin 3) :
    digitVal k d = 0 ∨ digitVal k d = 1 ∨ digitVal k d = -(k : ℤ) := by
  fin_cases d <;> simp [digitVal]

private lemma exists_digitVal_of_mem {k : ℕ} {e : ℤ}
    (h : e = 0 ∨ e = 1 ∨ e = -(k : ℤ)) : ∃ d : Fin 3, digitVal k d = e := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma abs_digitVal_le (k : ℕ) (hk : 1 ≤ k) (d : Fin 3) :
    |(digitVal k d : ℝ)| ≤ (k : ℝ) := by
  fin_cases d
  · simp [digitVal]
  · simp [digitVal]; exact_mod_cast hk
  · simp [digitVal]

private lemma digitVal_bounds (k : ℕ) (d : Fin 3) :
    -(k : ℝ) ≤ (digitVal k d : ℝ) ∧ (digitVal k d : ℝ) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  fin_cases d <;> simp [digitVal] <;> linarith

/-- The digit set `{0, 1, -k}` as a `Finset ℤ`. -/
def D (k : ℕ) : Finset ℤ := {0, 1, -(k : ℤ)}

/-- The self-similar radix tile `T_k ⊆ ℝ`. -/
def T (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ e : ℕ → Fin 3,
    HasSum (fun j : ℕ => (digitVal k (e j) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) x}

/-- Finite base-3 sums with digits in `{0, 1, -k}`. -/
def S (k : ℕ) : Set ℤ :=
  {s : ℤ | ∃ (N : ℕ) (e : Fin N → Fin 3),
    s = ∑ i : Fin N, digitVal k (e i) * (3 : ℤ) ^ (N - 1 - i.val)}

/-- Step map of `OMA.R_oeis_a110081_R1.H2`. -/
def step (k : ℕ) (x : ℤ) : ℤ :=
  if x % 3 = 2 then (x + (k : ℤ)) / 3 else x / 3

/-- The 1-periodic multiplicity function `M_fn(x) = ∑' m : ℤ, 1_T(x + m)`. -/
noncomputable def Mfn (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' m : ℤ, (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ))

private lemma three_zpow_neg_succ (j : ℕ) :
    (3 : ℝ) ^ (-((j : ℤ) + 1)) = (1 / 3 : ℝ) ^ (j + 1) := by
  have : -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma summable_geom_third_succ : Summable (fun j : ℕ => (1 / 3 : ℝ) ^ (j + 1)) := by
  have h : Summable (fun j : ℕ => (1 / 3 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact (summable_nat_add_iff 1).mpr h

private lemma hasSum_geom_third_succ : HasSum (fun j : ℕ => (1 / 3 : ℝ) ^ (j + 1)) (1 / 2) := by
  have h0 : HasSum (fun j : ℕ => (1 / 3 : ℝ) ^ j) (1 - (1 / 3 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : HasSum (fun j : ℕ => (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ j) ((1 / 3 : ℝ) * (1 - (1 / 3 : ℝ))⁻¹) :=
    h0.mul_left _
  have hfun : (fun j : ℕ => (1 / 3 : ℝ) ^ (j + 1)) = fun j : ℕ => (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ j := by
    funext j; ring
  have hval : (1 / 3 : ℝ) * (1 - (1 / 3 : ℝ))⁻¹ = 1 / 2 := by norm_num
  rwa [hfun, ← hval]

private lemma summable_digit_series (k : ℕ) (hk : 1 ≤ k) (e : ℕ → Fin 3) :
    Summable (fun j : ℕ => (digitVal k (e j) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) := by
  have hp : ∀ j : ℕ, 0 ≤ (1 / 3 : ℝ) ^ (j + 1) := fun j => pow_nonneg (by norm_num) _
  refine Summable.of_norm_bounded (g := fun j => (k : ℝ) * (1 / 3 : ℝ) ^ (j + 1))
    (summable_geom_third_succ.mul_left (k : ℝ)) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp j)]
  exact mul_le_mul_of_nonneg_right (abs_digitVal_le k hk (e j)) (hp j)

/-! ### Lemma 1 — Compactness, Enclosure, Self-Similarity, and Covering -/

private lemma T_subset_Icc (k : ℕ) (_hk : 1 ≤ k) :
    T k ⊆ Icc (-(k : ℝ) / 2) (1 / 2) := by
  rintro x ⟨e, he⟩
  have hlow : HasSum (fun j : ℕ => -(k : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) (-(k : ℝ) / 2) := by
    have := hasSum_geom_third_succ.mul_left (-(k : ℝ))
    rwa [show -(k : ℝ) * (1 / 2 : ℝ) = -(k : ℝ) / 2 by ring] at this
  have hhi : HasSum (fun j : ℕ => (1 : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) (1 / 2) := by
    have := hasSum_geom_third_succ.mul_left (1 : ℝ)
    rwa [one_mul] at this
  refine ⟨hasSum_le (fun j => ?_) hlow he, hasSum_le (fun j => ?_) he hhi⟩
  · exact mul_le_mul_of_nonneg_right (digitVal_bounds k (e j)).1 (pow_nonneg (by norm_num) _)
  · exact mul_le_mul_of_nonneg_right (digitVal_bounds k (e j)).2 (pow_nonneg (by norm_num) _)

private lemma abs_le_half_k_of_mem_T {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ T k) :
    |x| ≤ (k : ℝ) / 2 := by
  have ⟨h1, h2⟩ := T_subset_Icc k hk hx
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isCompact_T (k : ℕ) (hk : 1 ≤ k) : IsCompact (T k) := by
  let Φ : (ℕ → Fin 3) → ℝ := fun e => ∑' j : ℕ, (digitVal k (e j) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)
  have hrange : T k = Set.range Φ := by
    ext x; constructor
    · rintro ⟨e, he⟩; exact ⟨e, he.tsum_eq⟩
    · rintro ⟨e, rfl⟩; exact ⟨e, (summable_digit_series k hk e).hasSum⟩
  rw [hrange]
  apply isCompact_range
  refine continuous_tsum (u := fun j => (k : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) ?_
    (summable_geom_third_succ.mul_left (k : ℝ)) ?_
  · intro j
    have hcont : Continuous (fun e : ℕ → Fin 3 => (digitVal k (e j) : ℝ)) :=
      (continuous_of_discreteTopology (f := fun d : Fin 3 => (digitVal k d : ℝ))).comp
        (continuous_apply j)
    exact hcont.mul continuous_const
  · intro j e
    have hp : 0 ≤ (1 / 3 : ℝ) ^ (j + 1) := pow_nonneg (by norm_num) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (abs_digitVal_le k hk (e j)) hp

private lemma measurableSet_T (k : ℕ) (hk : 1 ≤ k) : MeasurableSet (T k) :=
  (isCompact_T k hk).isClosed.measurableSet

private lemma volume_T_lt_top (k : ℕ) (hk : 1 ≤ k) : volume (T k) < ⊤ :=
  (isCompact_T k hk).measure_lt_top

private lemma T_self_similar (k : ℕ) (x : ℝ) :
    x ∈ T k ↔ ∃ d : Fin 3, 3 * x - (digitVal k d : ℝ) ∈ T k := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e 0, fun j => e (j + 1), ?_⟩
    have htail : HasSum (fun j : ℕ => (digitVal k (e (j + 1)) : ℝ) * (1 / 3 : ℝ) ^ (j + 2))
        (x - (digitVal k (e 0) : ℝ) * (1 / 3 : ℝ)) := by
      have := (hasSum_nat_add_iff' 1).mpr he
      simpa [Finset.sum_range_one] using this
    have hmul := htail.mul_left (3 : ℝ)
    have hfun : (fun j : ℕ => (digitVal k (e (j + 1)) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) =
        fun j : ℕ => (3 : ℝ) * ((digitVal k (e (j + 1)) : ℝ) * (1 / 3 : ℝ) ^ (j + 2)) := by
      funext j; ring
    have hval : (3 : ℝ) * (x - (digitVal k (e 0) : ℝ) * (1 / 3 : ℝ)) =
        3 * x - (digitVal k (e 0) : ℝ) := by ring
    rwa [hfun, ← hval]
  · rintro ⟨d, e', he'⟩
    let e : ℕ → Fin 3 := fun n => match n with | 0 => d | j + 1 => e' j
    refine ⟨e, ?_⟩
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, e]
    have hmul := he'.mul_left (1 / 3 : ℝ)
    have hfun : (fun j : ℕ => (digitVal k (e' j) : ℝ) * (1 / 3 : ℝ) ^ (j + 1 + 1)) =
        fun j : ℕ => (1 / 3 : ℝ) * ((digitVal k (e' j) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) := by
      funext j; ring
    have hval : (1 / 3 : ℝ) * (3 * x - (digitVal k d : ℝ)) =
        x - (digitVal k d : ℝ) * (1 / 3 : ℝ) ^ (0 + 1) := by ring
    rwa [hfun, ← hval]

private lemma covering_of_isTerm {k : ℕ} (h : IsTerm k) (x : ℝ) :
    ∃ s ∈ S k, x - (s : ℝ) ∈ T k := by
  obtain ⟨N, e, he_mem, he_sum⟩ := h.2 x
  have hchoice : ∀ i : ℕ, ∃ d : Fin 3, digitVal k d = e i := fun i =>
    exists_digitVal_of_mem (he_mem i)
  choose e' he' using hchoice
  let s : ℤ := ∑ i : Fin N, digitVal k (e' i) * (3 : ℤ) ^ (N - 1 - i.val)
  have hs : s ∈ S k := ⟨N, fun i => e' i, rfl⟩
  refine ⟨s, hs, fun j => e' (N + j), ?_⟩
  have htail := (hasSum_nat_add_iff' N).mpr he_sum
  have hsum_eq : (∑ i ∈ Finset.range N, (e i : ℝ) * (3 : ℝ) ^ ((N : ℤ) - 1 - i)) = (s : ℝ) := by
    simp only [s, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he' i]
    have hexp : (N : ℤ) - 1 - (i.val : ℤ) = ((N - 1 - i.val : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  rw [hsum_eq] at htail
  have hfun : (fun j : ℕ => (digitVal k (e' (N + j)) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) =
      fun j : ℕ => (e (j + N) : ℝ) * (3 : ℝ) ^ ((N : ℤ) - 1 - ((j : ℤ) + (N : ℤ))) := by
    funext j
    rw [show j + N = N + j by omega, he' (N + j)]
    have hexp : (N : ℤ) - 1 - ((j : ℤ) + (N : ℤ)) = -((j : ℤ) + 1) := by ring
    rw [hexp, three_zpow_neg_succ]
  rwa [hfun]

/-! ### Multiplicity Function & Lemma 2 (`1 ≤ volume (T k)`) -/

private lemma measurable_Mfn (k : ℕ) (hk : 1 ≤ k) : Measurable (Mfn k) :=
  Measurable.tsum fun m =>
    (measurable_const.indicator (measurableSet_T k hk)).comp (measurable_id.add_const (m : ℝ))

private lemma Mfn_periodic (k : ℕ) (x : ℝ) : Mfn k (x + 1) = Mfn k x := by
  unfold Mfn
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  congr 1; funext m; simp only [Equiv.coe_addRight]; congr 1; push_cast; ring

private lemma Mfn_lt_top (k : ℕ) (hk : 1 ≤ k) (x : ℝ) : Mfn k x < ⊤ := by
  unfold Mfn
  let lo : ℤ := ⌈-(k : ℝ) / 2 - x⌉
  let hi : ℤ := ⌊(1 / 2 : ℝ) - x⌋
  rw [tsum_eq_sum (s := Finset.Icc lo hi)]
  · exact ENNReal.sum_lt_top.mpr fun m _ => by
      by_cases hx : x + (m : ℝ) ∈ T k <;> simp [Set.indicator, hx]
  · intro m hm
    by_contra hne
    have hmem : x + (m : ℝ) ∈ T k := by
      by_contra hnot; exact hne (Set.indicator_of_notMem hnot _)
    have ⟨h1, h2⟩ := T_subset_Icc k hk hmem
    have hlo : lo ≤ m := Int.ceil_le.mpr (by linarith)
    have hhi : m ≤ hi := Int.le_floor.mpr (by linarith)
    exact hm (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

private lemma setLIntegral_indicator_add (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    ∫⁻ x in Ico (0 : ℝ) 1, (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ)) =
      volume (T k ∩ Ico (m : ℝ) ((m : ℝ) + 1)) := by
  have hmeas_T := measurableSet_T k hk
  have h1 : ∀ x : ℝ, (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ)) =
      ((fun y : ℝ => y + (m : ℝ)) ⁻¹' T k).indicator (1 : ℝ → ℝ≥0∞) x := fun x => rfl
  simp_rw [h1]
  rw [lintegral_indicator (hmeas_T.preimage (measurable_add_const (m : ℝ)))]
  simp only [Pi.one_apply, lintegral_one,
    Measure.restrict_restrict (hmeas_T.preimage (measurable_add_const (m : ℝ))),
    Measure.restrict_apply_univ]
  have hpre : (fun y : ℝ => y + (m : ℝ)) ⁻¹' (T k ∩ Ico (m : ℝ) ((m : ℝ) + 1)) =
      (fun y : ℝ => y + (m : ℝ)) ⁻¹' T k ∩ Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_inter_iff, mem_Ico]; constructor <;> rintro ⟨a, b, c⟩ <;>
      exact ⟨a, by linarith, by linarith⟩
  rw [← hpre, measure_preimage_add_right]

private lemma lintegral_Mfn_Ico (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ x in Ico (0 : ℝ) 1, Mfn k x = volume (T k) := by
  unfold Mfn
  rw [lintegral_tsum (f := fun (m : ℤ) (x : ℝ) => (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ)))
    fun m => ((measurable_const.indicator (measurableSet_T k hk)).comp
      (measurable_add_const (m : ℝ))).aemeasurable]
  simp_rw [setLIntegral_indicator_add k hk]
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ => T k ∩ Ico (m : ℝ) ((m : ℝ) + 1)) := by
    intro m₁ m₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x ⟨_, h1⟩ ⟨_, h2⟩
    have : ⌊x⌋ = m₁ := Int.floor_eq_iff.mpr h1
    have : ⌊x⌋ = m₂ := Int.floor_eq_iff.mpr h2
    exact hne (by omega)
  rw [← measure_iUnion hdisj fun m => (measurableSet_T k hk).inter measurableSet_Ico]
  congr 1
  ext x; simp only [mem_iUnion, mem_inter_iff, mem_Ico]
  exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma one_le_volume_T {k : ℕ} (h : IsTerm k) : 1 ≤ volume (T k) := by
  have hk := h.1
  calc (1 : ℝ≥0∞)
      = volume (Ico (0 : ℝ) 1) := by rw [Real.volume_Ico]; norm_num
    _ = ∫⁻ _ in Ico (0 : ℝ) 1, (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ x in Ico (0 : ℝ) 1, Mfn k x := lintegral_mono fun x => by
          obtain ⟨s, _, hs⟩ := covering_of_isTerm h x
          have hmem : x + ((-s : ℤ) : ℝ) ∈ T k := by
            rw [Int.cast_neg, ← sub_eq_add_neg]; exact hs
          have hterm : (T k).indicator (1 : ℝ → ℝ≥0∞) (x + ((-s : ℤ) : ℝ)) = 1 :=
            Set.indicator_of_mem hmem 1
          calc (1 : ℝ≥0∞) = (T k).indicator (1 : ℝ → ℝ≥0∞) (x + ((-s : ℤ) : ℝ)) := hterm.symm
            _ ≤ Mfn k x := ENNReal.le_tsum (-s)
    _ = volume (T k) := lintegral_Mfn_Ico k hk

/-! ### Lemma 3 — `H1_mod3` via Exact Balanced-Ternary Collision -/

private lemma balanced_ternary (m : ℕ) :
    ∃ (L : ℕ) (a b : Fin L → Fin 3),
      (∀ j, a j = 0 ∨ a j = 1) ∧ (∀ j, b j = 0 ∨ b j = 1) ∧
      (m : ℤ) = ∑ j : Fin L, ((a j : ℤ) - (b j : ℤ)) * (3 : ℤ) ^ j.val := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩
    · have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · obtain ⟨L, a, b, ha, hb, hsum⟩ := ih (m / 3) (by omega)
        refine ⟨L + 1, Fin.cons 0 a, Fin.cons 0 b, ?_, ?_, ?_⟩
        · intro j; refine Fin.cases (Or.inl rfl) ha j
        · intro j; refine Fin.cases (Or.inl rfl) hb j
        · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
            Fin.val_succ, pow_zero, sub_self, zero_mul, zero_add]
          have : ∑ i : Fin L, ((a i : ℤ) - (b i : ℤ)) * (3 : ℤ) ^ (i.val + 1) =
              3 * ∑ i : Fin L, ((a i : ℤ) - (b i : ℤ)) * (3 : ℤ) ^ i.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, ← hsum]; omega
      · obtain ⟨L, a, b, ha, hb, hsum⟩ := ih ((m - 1) / 3) (by omega)
        refine ⟨L + 1, Fin.cons 1 a, Fin.cons 0 b, ?_, ?_, ?_⟩
        · intro j; refine Fin.cases (Or.inr rfl) ha j
        · intro j; refine Fin.cases (Or.inl rfl) hb j
        · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
            Fin.val_succ, pow_zero, mul_one]
          have : ∑ i : Fin L, ((a i : ℤ) - (b i : ℤ)) * (3 : ℤ) ^ (i.val + 1) =
              3 * ∑ i : Fin L, ((a i : ℤ) - (b i : ℤ)) * (3 : ℤ) ^ i.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, ← hsum]; omega
      · obtain ⟨L, a, b, ha, hb, hsum⟩ := ih ((m + 1) / 3) (by omega)
        refine ⟨L + 1, Fin.cons 0 a, Fin.cons 1 b, ?_, ?_, ?_⟩
        · intro j; refine Fin.cases (Or.inl rfl) ha j
        · intro j; refine Fin.cases (Or.inr rfl) hb j
        · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
            Fin.val_succ, pow_zero, mul_one]
          have : ∑ i : Fin L, ((a i : ℤ) - (b i : ℤ)) * (3 : ℤ) ^ (i.val + 1) =
              3 * ∑ i : Fin L, ((a i : ℤ) - (b i : ℤ)) * (3 : ℤ) ^ i.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, ← hsum]; omega

private def evalWord (k : ℕ) {L : ℕ} (w : Fin L → Fin 3) : ℤ :=
  ∑ i : Fin L, digitVal k (w i) * (3 : ℤ) ^ i.val

private lemma digitVal_of_zero_or_one (k : ℕ) {d : Fin 3} (hd : d = 0 ∨ d = 1) :
    digitVal k d = (d : ℤ) := by
  rcases hd with rfl | rfl <;> rfl

private lemma exact_collision_of_mod3_ne_one {k : ℕ} (_hk : 1 ≤ k) (hmod : k % 3 ≠ 1) :
    ∃ (L : ℕ) (w w' : Fin L → Fin 3), 1 ≤ L ∧ w ≠ w' ∧ evalWord k w = evalWord k w' := by
  have hcase : k % 3 = 0 ∨ k % 3 = 2 := by omega
  rcases hcase with h0 | h2
  · obtain ⟨L, a, b, ha, hb, hsum⟩ := balanced_ternary (k / 3)
    refine ⟨L + 1, Fin.cons 2 a, Fin.cons 0 b, Nat.succ_pos L, ?_, ?_⟩
    · intro heq
      have := congr_fun heq 0
      simp at this
    · simp only [evalWord, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, digitVal]
      have ha_eq : ∑ i : Fin L, digitVal k (a i) * (3 : ℤ) ^ (i.val + 1) =
          3 * ∑ i : Fin L, (a i : ℤ) * (3 : ℤ) ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
          rw [digitVal_of_zero_or_one k (ha i)]; ring
      have hb_eq : ∑ i : Fin L, digitVal k (b i) * (3 : ℤ) ^ (i.val + 1) =
          3 * ∑ i : Fin L, (b i : ℤ) * (3 : ℤ) ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
          rw [digitVal_of_zero_or_one k (hb i)]; ring
      have hdiff : (∑ i : Fin L, (a i : ℤ) * (3 : ℤ) ^ i.val) -
          (∑ i : Fin L, (b i : ℤ) * (3 : ℤ) ^ i.val) = ((k / 3 : ℕ) : ℤ) := by
        rw [hsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      change -(k : ℤ) + ∑ i : Fin L, digitVal k (a i) * (3 : ℤ) ^ (i.val + 1) =
        0 + ∑ i : Fin L, digitVal k (b i) * (3 : ℤ) ^ (i.val + 1)
      rw [ha_eq, hb_eq]; omega
  · obtain ⟨L, a, b, ha, hb, hsum⟩ := balanced_ternary ((k + 1) / 3)
    refine ⟨L + 1, Fin.cons 2 a, Fin.cons 1 b, Nat.succ_pos L, ?_, ?_⟩
    · intro heq
      have := congr_fun heq 0
      simp at this
    · simp only [evalWord, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero, Fin.val_succ, pow_zero, mul_one, digitVal]
      have ha_eq : ∑ i : Fin L, digitVal k (a i) * (3 : ℤ) ^ (i.val + 1) =
          3 * ∑ i : Fin L, (a i : ℤ) * (3 : ℤ) ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
          rw [digitVal_of_zero_or_one k (ha i)]; ring
      have hb_eq : ∑ i : Fin L, digitVal k (b i) * (3 : ℤ) ^ (i.val + 1) =
          3 * ∑ i : Fin L, (b i : ℤ) * (3 : ℤ) ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
          rw [digitVal_of_zero_or_one k (hb i)]; ring
      have hdiff : (∑ i : Fin L, (a i : ℤ) * (3 : ℤ) ^ i.val) -
          (∑ i : Fin L, (b i : ℤ) * (3 : ℤ) ^ i.val) = (((k + 1) / 3 : ℕ) : ℤ) := by
        rw [hsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      change -(k : ℤ) + ∑ i : Fin L, digitVal k (a i) * (3 : ℤ) ^ (i.val + 1) =
        1 + ∑ i : Fin L, digitVal k (b i) * (3 : ℤ) ^ (i.val + 1)
      rw [ha_eq, hb_eq]; omega

private def Sfin (k L : ℕ) : Finset ℤ :=
  Finset.univ.image (evalWord k (L := L))

private lemma Sfin_card_mul_le (k L m : ℕ) (hL : 0 < L) :
    (Sfin k (m * L)).card ≤ (Sfin k L).card ^ m := by
  let block : (Fin m → ℤ) → ℤ := fun f => ∑ t : Fin m, f t * (3 : ℤ) ^ (t.val * L)
  let blocks : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Sfin k L
  have hsub : Sfin k (m * L) ⊆ blocks.image block := by
    intro s hs
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs
    let f : Fin m → ℤ := fun t =>
      evalWord k (fun j : Fin L => w ⟨t.val * L + j.val, by
        have ht := t.isLt; have hj := j.isLt; nlinarith⟩)
    refine Finset.mem_image.mpr ⟨f, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro t
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · simp only [block, f, evalWord, Finset.sum_mul]
      rw [← Finset.sum_product']
      let e : Fin m × Fin L ≃ Fin (m * L) :=
        { toFun := fun p => ⟨p.1.val * L + p.2.val, by
            have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
          invFun := fun i =>
            (⟨i.val / L, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm m L))⟩,
             ⟨i.val % L, Nat.mod_lt _ hL⟩)
          left_inv := fun ⟨t, j⟩ => by
            have hj := j.isLt
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · change (t.val * L + j.val) / L = t.val
              rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj, zero_add]
            · change (t.val * L + j.val) % L = j.val
              rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
          right_inv := fun i => by
            refine Fin.ext ?_
            change i.val / L * L + i.val % L = i.val
            rw [mul_comm, Nat.div_add_mod] }
      have heq_sum := Fintype.sum_equiv e
        (fun p : Fin m × Fin L =>
          digitVal k (w (e p)) * (3 : ℤ) ^ p.2.val * (3 : ℤ) ^ (p.1.val * L))
        (fun i : Fin (m * L) => digitVal k (w i) * (3 : ℤ) ^ i.val)
        (fun p => by simp only [e, Equiv.coe_fn_mk, mul_assoc, ← pow_add, add_comm])
      rw [Finset.univ_product_univ]
      exact heq_sum
  calc (Sfin k (m * L)).card
      ≤ (blocks.image block).card := Finset.card_le_card hsub
    _ ≤ blocks.card := Finset.card_image_le
    _ = (Sfin k L).card ^ m := by simp [blocks, Fintype.card_piFinset]

private lemma T_split_prefix (k n : ℕ) {x : ℝ} (hx : x ∈ T k) :
    ∃ s ∈ Sfin k n, ∃ t ∈ T k, x = ((s : ℝ) + t) / (3 : ℝ) ^ n := by
  obtain ⟨e, he⟩ := hx
  let w : Fin n → Fin 3 := fun i => e (n - 1 - i.val)
  let s : ℤ := evalWord k w
  have hs : s ∈ Sfin k n := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  let t : ℝ := (3 : ℝ) ^ n * (x - ∑ i ∈ Finset.range n, (digitVal k (e i) : ℝ) * (1 / 3 : ℝ) ^ (i + 1))
  have htail : HasSum (fun j : ℕ => (digitVal k (e (n + j)) : ℝ) * (1 / 3 : ℝ) ^ (n + j + 1))
      (x - ∑ i ∈ Finset.range n, (digitVal k (e i) : ℝ) * (1 / 3 : ℝ) ^ (i + 1)) := by
    have := (hasSum_nat_add_iff' n).mpr he
    simpa [add_comm] using this
  have ht_hasSum : HasSum (fun j : ℕ => (digitVal k (e (n + j)) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) t := by
    have hmul := htail.mul_left ((3 : ℝ) ^ n)
    have hfun : (fun j : ℕ => (digitVal k (e (n + j)) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) =
        fun j : ℕ => (3 : ℝ) ^ n * ((digitVal k (e (n + j)) : ℝ) * (1 / 3 : ℝ) ^ (n + j + 1)) := by
      funext j
      have h3 : (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      have hpow_j : (1 / 3 : ℝ) ^ (n + j + 1) = (1 / 3 : ℝ) ^ n * (1 / 3 : ℝ) ^ (j + 1) := by
        rw [← pow_add, add_assoc]
      rw [hpow_j]
      calc (digitVal k (e (n + j)) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)
          = ((3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n) *
              ((digitVal k (e (n + j)) : ℝ) * (1 / 3 : ℝ) ^ (j + 1)) := by rw [h3, one_mul]
        _ = (3 : ℝ) ^ n * ((digitVal k (e (n + j)) : ℝ) *
              ((1 / 3 : ℝ) ^ n * (1 / 3 : ℝ) ^ (j + 1))) := by ring
    rwa [hfun]
  have ht_mem : t ∈ T k := ⟨fun j => e (n + j), ht_hasSum⟩
  have hsum_eq : (3 : ℝ) ^ n * (∑ i ∈ Finset.range n, (digitVal k (e i) : ℝ) * (1 / 3 : ℝ) ^ (i + 1)) = (s : ℝ) := by
    simp only [s, evalWord, w, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hidx : n - 1 - (n - (i.val + 1)) = i.val := by omega
    rw [hidx]
    have hpow : (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ (i.val + 1) = (3 : ℝ) ^ (n - (i.val + 1)) := by
      have hn_eq : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - (i.val + 1)) * (3 : ℝ) ^ (i.val + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hn_eq, mul_assoc, ← mul_pow]; norm_num
    calc (3 : ℝ) ^ n * ((digitVal k (e i.val) : ℝ) * (1 / 3 : ℝ) ^ (i.val + 1))
        = (digitVal k (e i.val) : ℝ) * ((3 : ℝ) ^ n * (1 / 3 : ℝ) ^ (i.val + 1)) := by ring
      _ = (digitVal k (e i.val) : ℝ) * (3 : ℝ) ^ (n - (i.val + 1)) := by rw [hpow]
  refine ⟨s, hs, t, ht_mem, ?_⟩
  have h3pos : (3 : ℝ) ^ n ≠ 0 := by positivity
  simp only [t, mul_sub, hsum_eq]
  field_simp [h3pos]
  ring

/-- **Lemma 3 (`H1_mod3`)**: Every term `k` of OEIS A110081 satisfies `k % 3 = 1`. -/
theorem H1_mod3 (k : ℕ) (h : IsTerm k) : k % 3 = 1 := by
  by_contra hmod
  have hk := h.1
  obtain ⟨L, w, w', hL_pos, hne, heq⟩ := exact_collision_of_mod3_ne_one hk hmod
  have hcard_lt : (Sfin k L).card < 3 ^ L := by
    have hcard_univ : (Finset.univ : Finset (Fin L → Fin 3)).card = 3 ^ L := by simp
    have hle : (Sfin k L).card ≤ 3 ^ L := by
      rw [← hcard_univ]; exact Finset.card_image_le
    refine lt_of_le_of_ne hle fun hcard_eq => ?_
    have hinj := Finset.injOn_of_card_image_eq (hcard_eq.trans hcard_univ.symm)
    exact hne (hinj (Finset.mem_univ w) (Finset.mem_univ w') heq)
  have hvol_bound : ∀ m : ℕ,
      volume (T k) ≤ ENNReal.ofReal (((k : ℝ) + 1) / 2 * ((Sfin k L).card / (3 : ℝ) ^ L) ^ m) := by
    intro m
    have hcov : T k ⊆ ⋃ s ∈ Sfin k (m * L),
        Icc (((s : ℝ) - (k : ℝ) / 2) / (3 : ℝ) ^ (m * L))
            (((s : ℝ) + 1 / 2) / (3 : ℝ) ^ (m * L)) := by
      intro x hx
      obtain ⟨s, hs, t, ht, rfl⟩ := T_split_prefix k (m * L) hx
      have ⟨ht1, ht2⟩ := T_subset_Icc k hk ht
      refine mem_biUnion hs ⟨?_, ?_⟩
      · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc volume (T k)
        ≤ volume (⋃ s ∈ Sfin k (m * L),
            Icc (((s : ℝ) - (k : ℝ) / 2) / (3 : ℝ) ^ (m * L))
                (((s : ℝ) + 1 / 2) / (3 : ℝ) ^ (m * L))) := measure_mono hcov
      _ ≤ ∑ s ∈ Sfin k (m * L),
            volume (Icc (((s : ℝ) - (k : ℝ) / 2) / (3 : ℝ) ^ (m * L))
                        (((s : ℝ) + 1 / 2) / (3 : ℝ) ^ (m * L))) := measure_biUnion_finset_le _ _
      _ = ∑ _s ∈ Sfin k (m * L),
            ENNReal.ofReal ((((k : ℝ) + 1) / 2) / (3 : ℝ) ^ (m * L)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = (Sfin k (m * L)).card • ENNReal.ofReal ((((k : ℝ) + 1) / 2) / (3 : ℝ) ^ (m * L)) :=
          Finset.sum_const _
      _ = ENNReal.ofReal (((Sfin k (m * L)).card : ℝ) * ((((k : ℝ) + 1) / 2) / (3 : ℝ) ^ (m * L))) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (((k : ℝ) + 1) / 2 * ((Sfin k L).card / (3 : ℝ) ^ L) ^ m) := by
          apply ENNReal.ofReal_le_ofReal
          have hcm : ((Sfin k (m * L)).card : ℝ) ≤ ((Sfin k L).card : ℝ) ^ m := by
            exact_mod_cast Sfin_card_mul_le k L m hL_pos
          rw [div_pow, ← pow_mul, mul_comm L m]
          calc ((Sfin k (m * L)).card : ℝ) * (((k : ℝ) + 1) / 2 / (3 : ℝ) ^ (m * L))
              ≤ ((Sfin k L).card : ℝ) ^ m * (((k : ℝ) + 1) / 2 / (3 : ℝ) ^ (m * L)) :=
                mul_le_mul_of_nonneg_right hcm (by positivity)
            _ = ((k : ℝ) + 1) / 2 * (((Sfin k L).card : ℝ) ^ m / (3 : ℝ) ^ (m * L)) := by ring
  have hratio_lt : ((Sfin k L).card : ℝ) / (3 : ℝ) ^ L < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hcard_lt
  have htend : Tendsto (fun m : ℕ => ((k : ℝ) + 1) / 2 * ((Sfin k L).card / (3 : ℝ) ^ L) ^ m)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt).const_mul
      (((k : ℝ) + 1) / 2)
  have hvol_le : volume (T k) ≤ 0 := by
    have htend' : Tendsto (fun m : ℕ => ENNReal.ofReal (((k : ℝ) + 1) / 2 * ((Sfin k L).card / (3 : ℝ) ^ L) ^ m))
        atTop (nhds 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp htend
      rw [ENNReal.ofReal_zero] at this
      exact this
    exact ge_of_tendsto htend' (Eventually.of_forall hvol_bound)
  have h1 : (1 : ℝ≥0∞) ≤ 0 := (one_le_volume_T h).trans hvol_le
  exact not_le_of_gt zero_lt_one h1

/-! ### Lemma 4 — Essential Disjointness (No Ergodicity Needed) -/

private def digitEquiv (k : ℕ) (hmod : k % 3 = 1) : ℤ × Fin 3 ≃ ℤ where
  toFun p := 3 * p.1 - digitVal k p.2
  invFun q :=
    if q % 3 = 0 then (q / 3, 0)
    else if q % 3 = 2 then ((q + 1) / 3, 1)
    else ((q - (k : ℤ)) / 3, 2)
  left_inv := fun ⟨m, d⟩ => by
    have hk3 : (k : ℤ) % 3 = 1 := by exact_mod_cast hmod
    fin_cases d
    · dsimp only [digitVal]
      have h0 : (3 * m - 0) % 3 = 0 := by omega
      rw [if_pos h0]; exact Prod.ext (by omega) rfl
    · dsimp only [digitVal]
      have h0 : (3 * m - 1) % 3 ≠ 0 := by omega
      have h2 : (3 * m - 1) % 3 = 2 := by omega
      rw [if_neg h0, if_pos h2]; exact Prod.ext (by omega) rfl
    · dsimp only [digitVal]
      have h0 : (3 * m - -(k : ℤ)) % 3 ≠ 0 := by omega
      have h2 : (3 * m - -(k : ℤ)) % 3 ≠ 2 := by omega
      rw [if_neg h0, if_neg h2]; exact Prod.ext (by omega) rfl
  right_inv := fun q => by
    have hk3 : (k : ℤ) % 3 = 1 := by exact_mod_cast hmod
    dsimp only
    by_cases h0 : q % 3 = 0
    · rw [if_pos h0]; simp only [digitVal]; omega
    · rw [if_neg h0]
      by_cases h2 : q % 3 = 2
      · rw [if_pos h2]; simp only [digitVal]; omega
      · rw [if_neg h2]; simp only [digitVal]; omega

private lemma Mfn_le_Mfn_three_mul {k : ℕ} (hmod : k % 3 = 1) (x : ℝ) :
    Mfn k x ≤ Mfn k (3 * x) := by
  have hpt : ∀ m : ℤ, (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ)) ≤
      ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((3 * m - digitVal k d : ℤ) : ℝ)) := by
    intro m
    by_cases hmem : x + (m : ℝ) ∈ T k
    · obtain ⟨d, hd⟩ := (T_self_similar k (x + (m : ℝ))).mp hmem
      have harg : 3 * x + ((3 * m - digitVal k d : ℤ) : ℝ) =
          3 * (x + (m : ℝ)) - (digitVal k d : ℝ) := by push_cast; ring
      calc (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ))
          = 1 := by simp [Set.indicator, hmem]
        _ = (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((3 * m - digitVal k d : ℤ) : ℝ)) := by
              rw [harg]; simp [Set.indicator, hd]
        _ ≤ ∑ d' : Fin 3,
              (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((3 * m - digitVal k d' : ℤ) : ℝ)) :=
              Finset.single_le_sum
                (f := fun d' : Fin 3 =>
                  (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((3 * m - digitVal k d' : ℤ) : ℝ)))
                (fun _ _ => zero_le) (Finset.mem_univ d)
    · simp [Set.indicator, hmem]
  calc Mfn k x
      = ∑' m : ℤ, (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ)) := rfl
    _ ≤ ∑' m : ℤ, ∑ d : Fin 3,
          (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((3 * m - digitVal k d : ℤ) : ℝ)) :=
        ENNReal.tsum_le_tsum hpt
    _ = ∑' p : ℤ × Fin 3,
          (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((digitEquiv k hmod p : ℤ) : ℝ)) := by
        rw [ENNReal.tsum_prod']; simp [digitEquiv, tsum_fintype]
    _ = ∑' q : ℤ, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + (q : ℝ)) :=
        (digitEquiv k hmod).tsum_eq (fun q : ℤ => (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + (q : ℝ)))
    _ = Mfn k (3 * x) := rfl

private lemma lintegral_Mfn_three_mul_Ico (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ x in Ico (0 : ℝ) 1, Mfn k (3 * x) = volume (T k) := by
  have hmap : Measure.map (fun x : ℝ => (3 : ℝ) * x) volume = ENNReal.ofReal (1 / 3) • volume := by
    have := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) (r := (3 : ℝ)) (by norm_num)
    simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      using this
  have hscale : ∫⁻ x in Ico (0 : ℝ) 1, Mfn k (3 * x) =
      ENNReal.ofReal (1 / 3) * ∫⁻ y in Ico (0 : ℝ) 3, Mfn k y := by
    have hpre : (fun x : ℝ => (3 : ℝ) * x) ⁻¹' Ico (0 : ℝ) 3 = Ico (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Ico]; constructor <;> rintro ⟨a, b⟩ <;>
        exact ⟨by linarith, by linarith⟩
    rw [← lintegral_indicator measurableSet_Ico, ← hpre]
    have hcomp : ∀ x : ℝ, ((fun x : ℝ => (3 : ℝ) * x) ⁻¹' Ico (0 : ℝ) 3).indicator
        (fun x => Mfn k (3 * x)) x = ((Ico (0 : ℝ) 3).indicator (Mfn k)) (3 * x) := fun x => by
      simp [Set.indicator]
    simp_rw [hcomp]
    rw [← lintegral_map ((measurable_Mfn k hk).indicator measurableSet_Ico)
          (measurable_const_mul 3), hmap, lintegral_smul_measure,
        lintegral_indicator measurableSet_Ico]
    rfl
  have hsplit : ∫⁻ y in Ico (0 : ℝ) 3, Mfn k y = 3 * ∫⁻ y in Ico (0 : ℝ) 1, Mfn k y := by
    have hshift : ∀ n : ℕ, ∫⁻ y in Ico (n : ℝ) ((n : ℝ) + 1), Mfn k y =
        ∫⁻ y in Ico (0 : ℝ) 1, Mfn k y := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
        rw [← lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
              ((Ico ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)).indicator (Mfn k)) 1]
        congr 1; funext y
        have hmem : y + 1 ∈ Ico ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) ↔
            y ∈ Ico (n : ℝ) ((n : ℝ) + 1) := by
          push_cast; simp only [mem_Ico]; constructor <;> rintro ⟨a, b⟩ <;>
            exact ⟨by linarith, by linarith⟩
        by_cases hy : y ∈ Ico (n : ℝ) ((n : ℝ) + 1)
        · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy, Mfn_periodic]
        · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
    have hu1 : Ico (0 : ℝ) 3 = Ico (0 : ℝ) 1 ∪ Ico (1 : ℝ) 2 ∪ Ico (2 : ℝ) 3 := by
      ext y; simp only [mem_union, mem_Ico]; constructor
      · rintro ⟨a, b⟩
        by_cases h1 : y < 1
        · exact Or.inl (Or.inl ⟨a, h1⟩)
        · by_cases h2 : y < 2
          · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
          · exact Or.inr ⟨by linarith, b⟩
      · rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> exact ⟨by linarith, by linarith⟩
    have hd1 : Disjoint (Ico (0 : ℝ) 1) (Ico (1 : ℝ) 2) := by
      rw [Set.disjoint_left]; intro y ⟨_, h1⟩ ⟨h2, _⟩; linarith
    have hd2 : Disjoint (Ico (0 : ℝ) 1 ∪ Ico (1 : ℝ) 2) (Ico (2 : ℝ) 3) := by
      rw [Set.disjoint_left]; intro y hy ⟨h2, _⟩
      rcases hy with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
    rw [hu1, lintegral_union measurableSet_Ico hd2, lintegral_union measurableSet_Ico hd1]
    have s1 := hshift 1; norm_num at s1
    have s2 := hshift 2; norm_num at s2
    rw [s1, s2]; ring
  rw [hscale, hsplit, lintegral_Mfn_Ico k hk, ← mul_assoc]
  have : ENNReal.ofReal (1 / 3) * 3 = 1 := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [this, one_mul]

private lemma indicator_self_similar_ae {k : ℕ} (hk : 1 ≤ k) (hmod : k % 3 = 1) :
    ∀ᵐ x : ℝ, (T k).indicator (1 : ℝ → ℂ) x =
      ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℂ) (3 * x - (digitVal k d : ℝ)) := by
  have hmeas_M := measurable_Mfn k hk
  have hmeas_M3 : Measurable (fun x : ℝ => Mfn k (3 * x)) :=
    hmeas_M.comp (measurable_const_mul 3)
  have hfin : ∫⁻ x in Ico (0 : ℝ) 1, Mfn k x ≠ ∞ := by
    rw [lintegral_Mfn_Ico k hk]; exact (volume_T_lt_top k hk).ne
  have hzero : ∫⁻ x in Ico (0 : ℝ) 1, (Mfn k (3 * x) - Mfn k x) = 0 := by
    rw [lintegral_sub hmeas_M hfin (Eventually.of_forall (Mfn_le_Mfn_three_mul hmod)),
        lintegral_Mfn_three_mul_Ico k hk, lintegral_Mfn_Ico k hk, tsub_self]
  have hae_eq : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), Mfn k (3 * x) = Mfn k x := by
    have := (lintegral_eq_zero_iff (hmeas_M3.sub hmeas_M)).mp hzero
    filter_upwards [this] with x hx
    exact le_antisymm (tsub_eq_zero_iff_le.mp hx) (Mfn_le_Mfn_three_mul hmod x)
  have hae_m : ∀ m : ℤ, ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ)) =
        ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * (x + (m : ℝ)) - (digitVal k d : ℝ)) := by
    intro m
    filter_upwards [hae_eq] with x hx
    let a : ℤ → ℝ≥0∞ := fun j => (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (j : ℝ))
    let b : ℤ → ℝ≥0∞ := fun j =>
      ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * (x + (j : ℝ)) - (digitVal k d : ℝ))
    have hle : ∀ j : ℤ, a j ≤ b j := fun j => by
      by_cases hmem : x + (j : ℝ) ∈ T k
      · obtain ⟨d, hd⟩ := (T_self_similar k (x + (j : ℝ))).mp hmem
        calc a j = 1 := by simp [a, Set.indicator, hmem]
          _ = (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * (x + (j : ℝ)) - (digitVal k d : ℝ)) := by
                simp [Set.indicator, hd]
          _ ≤ b j := Finset.single_le_sum
                (f := fun d' : Fin 3 => (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * (x + (j : ℝ)) - (digitVal k d' : ℝ)))
                (fun _ _ => zero_le) (Finset.mem_univ d)
      · simp [a, Set.indicator, hmem]
    have hsum_b : ∑' j : ℤ, b j = Mfn k (3 * x) := by
      calc ∑' j : ℤ, b j
          = ∑' j : ℤ, ∑ d : Fin 3,
              (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((3 * j - digitVal k d : ℤ) : ℝ)) := by
            congr 1; funext j; refine Finset.sum_congr rfl fun d _ => ?_
            congr 1; push_cast; ring
        _ = ∑' p : ℤ × Fin 3,
              (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + ((digitEquiv k hmod p : ℤ) : ℝ)) := by
            rw [ENNReal.tsum_prod']; simp [digitEquiv, tsum_fintype]
        _ = ∑' q : ℤ, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + (q : ℝ)) :=
            (digitEquiv k hmod).tsum_eq
              (fun q : ℤ => (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x + (q : ℝ)))
        _ = Mfn k (3 * x) := rfl
    have hsplit_a : Mfn k x = a m + ∑' j : ℤ, (if j = m then 0 else a j) :=
      (ENNReal.tsum_eq_add_tsum_ite (f := a) m).trans
        (by congr 1; congr 1; funext j; by_cases hj : j = m <;> simp [hj])
    have hsplit_b : Mfn k (3 * x) = b m + ∑' j : ℤ, (if j = m then 0 else b j) := by
      rw [← hsum_b]
      exact (ENNReal.tsum_eq_add_tsum_ite (f := b) m).trans
        (by congr 1; congr 1; funext j; by_cases hj : j = m <;> simp [hj])
    have hrest_le : ∑' j : ℤ, (if j = m then 0 else a j) ≤
        ∑' j : ℤ, (if j = m then 0 else b j) :=
      ENNReal.tsum_le_tsum fun j => by split_ifs <;> [exact le_rfl; exact hle j]
    have hfin_x : Mfn k x ≠ ∞ := (Mfn_lt_top k hk x).ne
    have hle_sum : b m + ∑' j : ℤ, (if j = m then 0 else a j) ≤
        a m + ∑' j : ℤ, (if j = m then 0 else a j) := by
      calc b m + ∑' j : ℤ, (if j = m then 0 else a j)
          ≤ b m + ∑' j : ℤ, (if j = m then 0 else b j) := by gcongr
        _ = Mfn k (3 * x) := hsplit_b.symm
        _ = Mfn k x := hx
        _ = a m + ∑' j : ℤ, (if j = m then 0 else a j) := hsplit_a
    have hrest_fin : ∑' j : ℤ, (if j = m then 0 else a j) ≠ ∞ :=
      ne_top_of_le_ne_top hfin_x (by rw [hsplit_a]; exact le_add_self)
    exact le_antisymm (hle m) ((ENNReal.add_le_add_iff_right hrest_fin).mp hle_sum)
  have hall_m : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), ∀ m : ℤ,
      (T k).indicator (1 : ℝ → ℝ≥0∞) (x + (m : ℝ)) =
        ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * (x + (m : ℝ)) - (digitVal k d : ℝ)) :=
    ae_all_iff.mpr hae_m
  let bad : Set ℝ :=
    {x : ℝ | (T k).indicator (1 : ℝ → ℝ≥0∞) x ≠
      ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x - (digitVal k d : ℝ))}
  have hbad_zero : volume bad = 0 := by
    have hcov : bad ⊆ ⋃ m : ℤ, (fun y : ℝ => y + (m : ℝ)) '' (Ico (0 : ℝ) 1 ∩
        ((fun y : ℝ => y + (m : ℝ)) ⁻¹' bad)) := by
      intro x hx
      refine mem_iUnion.mpr ⟨⌊x⌋, x - ⌊x⌋, ⟨⟨by linarith [Int.floor_le x],
        by linarith [Int.lt_floor_add_one x]⟩, by simpa using hx⟩, by ring⟩
    refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
    have hnull_m : volume (Ico (0 : ℝ) 1 ∩ ((fun y : ℝ => y + (m : ℝ)) ⁻¹' bad)) = 0 := by
      have hbad_m : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
          y ∉ (fun y : ℝ => y + (m : ℝ)) ⁻¹' bad := by
        filter_upwards [hae_m m] with y hy; simpa [bad] using hy
      rw [ae_iff] at hbad_m
      rw [Measure.restrict_apply' measurableSet_Ico] at hbad_m
      convert hbad_m using 2; ext y; simp [Set.inter_comm]
    have heq_img : (fun y : ℝ => y + (m : ℝ)) '' (Ico (0 : ℝ) 1 ∩ ((fun y : ℝ => y + (m : ℝ)) ⁻¹' bad)) =
        (fun z : ℝ => z + (-(m : ℝ))) ⁻¹' (Ico (0 : ℝ) 1 ∩ ((fun y : ℝ => y + (m : ℝ)) ⁻¹' bad)) := by
      ext z; simp only [mem_image, mem_preimage]; constructor
      · rintro ⟨y, hy, rfl⟩; convert hy using 1; ring
      · intro hz; exact ⟨z + (-(m : ℝ)), hz, by ring⟩
    rw [heq_img, measure_preimage_add_right, hnull_m]
  have hae_enn : ∀ᵐ x : ℝ, (T k).indicator (1 : ℝ → ℝ≥0∞) x =
      ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x - (digitVal k d : ℝ)) := by
    rw [ae_iff]; exact hbad_zero
  filter_upwards [hae_enn] with x hx
  have hcast : ∀ y : ℝ, ((T k).indicator (1 : ℝ → ℝ≥0∞) y).toReal = (T k).indicator (1 : ℝ → ℝ) y := by
    intro y; by_cases hy : y ∈ T k <;> simp [Set.indicator, hy]
  have hfin_d : ∀ d : Fin 3, (T k).indicator (1 : ℝ → ℝ≥0∞) (3 * x - (digitVal k d : ℝ)) ≠ ∞ := by
    intro d; by_cases hy : 3 * x - (digitVal k d : ℝ) ∈ T k <;> simp [Set.indicator, hy]
  have hreal : (T k).indicator (1 : ℝ → ℝ) x =
      ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℝ) (3 * x - (digitVal k d : ℝ)) := by
    have := congr_arg ENNReal.toReal hx
    rw [ENNReal.toReal_sum (fun d _ => hfin_d d)] at this
    simpa [hcast] using this
  have hC := congr_arg (fun r : ℝ => (r : ℂ)) hreal
  have hcastC : ∀ y : ℝ, (((T k).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ) = (T k).indicator (1 : ℝ → ℂ) y := by
    intro y; by_cases hy : y ∈ T k <;> simp [Set.indicator, hy]
  rw [Complex.ofReal_sum] at hC
  simpa only [hcastC] using hC

/-! ### Lemma 5 — Fourier Scaling Equation & Explicit Lower Bound on `mD` -/

/-- Trigonometric mask `m_D(t) = (1/3) ∑_{d ∈ D_k} e^{-2π i d t}`. -/
noncomputable def mD (k : ℕ) (t : ℝ) : ℂ :=
  (1 / 3 : ℂ) * ∑ d : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * (digitVal k d : ℂ) * t)

/-- Fourier transform of `1_{T_k}`. -/
noncomputable def fT (k : ℕ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x

/-- Finite product `g_n(ξ) = ∏_{j=1}^n m_D(ξ / 3^j)`. -/
noncomputable def gProd (k n : ℕ) (ξ : ℝ) : ℂ :=
  ∏ j ∈ Finset.range n, mD k (ξ / (3 : ℝ) ^ (j + 1))

private lemma mD_periodic (k : ℕ) (t : ℝ) : mD k (t + 1) = mD k t := by
  unfold mD; congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have harg : -2 * (Real.pi : ℂ) * Complex.I * (digitVal k d : ℂ) * ((t + 1 : ℝ) : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (digitVal k d : ℂ) * (t : ℂ) +
      ((-digitVal k d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma mD_continuous (k : ℕ) : Continuous (mD k) := by
  unfold mD
  refine continuous_const.mul (continuous_finsetSum _ fun d _ => ?_)
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma gProd_continuous (k n : ℕ) : Continuous (gProd k n) := by
  unfold gProd
  exact continuous_finsetProd _ fun j _ =>
    (mD_continuous k).comp (continuous_id.div_const _)

private lemma fT_zero (k : ℕ) (hk : 1 ≤ k) : fT k 0 = ((volume (T k)).toReal : ℂ) := by
  unfold fT
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [integral_indicator (measurableSet_T k hk)]
  simp [Measure.real]

private lemma norm_fT_le (k : ℕ) (hk : 1 ≤ k) (ξ : ℝ) :
    ‖fT k ξ‖ ≤ (volume (T k)).toReal := by
  unfold fT
  have hint : Integrable (fun x : ℝ => (T k).indicator (fun _ => (1 : ℝ)) x) := by
    rw [integrable_indicator_iff (measurableSet_T k hk)]
    exact integrableOn_const (volume_T_lt_top k hk).ne
  calc ‖∫ x : ℝ, (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x‖
      ≤ ∫ x : ℝ, ‖(T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, (T k).indicator (fun _ => (1 : ℝ)) x := by
        congr 1; ext x
        by_cases hx : x ∈ T k
        · simp only [Set.indicator_of_mem hx]
          have : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ) =
              Complex.I * ((-2 * Real.pi * x * ξ : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_exp_I_mul_ofReal]
        · simp [Set.indicator_of_notMem hx]
    _ = (volume (T k)).toReal := by
        rw [integral_indicator (measurableSet_T k hk)]; simp [Measure.real]

private lemma norm_fT_sub_le (k : ℕ) (hk : 1 ≤ k) (ξ ξ' : ℝ) :
    ‖fT k ξ - fT k ξ'‖ ≤ Real.pi * (k : ℝ) * (volume (T k)).toReal * |ξ - ξ'| := by
  have hmem_int : ∀ η : ℝ,
      Integrable (fun x : ℝ => (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * η)) x) := by
    intro η
    rw [integrable_indicator_iff (measurableSet_T k hk)]
    refine IntegrableOn.mono_set ?_ (T_subset_Icc k hk)
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const)).continuousOn.integrableOn_Icc
  unfold fT
  rw [← integral_sub (hmem_int ξ) (hmem_int ξ')]
  have hbound : ∀ x : ℝ,
      ‖(T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x -
        (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ')) x‖ ≤
      (T k).indicator (fun _ => Real.pi * (k : ℝ) * |ξ - ξ'|) x := by
    intro x
    by_cases hx : x ∈ T k
    · simp only [Set.indicator_of_mem hx]
      have hfac : Complex.exp (-2 * Real.pi * Complex.I * x * ξ) -
          Complex.exp (-2 * Real.pi * Complex.I * x * ξ') =
          Complex.exp (Complex.I * ((-2 * Real.pi * x * ξ' : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-2 * Real.pi * x * (ξ - ξ') : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1 <;> (push_cast; ring)
      rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      calc ‖Complex.exp (Complex.I * ((-2 * Real.pi * x * (ξ - ξ') : ℝ) : ℂ)) - 1‖
          ≤ ‖(-2 * Real.pi * x * (ξ - ξ') : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = 2 * Real.pi * |x| * |ξ - ξ'| := by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
        _ ≤ 2 * Real.pi * ((k : ℝ) / 2) * |ξ - ξ'| := by
              have := abs_le_half_k_of_mem_T hk hx
              gcongr
        _ = Real.pi * (k : ℝ) * |ξ - ξ'| := by ring
    · simp [Set.indicator_of_notMem hx]
  calc ‖∫ x : ℝ, ((T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x -
          (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ')) x)‖
      ≤ ∫ x : ℝ, ‖(T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x -
          (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ')) x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (T k).indicator (fun _ => Real.pi * (k : ℝ) * |ξ - ξ'|) x := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (Eventually.of_forall hbound)
        rw [integrable_indicator_iff (measurableSet_T k hk)]
        exact integrableOn_const (volume_T_lt_top k hk).ne
    _ = Real.pi * (k : ℝ) * (volume (T k)).toReal * |ξ - ξ'| := by
        rw [integral_indicator (measurableSet_T k hk)]; simp [Measure.real]; ring

private lemma norm_sq_fT_sub_le (k : ℕ) (hk : 1 ≤ k) (ξ ξ' : ℝ) :
    |‖fT k ξ‖ ^ 2 - ‖fT k ξ'‖ ^ 2| ≤
      2 * Real.pi * (k : ℝ) * (volume (T k)).toReal ^ 2 * |ξ - ξ'| := by
  set M := (volume (T k)).toReal
  have hdiff : |‖fT k ξ‖ - ‖fT k ξ'‖| ≤ ‖fT k ξ - fT k ξ'‖ := abs_norm_sub_norm_le _ _
  have hsum : |‖fT k ξ‖ + ‖fT k ξ'‖| ≤ 2 * M := by
    rw [abs_of_nonneg (by positivity)]
    linarith [norm_fT_le k hk ξ, norm_fT_le k hk ξ']
  calc |‖fT k ξ‖ ^ 2 - ‖fT k ξ'‖ ^ 2|
      = |‖fT k ξ‖ - ‖fT k ξ'‖| * |‖fT k ξ‖ + ‖fT k ξ'‖| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (Real.pi * (k : ℝ) * M * |ξ - ξ'|) * (2 * M) :=
        mul_le_mul (hdiff.trans (norm_fT_sub_le k hk ξ ξ')) hsum (abs_nonneg _) (by positivity)
    _ = 2 * Real.pi * (k : ℝ) * M ^ 2 * |ξ - ξ'| := by ring

private lemma fT_continuous (k : ℕ) (hk : 1 ≤ k) : Continuous (fT k) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.pi * k * (volume (T k)).toReal, by positivity⟩)
    fun ξ ξ' => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq]
  exact norm_fT_sub_le k hk ξ ξ'

private lemma fT_scaling {k : ℕ} (hk : 1 ≤ k) (hmod : k % 3 = 1) (ξ : ℝ) :
    fT k ξ = mD k (ξ / 3) * fT k (ξ / 3) := by
  have hae := indicator_self_similar_ae hk hmod
  have hrew : fT k ξ = ∑ d : Fin 3,
      ∫ x : ℝ, (T k).indicator (1 : ℝ → ℂ) (3 * x - (digitVal k d : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * x * ξ) := by
    unfold fT
    have hcongr : ∀ᵐ x : ℝ,
        (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) x =
        ∑ d : Fin 3, (T k).indicator (1 : ℝ → ℂ) (3 * x - (digitVal k d : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * x * ξ) := by
      filter_upwards [hae] with x hx
      rw [← Finset.sum_mul, ← hx]
      by_cases hmem : x ∈ T k <;> simp [Set.indicator, hmem]
    rw [integral_congr_ae hcongr, integral_finsetSum]
    intro d _
    have hmeas : Measurable (fun x : ℝ => (T k).indicator (1 : ℝ → ℂ) (3 * x - (digitVal k d : ℝ))) :=
      (measurable_const.indicator (measurableSet_T k hk)).comp
        ((measurable_const_mul 3).sub_const _)
    have hbdd : Integrable (fun x : ℝ =>
        (T k).indicator (fun _ => (1 : ℝ)) (3 * x - (digitVal k d : ℝ))) := by
      have h0 : Integrable (fun y : ℝ => (T k).indicator (fun _ => (1 : ℝ)) y) := by
        rw [integrable_indicator_iff (measurableSet_T k hk)]
        exact integrableOn_const (volume_T_lt_top k hk).ne
      have hshift : Integrable (fun y : ℝ => (T k).indicator (fun _ => (1 : ℝ)) (y - (digitVal k d : ℝ))) :=
        ((measurePreserving_add_right volume (-(digitVal k d : ℝ))).integrable_comp_of_integrable h0).congr
          (Eventually.of_forall fun y => by simp [sub_eq_add_neg])
      exact hshift.comp_mul_left' (by norm_num)
    refine hbdd.mono' (hmeas.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * x * ξ)‖ = 1 := by
      have : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ) =
          Complex.I * ((-2 * Real.pi * x * ξ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_I_mul_ofReal]
    rw [hnorm, mul_one]
    by_cases hmem : 3 * x - (digitVal k d : ℝ) ∈ T k <;> simp [Set.indicator, hmem]
  rw [hrew]; unfold mD
  rw [show (1 / 3 : ℂ) * (∑ d : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * (digitVal k d : ℂ) * ((ξ / 3 : ℝ) : ℂ))) * fT k (ξ / 3) =
      ∑ d : Fin 3, (1 / 3 : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (digitVal k d : ℂ) * ((ξ / 3 : ℝ) : ℂ)) * fT k (ξ / 3)) by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 := Measure.integral_comp_mul_left (a := (3 : ℝ)) (fun y : ℝ =>
    (T k).indicator (1 : ℝ → ℂ) (y - (digitVal k d : ℝ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (y / 3) * ξ))
  have h1' : ∫ x : ℝ, (T k).indicator (1 : ℝ → ℂ) (3 * x - (digitVal k d : ℝ)) *
      Complex.exp (-2 * Real.pi * Complex.I * x * ξ) =
      (1 / 3 : ℂ) * ∫ y : ℝ, (T k).indicator (1 : ℝ → ℂ) (y - (digitVal k d : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (y / 3) * ξ) := by
    have hrew_x : (fun x : ℝ => (T k).indicator (1 : ℝ → ℂ) (3 * x - (digitVal k d : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * x * ξ)) =
        (fun x : ℝ => (T k).indicator (1 : ℝ → ℂ) (3 * x - (digitVal k d : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (((3 * x : ℝ) : ℂ) / 3) * ξ)) := by
      funext x; congr 2; push_cast; ring
    rw [hrew_x, h1, abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹), Complex.real_smul]
    norm_num
  rw [h1']
  have h2 : ∫ y : ℝ, (T k).indicator (1 : ℝ → ℂ) (y - (digitVal k d : ℝ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (y / 3) * ξ) =
      ∫ y : ℝ, (T k).indicator (1 : ℝ → ℂ) y *
        Complex.exp (-2 * Real.pi * Complex.I * (((y + (digitVal k d : ℝ) : ℝ) : ℂ) / 3) * ξ) := by
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) (digitVal k d : ℝ)).integral_comp
      (MeasurableEquiv.addRight (digitVal k d : ℝ)).measurableEmbedding
      (fun y : ℝ => (T k).indicator (1 : ℝ → ℂ) (y - (digitVal k d : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (y / 3) * ξ))
    rw [← hmp]
    congr 1; funext y; simp only [add_sub_cancel_right]
  rw [h2]
  unfold fT
  congr 1
  rw [← integral_const_mul]
  congr 1; funext y
  by_cases hy : y ∈ T k
  · simp only [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [Set.indicator_of_notMem hy]

private lemma fT_iter_scaling {k : ℕ} (hk : 1 ≤ k) (hmod : k % 3 = 1) (n : ℕ) (ξ : ℝ) :
    fT k ξ = gProd k n ξ * fT k (ξ / (3 : ℝ) ^ n) := by
  induction n with
  | zero => simp [gProd]
  | succ n ih =>
    rw [ih, fT_scaling hk hmod (ξ / (3 : ℝ) ^ n)]
    unfold gProd
    rw [Finset.prod_range_succ]
    simp only [div_div, ← pow_succ]
    ring

private lemma norm_mD_lower_bound (k : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 6) :
    (Real.sqrt 3 - 1) / 3 ≤ ‖mD k t‖ := by
  unfold mD
  have h3 : (1 / 3 : ℂ) * ∑ d : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * (digitVal k d : ℂ) * t) =
      (1 / 3 : ℂ) * ((1 + Complex.exp (-2 * Real.pi * Complex.I * t)) +
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)) := by
    congr 1; simp [Fin.sum_univ_three, digitVal]
  rw [h3, norm_mul]
  have hn13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  rw [hn13]
  have hexp_k : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)‖ = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) =
        Complex.I * ((2 * Real.pi * k * t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_I_mul_ofReal]
  have hcos_eq : ‖1 + Complex.exp (-2 * Real.pi * Complex.I * t)‖ = 2 * Real.cos (Real.pi * t) := by
    have hfac : 1 + Complex.exp (-2 * Real.pi * Complex.I * t) =
        Complex.exp (Complex.I * ((-(Real.pi * t) : ℝ) : ℂ)) *
          (Complex.exp ((Real.pi * t : ℝ) * Complex.I) +
            Complex.exp (-((Real.pi * t : ℝ) * Complex.I))) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : Complex.I * ((-(Real.pi * t) : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      have h2 : Complex.I * ((-(Real.pi * t) : ℝ) : ℂ) + -(((Real.pi * t : ℝ) : ℂ) * Complex.I) =
          -2 * Real.pi * Complex.I * t := by push_cast; ring
      rw [h1, h2, Complex.exp_zero]
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    have hsum : Complex.exp ((Real.pi * t : ℝ) * Complex.I) +
        Complex.exp (-((Real.pi * t : ℝ) * Complex.I)) = ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) := by
      have hc : (Real.cos (Real.pi * t) : ℂ) =
          (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * Complex.I))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos, neg_mul]
      rw [Complex.ofReal_mul (2 : ℝ) (Real.cos (Real.pi * t)), hc]
      push_cast; ring
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have hpi := Real.pi_pos
    have hbd : |Real.pi * t| ≤ Real.pi / 6 := by
      rw [abs_mul, abs_of_pos hpi]
      calc Real.pi * |t| ≤ Real.pi * (1 / 6) := mul_le_mul_of_nonneg_left ht hpi.le
        _ = Real.pi / 6 := by ring
    have hcos_nonneg : 0 ≤ Real.cos (Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hbd).1], by linarith [(abs_le.mp hbd).2]⟩
    linarith
  have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos (Real.pi * t) := by
    rw [← Real.cos_pi_div_six, ← Real.cos_abs (Real.pi * t)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |t| ≤ Real.pi * (1 / 6) := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
      _ = Real.pi / 6 := by ring
  have htri : ‖1 + Complex.exp (-2 * Real.pi * Complex.I * t)‖ -
      ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)‖ ≤
      ‖(1 + Complex.exp (-2 * Real.pi * Complex.I * t)) +
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)‖ := by
    have := norm_sub_le ((1 + Complex.exp (-2 * Real.pi * Complex.I * t)) +
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t))
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t))
    simpa [add_sub_cancel_right] using this
  linarith

private lemma exists_fT_lower_bound {k : ℕ} (h : IsTerm k) (hmod : k % 3 = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), δ ≤ ‖fT k η‖ := by
  have hk := h.1
  set M := (volume (T k)).toReal
  have hM1 : 1 ≤ M := by
    have h1 := one_le_volume_T h
    have hfin := volume_T_lt_top k hk
    have := ENNReal.toReal_mono hfin.ne h1
    simpa using this
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (Real.pi * (k : ℝ)) (by norm_num : (1 : ℝ) < 3)
  have hc_pos : 0 < (Real.sqrt 3 - 1) / 3 := by
    have : 1 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  refine ⟨((Real.sqrt 3 - 1) / 3) ^ J * (M / 2), by positivity, fun η hη => ?_⟩
  rw [fT_iter_scaling hk hmod J η, norm_mul]
  have hη_abs : |η| ≤ 1 / 2 := abs_le.mpr hη
  have hg_ge : ((Real.sqrt 3 - 1) / 3) ^ J ≤ ‖gProd k J η‖ := by
    unfold gProd
    rw [norm_prod]
    calc ((Real.sqrt 3 - 1) / 3) ^ J
        = ∏ _j ∈ Finset.range J, (Real.sqrt 3 - 1) / 3 := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range J, ‖mD k (η / (3 : ℝ) ^ (j + 1))‖ := by
          refine Finset.prod_le_prod (fun _ _ => hc_pos.le) fun j _ => norm_mD_lower_bound k ?_
          have hpos : (0 : ℝ) < (3 : ℝ) ^ (j + 1) := by positivity
          rw [abs_div, abs_of_pos hpos]
          have h3j : (3 : ℝ) ≤ (3 : ℝ) ^ (j + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_pos j)
          calc |η| / (3 : ℝ) ^ (j + 1) ≤ (1 / 2) / 3 :=
                div_le_div₀ (by positivity) hη_abs (by norm_num) h3j
            _ = 1 / 6 := by norm_num
  have hf_ge : M / 2 ≤ ‖fT k (η / (3 : ℝ) ^ J)‖ := by
    have hsub := norm_fT_sub_le k hk 0 (η / (3 : ℝ) ^ J)
    rw [fT_zero k hk] at hsub
    have htri : M - ‖fT k (η / (3 : ℝ) ^ J)‖ ≤ ‖(M : ℂ) - fT k (η / (3 : ℝ) ^ J)‖ := by
      calc M - ‖fT k (η / (3 : ℝ) ^ J)‖
          = ‖(M : ℂ)‖ - ‖fT k (η / (3 : ℝ) ^ J)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        _ ≤ ‖(M : ℂ) - fT k (η / (3 : ℝ) ^ J)‖ := norm_sub_norm_le _ _
    have hmul : Real.pi * (k : ℝ) * |0 - η / (3 : ℝ) ^ J| ≤ 1 / 2 := by
      have h3J : (0 : ℝ) < (3 : ℝ) ^ J := by positivity
      rw [zero_sub, abs_neg, abs_div, abs_of_pos h3J]
      calc Real.pi * (k : ℝ) * (|η| / (3 : ℝ) ^ J)
          ≤ (3 : ℝ) ^ J * ((1 / 2) / (3 : ℝ) ^ J) := by gcongr
        _ = 1 / 2 := by field_simp
    have hle_half : Real.pi * (k : ℝ) * M * |0 - η / (3 : ℝ) ^ J| ≤ M / 2 := by
      calc Real.pi * (k : ℝ) * M * |0 - η / (3 : ℝ) ^ J|
          = M * (Real.pi * (k : ℝ) * |0 - η / (3 : ℝ) ^ J|) := by ring
        _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hmul (by linarith)
        _ = M / 2 := by ring
    linarith
  exact mul_le_mul hg_ge hf_ge (by positivity) (norm_nonneg _)

/-! ### Lemma 6 — QMF Identity & Unit Integral on `K_n` -/

private lemma qmf_identity {k : ℕ} (hmod : k % 3 = 1) (t : ℝ) :
    ∑ r : Fin 3, ‖mD k (t + (r.val : ℝ) / 3)‖ ^ 2 = 1 := by
  have hC : (∑ r : Fin 3, ((‖mD k (t + (r.val : ℝ) / 3)‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have hterm : ∀ r : Fin 3, ((‖mD k (t + (r.val : ℝ) / 3)‖ ^ 2 : ℝ) : ℂ) =
        (1 / 9 : ℂ) * ∑ d₁ : Fin 3, ∑ d₂ : Fin 3,
          Complex.exp (-2 * Real.pi * Complex.I * ((digitVal k d₁ - digitVal k d₂ : ℤ) : ℂ) * t) *
          Complex.exp (-2 * Real.pi * Complex.I * ((digitVal k d₁ - digitVal k d₂ : ℤ) : ℂ) *
            ((r.val : ℝ) / 3)) := by
      intro r
      have hsq : ((‖mD k (t + (r.val : ℝ) / 3)‖ ^ 2 : ℝ) : ℂ) =
          mD k (t + (r.val : ℝ) / 3) * star (mD k (t + (r.val : ℝ) / 3)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]; unfold mD
      rw [Complex.star_def, map_mul, map_sum]
      have hstar13 : starRingEnd ℂ (1 / 3 : ℂ) = 1 / 3 := by
        rw [one_div, map_inv₀, map_ofNat, ← one_div]
      rw [hstar13]
      have hconj_exp : ∀ d : Fin 3,
          starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (digitVal k d : ℂ) *
            ((t + (r.val : ℝ) / 3 : ℝ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (digitVal k d : ℂ) *
            ((t + (r.val : ℝ) / 3 : ℝ) : ℂ)) := fun d => by
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_intCast]; ring
      simp_rw [hconj_exp]
      rw [show (1 / 3 : ℂ) * (∑ d : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * (digitVal k d : ℂ) * ((t + (r.val : ℝ) / 3 : ℝ) : ℂ))) *
            ((1 / 3 : ℂ) * ∑ d : Fin 3, Complex.exp (2 * Real.pi * Complex.I * (digitVal k d : ℂ) * ((t + (r.val : ℝ) / 3 : ℝ) : ℂ))) =
          (1 / 9 : ℂ) * ((∑ d : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * (digitVal k d : ℂ) * ((t + (r.val : ℝ) / 3 : ℝ) : ℂ))) *
            (∑ d : Fin 3, Complex.exp (2 * Real.pi * Complex.I * (digitVal k d : ℂ) * ((t + (r.val : ℝ) / 3 : ℝ) : ℂ)))) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ d₁ d₂ : Fin 3,
        ∑ r : Fin 3, Complex.exp (-2 * Real.pi * Complex.I *
          ((digitVal k d₁ - digitVal k d₂ : ℤ) : ℂ) * ((r.val : ℝ) / 3)) =
        if d₁ = d₂ then 3 else 0 := by
      intro d₁ d₂
      set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 3)
      have hω3 : ω ^ 3 = 1 := by
        rw [← Complex.exp_nat_mul]
        have : ((3 : ℕ) : ℂ) * (-2 * Real.pi * Complex.I / 3) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have hω_ne : ω ≠ 1 := by
        intro h1
        have him := congr_arg Complex.im h1
        simp only [ω, Complex.one_im] at him
        have harg : -2 * (Real.pi : ℂ) * Complex.I / 3 =
            ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_im] at him
        have : Real.sin (2 * Real.pi / 3) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg] at him
        linarith
      have hsum_ω : 1 + ω + ω ^ 2 = 0 := by
        have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
      have hpow_r : ∀ r : Fin 3,
          Complex.exp (-2 * Real.pi * Complex.I *
            ((digitVal k d₁ - digitVal k d₂ : ℤ) : ℂ) * ((r.val : ℝ) / 3)) =
          (ω ^ r.val) ^ (digitVal k d₁ - digitVal k d₂) := by
        intro r
        rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
        congr 1; push_cast; ring
      simp_rw [hpow_r, Fin.sum_univ_three]
      set a : ℤ := digitVal k d₁ - digitVal k d₂
      by_cases heq : d₁ = d₂
      · subst heq; simp [a]; norm_num
      · rw [if_neg heq]
        have hmod_a : a % 3 = 1 ∨ a % 3 = 2 := by
          fin_cases d₁ <;> fin_cases d₂ <;> simp_all [a, digitVal] <;> omega
        have hpow_mod : ∀ z : ℤ, ω ^ z = ω ^ (z % 3).toNat := by
          intro z
          have hz : z = 3 * (z / 3) + z % 3 := (Int.mul_ediv_add_emod z 3).symm
          conv_lhs => rw [hz, zpow_add₀ (Complex.exp_ne_zero _), zpow_mul]
          rw [show ω ^ (3 : ℤ) = 1 by exact_mod_cast hω3, one_zpow, one_mul]
          have hnn : 0 ≤ z % 3 := Int.emod_nonneg z (by norm_num)
          rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
        rcases hmod_a with h1 | h2
        · have h1' : (ω ^ ((0 : Fin 3).val)) ^ a = 1 := by simp
          have h2' : (ω ^ ((1 : Fin 3).val)) ^ a = ω := by
            rw [show ((1 : Fin 3).val) = 1 from rfl, pow_one, hpow_mod a, h1]; norm_num
          have h3' : (ω ^ ((2 : Fin 3).val)) ^ a = ω ^ 2 := by
            rw [show ((2 : Fin 3).val) = 2 from rfl, ← zpow_natCast, ← zpow_mul, mul_comm,
                zpow_mul, zpow_natCast, hpow_mod a, h1]; norm_num
          rw [h1', h2', h3']; exact hsum_ω
        · have h1' : (ω ^ ((0 : Fin 3).val)) ^ a = 1 := by simp
          have h2' : (ω ^ ((1 : Fin 3).val)) ^ a = ω ^ 2 := by
            rw [show ((1 : Fin 3).val) = 1 from rfl, pow_one, hpow_mod a, h2]
            change ω ^ 2 = ω ^ 2; rfl
          have h3' : (ω ^ ((2 : Fin 3).val)) ^ a = ω := by
            rw [show ((2 : Fin 3).val) = 2 from rfl, ← zpow_natCast, ← zpow_mul, mul_comm,
                zpow_mul, zpow_natCast, hpow_mod a, h2]
            change (ω ^ 2) ^ 2 = ω
            have : (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
            rw [this, hω3, one_mul]
          rw [h1', h2', h3']; linear_combination hsum_ω
    calc (1 / 9 : ℂ) * ∑ d₁ : Fin 3, ∑ r : Fin 3, ∑ d₂ : Fin 3, _
        = (1 / 9 : ℂ) * ∑ d₁ : Fin 3, ∑ d₂ : Fin 3,
            Complex.exp (-2 * Real.pi * Complex.I * ((digitVal k d₁ - digitVal k d₂ : ℤ) : ℂ) * t) *
            ∑ r : Fin 3, Complex.exp (-2 * Real.pi * Complex.I *
              ((digitVal k d₁ - digitVal k d₂ : ℤ) : ℂ) * ((r.val : ℝ) / 3)) := by
          congr 1; refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₂ _ => (Finset.mul_sum _ _ _).symm
      _ = (1 / 9 : ℂ) * ∑ d₁ : Fin 3, ∑ d₂ : Fin 3,
            Complex.exp (-2 * Real.pi * Complex.I * ((digitVal k d₁ - digitVal k d₂ : ℤ) : ℂ) * t) *
            (if d₁ = d₂ then 3 else 0) := by
          simp_rw [hinner]
      _ = 1 := by simp; norm_num
  have hre := congr_arg Complex.re hC
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre

private lemma gProd_periodic_shift (k n : ℕ) (r : ℤ) (η : ℝ) :
    gProd k n (η + (r : ℝ) * (3 : ℝ) ^ n) = gProd k n η := by
  unfold gProd
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
  have hdiv : (η + (r : ℝ) * (3 : ℝ) ^ n) / (3 : ℝ) ^ (j + 1) =
      η / (3 : ℝ) ^ (j + 1) + ((r * (3 : ℤ) ^ (n - (j + 1)) : ℤ) : ℝ) := by
    have hsplit : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - (j + 1)) * (3 : ℝ) ^ (j + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hsplit]; push_cast; field_simp
  rw [hdiv]
  have hper : ∀ (z : ℤ) (t : ℝ), mD k (t + (z : ℝ)) = mD k t := fun z t => by
    induction z using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [show t + ((i + 1 : ℤ) : ℝ) = (t + (i : ℝ)) + 1 by push_cast; ring, mD_periodic]
      simpa using ih
    | pred i ih =>
      have := mD_periodic k (t + (-(i : ℤ) - 1 : ℤ))
      rw [show t + (-(i : ℤ) - 1 : ℤ) + 1 = t + (-(i : ℤ) : ℤ) by push_cast; ring] at this
      rw [← this, ih]
  exact hper _ _

private lemma integral_gProd_sq {k : ℕ} (hmod : k % 3 = 1) (n : ℕ) :
    ∫ ξ in (-(3 : ℝ) ^ n / 2)..((3 : ℝ) ^ n / 2), ‖gProd k n ξ‖ ^ 2 = 1 := by
  induction n with
  | zero => simp [gProd]; norm_num
  | succ n ih =>
    set L : ℝ := (3 : ℝ) ^ n
    have hcont : Continuous (fun ξ : ℝ => ‖gProd k (n + 1) ξ‖ ^ 2) :=
      ((gProd_continuous k (n + 1)).norm).pow 2
    have hsplit :
        ∫ ξ in (-(3 : ℝ) ^ (n + 1) / 2)..((3 : ℝ) ^ (n + 1) / 2), ‖gProd k (n + 1) ξ‖ ^ 2 =
        (∫ ξ in (-3 * L / 2)..(-L / 2), ‖gProd k (n + 1) ξ‖ ^ 2) +
        (∫ ξ in (-L / 2)..(L / 2), ‖gProd k (n + 1) ξ‖ ^ 2) +
        (∫ ξ in (L / 2)..(3 * L / 2), ‖gProd k (n + 1) ξ‖ ^ 2) := by
      rw [show -(3 : ℝ) ^ (n + 1) / 2 = -3 * L / 2 by simp [L, pow_succ]; ring,
          show (3 : ℝ) ^ (n + 1) / 2 = 3 * L / 2 by simp [L, pow_succ]; ring]
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hshift_m1 : ∫ ξ in (-3 * L / 2)..(-L / 2), ‖gProd k (n + 1) ξ‖ ^ 2 =
        ∫ η in (-L / 2)..(L / 2), ‖gProd k (n + 1) (η + ((-1 : ℤ) : ℝ) * L)‖ ^ 2 := by
      have := intervalIntegral.integral_comp_add_right
        (f := fun ξ : ℝ => ‖gProd k (n + 1) ξ‖ ^ 2) (a := -L / 2) (b := L / 2) (((-1 : ℤ) : ℝ) * L)
      rw [this]; congr 1 <;> (push_cast; ring)
    have hshift_p1 : ∫ ξ in (L / 2)..(3 * L / 2), ‖gProd k (n + 1) ξ‖ ^ 2 =
        ∫ η in (-L / 2)..(L / 2), ‖gProd k (n + 1) (η + ((1 : ℤ) : ℝ) * L)‖ ^ 2 := by
      have := intervalIntegral.integral_comp_add_right
        (f := fun ξ : ℝ => ‖gProd k (n + 1) ξ‖ ^ 2) (a := -L / 2) (b := L / 2) (((1 : ℤ) : ℝ) * L)
      rw [this]; congr 1 <;> (push_cast; ring)
    rw [hsplit, hshift_m1, hshift_p1]
    have hci : ∀ r : ℤ, IntervalIntegrable
        (fun η : ℝ => ‖gProd k (n + 1) (η + (r : ℝ) * L)‖ ^ 2) volume (-L / 2) (L / 2) :=
      fun r => (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (hci (-1)) (by simpa using hci 0),
        ← intervalIntegral.integral_add ((hci (-1)).add (by simpa using hci 0)) (hci 1)]
    have hcomb : ∀ η : ℝ,
        ‖gProd k (n + 1) (η + ((-1 : ℤ) : ℝ) * L)‖ ^ 2 +
        ‖gProd k (n + 1) η‖ ^ 2 +
        ‖gProd k (n + 1) (η + ((1 : ℤ) : ℝ) * L)‖ ^ 2 =
        ‖gProd k n η‖ ^ 2 := by
      intro η
      have hgp : ∀ r : ℤ, ‖gProd k (n + 1) (η + (r : ℝ) * L)‖ ^ 2 =
          ‖gProd k n η‖ ^ 2 * ‖mD k (η / (3 * L) + (r : ℝ) / 3)‖ ^ 2 := by
        intro r
        have : gProd k (n + 1) (η + (r : ℝ) * L) =
            gProd k n (η + (r : ℝ) * L) * mD k ((η + (r : ℝ) * L) / (3 : ℝ) ^ (n + 1)) := by
          unfold gProd; rw [Finset.prod_range_succ]
        rw [this, gProd_periodic_shift k n r η, norm_mul, mul_pow]
        congr 2; simp only [L, pow_succ]; field_simp
      have h0 := hgp 0; simp at h0
      rw [hgp (-1), h0, hgp 1, ← mul_add, ← mul_add]
      have hper : ‖mD k (η / (3 * L) + ((-1 : ℤ) : ℝ) / 3)‖ ^ 2 =
          ‖mD k (η / (3 * L) + (2 : ℝ) / 3)‖ ^ 2 := by
        have := mD_periodic k (η / (3 * L) + ((-1 : ℤ) : ℝ) / 3)
        rw [show η / (3 * L) + ((-1 : ℤ) : ℝ) / 3 + 1 = η / (3 * L) + (2 : ℝ) / 3 by
          push_cast; ring] at this
        rw [this]
      have hq := qmf_identity hmod (η / (3 * L))
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, zero_div, add_zero] at hq
      have hv2 : (((2 : Fin 3).val : ℕ) : ℝ) = 2 := by norm_num
      rw [hv2] at hq
      rw [hper, show (η / (3 * L) + ((1 : ℤ) : ℝ) / 3) = η / (3 * L) + 1 / 3 by norm_num]
      rw [show ‖mD k (η / (3 * L) + 2 / 3)‖ ^ 2 + ‖mD k (η / (3 * L))‖ ^ 2 +
            ‖mD k (η / (3 * L) + 1 / 3)‖ ^ 2 = 1 by linarith, mul_one]
    simp_rw [hcomb]
    exact ih

/-! ### Lemma 7 — One-Sided Plancherel via Finite Bessel & Lipschitz Riemann Bound -/

private lemma integral_fT_norm_sq_le {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ξ : ℝ => ‖fT k ξ‖ ^ 2) ∧
      ∫ ξ : ℝ, ‖fT k ξ‖ ^ 2 ≤ (volume (T k)).toReal := by
  set M := (volume (T k)).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hf_cont : Continuous (fun ξ : ℝ => ‖fT k ξ‖ ^ 2) := (fT_continuous k hk).norm.pow 2
  have hR_bound : ∀ R : ℕ, ∫ ξ in (-(R : ℝ))..(R : ℝ), ‖fT k ξ‖ ^ 2 ≤ M := by
    intro R
    have hQ_bound : ∀ Q : ℕ, k + 2 ≤ Q →
        ∫ ξ in (-(R : ℝ))..(R : ℝ), ‖fT k ξ‖ ^ 2 ≤
          M + 4 * Real.pi * (k : ℝ) * M ^ 2 * (R : ℝ) / (Q : ℝ) := by
      intro Q hQ
      have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
      have hT_sub : T k ⊆ Ico (-(Q : ℝ) / 2) ((Q : ℝ) / 2) := by
        intro x hx
        have ⟨h1, h2⟩ := T_subset_Icc k hk hx
        have hQ_cast : (k : ℝ) + 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
        exact ⟨by linarith, by linarith⟩
      let e : ℤ → ℝ → ℂ := fun m x =>
        ((Real.sqrt (Q : ℝ))⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x / Q)
      have he_cont : ∀ m : ℤ, Continuous (e m) := fun m =>
        continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).div_const _))
      have he_ortho : ∀ m₁ m₂ : ℤ,
          ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2), e m₁ x * star (e m₂ x) =
            if m₁ = m₂ then 1 else 0 := by
        intro m₁ m₂
        have hprod : ∀ x : ℝ, e m₁ x * star (e m₂ x) =
            ((Q : ℝ)⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) / Q * x) := by
          intro x
          simp only [e, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
          rw [← Complex.exp_conj]
          have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (m₂ : ℂ) * (x : ℂ) / (Q : ℂ)) =
              -2 * Real.pi * Complex.I * (m₂ : ℂ) * (x : ℂ) / (Q : ℂ) := by
            simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              map_intCast, map_natCast]; ring
          have hsq : ((Real.sqrt (Q : ℝ))⁻¹ : ℂ) * ((Real.sqrt (Q : ℝ))⁻¹ : ℂ) =
              ((Q : ℝ)⁻¹ : ℂ) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hQ_pos.le]
          rw [hconj]
          calc ((Real.sqrt (Q : ℝ))⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (x : ℂ) / (Q : ℂ)) *
                (((Real.sqrt (Q : ℝ))⁻¹ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (m₂ : ℂ) * (x : ℂ) / (Q : ℂ)))
              = (((Real.sqrt (Q : ℝ))⁻¹ : ℂ) * ((Real.sqrt (Q : ℝ))⁻¹ : ℂ)) *
                (Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (x : ℂ) / (Q : ℂ)) *
                  Complex.exp (-2 * Real.pi * Complex.I * (m₂ : ℂ) * (x : ℂ) / (Q : ℂ))) := by ring
            _ = ((Q : ℝ)⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) / Q * x) := by
                rw [hsq, ← Complex.exp_add]; congr 2; push_cast; ring
        simp_rw [hprod]
        rw [intervalIntegral.integral_const_mul]
        by_cases hmeq : m₁ = m₂
        · subst hmeq; simp only [sub_self, Int.cast_zero, mul_zero, zero_div, zero_mul,
            Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
          have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
          push_cast; field_simp [hQ0]; ring
        · rw [if_neg hmeq]
          set c : ℂ := 2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) / (Q : ℂ)
          have hc : c ≠ 0 := by
            have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
            have hm0 : ((m₁ - m₂ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmeq
            have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
            exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi0) Complex.I_ne_zero) hm0) hQ0
          rw [integral_exp_mul_complex hc]
          have hdiff_exp : Complex.exp (c * (((Q : ℝ) / 2 : ℝ) : ℂ)) =
              Complex.exp (c * ((-(Q : ℝ) / 2 : ℝ) : ℂ)) := by
            have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
            have hrel : c * (((Q : ℝ) / 2 : ℝ) : ℂ) = c * ((-(Q : ℝ) / 2 : ℝ) : ℂ) +
                ((m₁ - m₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              simp only [c]; push_cast; field_simp [hQ0]; ring
            rw [hrel, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [hdiff_exp, sub_self, zero_div, mul_zero]
      let c : ℤ → ℂ := fun m => ((Real.sqrt (Q : ℝ))⁻¹ : ℂ) * fT k ((m : ℝ) / (Q : ℝ))
      have hc_eq : ∀ m : ℤ,
          ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
            (T k).indicator (1 : ℝ → ℂ) x * star (e m x) = c m := by
        intro m
        have hsupp : ∀ x : ℝ, (T k).indicator (1 : ℝ → ℂ) x * star (e m x) =
            ((Real.sqrt (Q : ℝ))⁻¹ : ℂ) *
              (T k).indicator (fun x => Complex.exp (-2 * Real.pi * Complex.I * x * ((m : ℝ) / Q))) x := by
          intro x
          by_cases hx : x ∈ T k
          · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul, e, Complex.star_def,
              map_mul, map_inv₀, Complex.conj_ofReal]
            rw [← Complex.exp_conj]; congr 2
            simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
              Complex.conj_I, map_intCast, map_natCast]; push_cast; ring
          · simp [Set.indicator_of_notMem hx]
        simp_rw [hsupp]
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le (by linarith)]
        congr 1; unfold fT
        rw [setIntegral_congr_set (Ico_ae_eq_Ioc (a := -(Q : ℝ) / 2) (b := (Q : ℝ) / 2)).symm]
        have hcast_eq : (fun x : ℝ => (T k).indicator (fun x =>
            Complex.exp (-2 * Real.pi * Complex.I * x * ((((m : ℤ) : ℝ) : ℂ) / (Q : ℂ)))) x) =
            (fun x : ℝ => (T k).indicator (fun x =>
            Complex.exp (-2 * Real.pi * Complex.I * x * (((m : ℝ) / (Q : ℝ) : ℝ) : ℂ))) x) := by
          funext x; congr 1; funext y; congr 1
          rw [Complex.ofReal_div, Complex.ofReal_natCast]
        rw [hcast_eq]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have hx' : x ∉ T k := fun hmem => hx (hT_sub hmem)
        simp [Set.indicator_of_notMem hx']
      let F : Finset ℤ := Finset.Icc (-((Q * R : ℕ) : ℤ)) ((Q * R : ℕ) : ℤ)
      let P : ℝ → ℂ := fun x => ∑ m ∈ F, c m * e m x
      have hP_cont : Continuous P := continuous_finsetSum _ fun m _ =>
        continuous_const.mul (he_cont m)
      have hU_int : IntervalIntegrable (fun x : ℝ => (T k).indicator (1 : ℝ → ℂ) x)
          volume (-(Q : ℝ) / 2) ((Q : ℝ) / 2) := by
        refine Integrable.intervalIntegrable ?_
        rw [integrable_indicator_iff (measurableSet_T k hk)]
        exact integrableOn_const (volume_T_lt_top k hk).ne
      have hnorm_U : ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
          ‖(T k).indicator (1 : ℝ → ℂ) x‖ ^ 2 = M := by
        have hsq : ∀ x : ℝ, ‖(T k).indicator (1 : ℝ → ℂ) x‖ ^ 2 =
            (T k).indicator (fun _ => (1 : ℝ)) x := fun x => by
          by_cases hx : x ∈ T k <;> simp [Set.indicator, hx]
        simp_rw [hsq]
        rw [intervalIntegral.integral_of_le (by linarith),
            setIntegral_congr_set Ico_ae_eq_Ioc.symm]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [Set.indicator_of_notMem (fun hm => hx (hT_sub hm))]]
        rw [integral_indicator (measurableSet_T k hk)]; simp [Measure.real, M]
      have hinner_UP : ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
          (T k).indicator (1 : ℝ → ℂ) x * star (P x) = ∑ m ∈ F, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
        have hrew : ∀ x : ℝ, (T k).indicator (1 : ℝ → ℂ) x * star (P x) =
            ∑ m ∈ F, star (c m) * ((T k).indicator (1 : ℝ → ℂ) x * star (e m x)) := fun x => by
          simp only [P, Complex.star_def, map_sum, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [intervalIntegral.integral_const_mul, hc_eq m, mul_comm,
              Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro m _
          exact (hU_int.mul_continuousOn (he_cont m).star.continuousOn).const_mul (star (c m))
      have hnorm_P : ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2), P x * star (P x) =
          ∑ m ∈ F, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
        have hrew1 : ∀ x : ℝ, P x * star (P x) =
            ∑ m₁ ∈ F, ∑ m₂ ∈ F, (c m₁ * star (c m₂)) * (e m₁ x * star (e m₂ x)) := fun x => by
          simp only [P, Complex.star_def, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => by ring
        simp_rw [hrew1]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · have : ∀ m₂ ∈ F,
                ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
                  (c m₁ * star (c m₂)) * (e m₁ x * star (e m₂ x)) =
                if m₁ = m₂ then ((‖c m₁‖ ^ 2 : ℝ) : ℂ) else 0 := fun m₂ _ => by
              rw [intervalIntegral.integral_const_mul, he_ortho m₁ m₂]
              split_ifs with hmeq
              · subst hmeq; rw [mul_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · rw [mul_zero]
            rw [Finset.sum_congr rfl this]; simp [hm₁]
          · intro m₂ _
            exact (continuous_const.mul ((he_cont m₁).mul (he_cont m₂).star)).intervalIntegrable _ _
        · intro m₁ _
          exact (continuous_finsetSum _ fun m₂ _ =>
            continuous_const.mul ((he_cont m₁).mul (he_cont m₂).star)).intervalIntegrable _ _
      have hbessel : ∑ m ∈ F, ‖c m‖ ^ 2 ≤ M := by
        have hnn : 0 ≤ ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
            ‖(T k).indicator (1 : ℝ → ℂ) x - P x‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        have hC_expand : ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
            (((‖(T k).indicator (1 : ℝ → ℂ) x - P x‖ ^ 2 : ℝ) : ℂ)) =
            (M : ℂ) - ∑ m ∈ F, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
          have hexp : ∀ x : ℝ, (((‖(T k).indicator (1 : ℝ → ℂ) x - P x‖ ^ 2 : ℝ) : ℂ)) =
              (((‖(T k).indicator (1 : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ)) -
              (T k).indicator (1 : ℝ → ℂ) x * star (P x) -
              star ((T k).indicator (1 : ℝ → ℂ) x * star (P x)) +
              P x * star (P x) := by
            intro x
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
                ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            simp only [Complex.star_def, map_sub, map_mul, RingHomCompTriple.comp_apply,
              RingHom.id_apply]; ring
          simp_rw [hexp]
          have hi1 : IntervalIntegrable (fun x : ℝ => (((‖(T k).indicator (1 : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ)))
              volume (-(Q : ℝ) / 2) ((Q : ℝ) / 2) := by
            have : (fun x : ℝ => (((‖(T k).indicator (1 : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ))) =
                (fun x : ℝ => (T k).indicator (1 : ℝ → ℂ) x) := by
              ext x; by_cases hx : x ∈ T k <;> simp [Set.indicator, hx]
            rw [this]; exact hU_int
          have hi2 : IntervalIntegrable (fun x : ℝ => (T k).indicator (1 : ℝ → ℂ) x * star (P x))
              volume (-(Q : ℝ) / 2) ((Q : ℝ) / 2) :=
            hU_int.mul_continuousOn hP_cont.star.continuousOn
          have hi3 : IntervalIntegrable (fun x : ℝ => star ((T k).indicator (1 : ℝ → ℂ) x * star (P x)))
              volume (-(Q : ℝ) / 2) ((Q : ℝ) / 2) := by
            have : (fun x : ℝ => star ((T k).indicator (1 : ℝ → ℂ) x * star (P x))) =
                (fun x : ℝ => (T k).indicator (1 : ℝ → ℂ) x * P x) := by
              ext x; by_cases hx : x ∈ T k <;> simp [Set.indicator, hx]
            rw [this]; exact hU_int.mul_continuousOn hP_cont.continuousOn
          have hi4 : IntervalIntegrable (fun x : ℝ => P x * star (P x))
              volume (-(Q : ℝ) / 2) ((Q : ℝ) / 2) :=
            (hP_cont.mul hP_cont.star).intervalIntegrable _ _
          rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
              intervalIntegral.integral_sub (hi1.sub hi2) hi3,
              intervalIntegral.integral_sub hi1 hi2,
              hnorm_P, hinner_UP]
          have hstar_int : ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
              star ((T k).indicator (1 : ℝ → ℂ) x * star (P x)) =
              ∑ m ∈ F, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            rw [show (∫ x in Ioc (-(Q : ℝ) / 2) ((Q : ℝ) / 2),
                  star ((T k).indicator (1 : ℝ → ℂ) x * star (P x))) =
                star (∫ x in Ioc (-(Q : ℝ) / 2) ((Q : ℝ) / 2),
                  (T k).indicator (1 : ℝ → ℂ) x * star (P x)) from integral_conj]
            rw [← intervalIntegral.integral_of_le (by linarith), hinner_UP]
            simp
          rw [hstar_int]
          have h1R : ∫ x in (-(Q : ℝ) / 2)..((Q : ℝ) / 2),
              (((‖(T k).indicator (1 : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ)) = (M : ℂ) := by
            rw [intervalIntegral.integral_ofReal, hnorm_U]
          rw [h1R]; ring
        have hre := congr_arg Complex.re hC_expand
        rw [intervalIntegral.integral_ofReal] at hre
        simp only [Complex.ofReal_re, Complex.sub_re, Complex.re_sum] at hre
        linarith
      have hsum_f : (1 / (Q : ℝ)) * ∑ m ∈ F, ‖fT k ((m : ℝ) / Q)‖ ^ 2 ≤ M := by
        calc (1 / (Q : ℝ)) * ∑ m ∈ F, ‖fT k ((m : ℝ) / Q)‖ ^ 2
            = ∑ m ∈ F, ‖c m‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
              simp only [c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.sqrt_pos.mpr hQ_pos), mul_pow, inv_pow,
                Real.sq_sqrt hQ_pos.le]; ring
          _ ≤ M := hbessel
      -- Riemann sum upper bound on [-R, R]
      have hsub_sum : ∫ ξ in (-(R : ℝ))..(R : ℝ), ‖fT k ξ‖ ^ 2 =
          ∑ j ∈ Finset.range (2 * Q * R),
            ∫ ξ in (-(R : ℝ) + (j : ℝ) / Q)..(-(R : ℝ) + ((j + 1 : ℕ) : ℝ) / Q), ‖fT k ξ‖ ^ 2 := by
        have hpart : ∀ N : ℕ, ∫ ξ in (-(R : ℝ))..(-(R : ℝ) + (N : ℝ) / Q), ‖fT k ξ‖ ^ 2 =
            ∑ j ∈ Finset.range N,
              ∫ ξ in (-(R : ℝ) + (j : ℝ) / Q)..(-(R : ℝ) + ((j + 1 : ℕ) : ℝ) / Q), ‖fT k ξ‖ ^ 2 := by
          intro N; induction N with
          | zero => simp
          | succ N ihN =>
            rw [Finset.sum_range_succ, ← ihN,
                intervalIntegral.integral_add_adjacent_intervals
                  (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
        have := hpart (2 * Q * R)
        have hend : -(R : ℝ) + ((2 * Q * R : ℕ) : ℝ) / (Q : ℝ) = (R : ℝ) := by
          push_cast; field_simp [hQ_pos.ne']; ring
        rwa [hend] at this
      rw [hsub_sum]
      have hlip_j : ∀ j ∈ Finset.range (2 * Q * R),
          ∫ ξ in (-(R : ℝ) + (j : ℝ) / Q)..(-(R : ℝ) + ((j + 1 : ℕ) : ℝ) / Q), ‖fT k ξ‖ ^ 2 ≤
            (1 / (Q : ℝ)) * (‖fT k (((-((Q * R : ℕ) : ℤ) + (j : ℤ) : ℤ) : ℝ) / Q)‖ ^ 2 +
              2 * Real.pi * (k : ℝ) * M ^ 2 / Q) := by
        intro j _
        set m : ℤ := -((Q * R : ℕ) : ℤ) + (j : ℤ)
        have hleft : -(R : ℝ) + (j : ℝ) / Q = (m : ℝ) / Q := by
          simp only [m]; push_cast; field_simp [hQ_pos.ne']
        have hright : -(R : ℝ) + ((j + 1 : ℕ) : ℝ) / Q = (m : ℝ) / Q + 1 / Q := by
          simp only [m]; push_cast; field_simp [hQ_pos.ne']; ring
        rw [hleft, hright]
        calc ∫ ξ in ((m : ℝ) / Q)..((m : ℝ) / Q + 1 / Q), ‖fT k ξ‖ ^ 2
            ≤ ∫ _ξ in ((m : ℝ) / Q)..((m : ℝ) / Q + 1 / Q),
                (‖fT k ((m : ℝ) / Q)‖ ^ 2 + 2 * Real.pi * (k : ℝ) * M ^ 2 / Q) := by
              refine intervalIntegral.integral_mono_on (by linarith [div_pos one_pos hQ_pos])
                (hf_cont.intervalIntegrable _ _) (intervalIntegrable_const) fun ξ hξ => ?_
              have hl := norm_sq_fT_sub_le k hk ξ ((m : ℝ) / Q)
              have hdist : |ξ - (m : ℝ) / Q| ≤ 1 / Q := by
                rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.2]
              calc ‖fT k ξ‖ ^ 2
                  ≤ ‖fT k ((m : ℝ) / Q)‖ ^ 2 +
                      2 * Real.pi * (k : ℝ) * M ^ 2 * |ξ - (m : ℝ) / Q| := by
                    linarith [(abs_le.mp hl).2]
                _ ≤ ‖fT k ((m : ℝ) / Q)‖ ^ 2 +
                      2 * Real.pi * (k : ℝ) * M ^ 2 * (1 / Q) := by gcongr
                _ = ‖fT k ((m : ℝ) / Q)‖ ^ 2 + 2 * Real.pi * (k : ℝ) * M ^ 2 / Q := by ring
          _ = (1 / (Q : ℝ)) * (‖fT k ((m : ℝ) / Q)‖ ^ 2 +
                2 * Real.pi * (k : ℝ) * M ^ 2 / Q) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      calc ∑ j ∈ Finset.range (2 * Q * R), _
          ≤ ∑ j ∈ Finset.range (2 * Q * R),
              (1 / (Q : ℝ)) * (‖fT k (((-((Q * R : ℕ) : ℤ) + (j : ℤ) : ℤ) : ℝ) / Q)‖ ^ 2 +
                2 * Real.pi * (k : ℝ) * M ^ 2 / Q) := Finset.sum_le_sum hlip_j
        _ = (1 / (Q : ℝ)) * (∑ j ∈ Finset.range (2 * Q * R),
              ‖fT k (((-((Q * R : ℕ) : ℤ) + (j : ℤ) : ℤ) : ℝ) / Q)‖ ^ 2) +
              4 * Real.pi * (k : ℝ) * M ^ 2 * (R : ℝ) / (Q : ℝ) := by
            simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            congr 1; push_cast; field_simp [hQ_pos.ne']; ring
        _ ≤ (1 / (Q : ℝ)) * (∑ m ∈ F, ‖fT k ((m : ℝ) / Q)‖ ^ 2) +
              4 * Real.pi * (k : ℝ) * M ^ 2 * (R : ℝ) / (Q : ℝ) := by
            gcongr
            let ι : ℕ → ℤ := fun j => -((Q * R : ℕ) : ℤ) + (j : ℤ)
            have hinj : Set.InjOn ι (Finset.range (2 * Q * R)) := fun a _ b _ hab => by
              simp only [ι] at hab; omega
            have hmaps : (Finset.range (2 * Q * R)).image ι ⊆ F := by
              intro m hm
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
              have hj' : j < 2 * Q * R := Finset.mem_range.mp hj
              have h2QR : 2 * Q * R = Q * R + Q * R := by ring
              exact Finset.mem_Icc.mpr ⟨by simp [ι], by simp [ι]; omega⟩
            calc ∑ j ∈ Finset.range (2 * Q * R), ‖fT k ((ι j : ℝ) / Q)‖ ^ 2
                = ∑ m ∈ (Finset.range (2 * Q * R)).image ι, ‖fT k ((m : ℝ) / Q)‖ ^ 2 := by
                  rw [Finset.sum_image hinj]
              _ ≤ ∑ m ∈ F, ‖fT k ((m : ℝ) / Q)‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => sq_nonneg _
        _ ≤ M + 4 * Real.pi * (k : ℝ) * M ^ 2 * (R : ℝ) / (Q : ℝ) := by linarith
    have htend : Tendsto (fun Q : ℕ => M + 4 * Real.pi * (k : ℝ) * M ^ 2 * (R : ℝ) / (Q : ℝ))
        atTop (nhds M) := by
      have h0 : Tendsto (fun Q : ℕ => (4 * Real.pi * (k : ℝ) * M ^ 2 * (R : ℝ)) * (Q : ℝ)⁻¹)
          atTop (nhds 0) := by
        have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (4 * Real.pi * (k : ℝ) * M ^ 2 * (R : ℝ))
        rwa [mul_zero] at ht
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨k + 2, hQ_bound⟩)
  -- Monotone convergence over R : ℕ
  let F : ℕ → ℝ → ℝ≥0∞ := fun R ξ =>
    (Icc (-(R : ℝ)) (R : ℝ)).indicator (fun ξ => ENNReal.ofReal (‖fT k ξ‖ ^ 2)) ξ
  have hF_meas : ∀ R, Measurable (F R) := fun R =>
    (ENNReal.measurable_ofReal.comp hf_cont.measurable).indicator measurableSet_Icc
  have hF_mono : Monotone F := fun R₁ R₂ hle ξ => by
    by_cases hx : ξ ∈ Icc (-(R₁ : ℝ)) (R₁ : ℝ)
    · have hR12 : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hle
      have hx2 : ξ ∈ Icc (-(R₂ : ℝ)) (R₂ : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [F, hx, hx2]
    · simp [F, hx]
  have hsup : ∀ ξ : ℝ, (⨆ R : ℕ, F R ξ) = ENNReal.ofReal (‖fT k ξ‖ ^ 2) := fun ξ => by
    refine le_antisymm (iSup_le fun R => Set.indicator_le_self _ _ ξ) ?_
    obtain ⟨R, hR⟩ := exists_nat_ge |ξ|
    have hmem : ξ ∈ Icc (-(R : ℝ)) (R : ℝ) := abs_le.mp hR
    calc ENNReal.ofReal (‖fT k ξ‖ ^ 2) = F R ξ := by simp [F, hmem]
      _ ≤ ⨆ R : ℕ, F R ξ := le_iSup (fun R => F R ξ) R
  have hlint : ∫⁻ ξ : ℝ, ENNReal.ofReal (‖fT k ξ‖ ^ 2) ≤ ENNReal.ofReal M := by
    have : ∫⁻ ξ : ℝ, (⨆ R : ℕ, F R ξ) = ⨆ R : ℕ, ∫⁻ ξ : ℝ, F R ξ :=
      lintegral_iSup hF_meas hF_mono
    simp_rw [hsup] at this
    rw [this]
    refine iSup_le fun R => ?_
    dsimp only [F]
    rw [lintegral_indicator measurableSet_Icc]
    have heq := ofReal_integral_eq_lintegral_ofReal
      (hf_cont.continuousOn.integrableOn_Icc (μ := volume) (a := -(R : ℝ)) (b := (R : ℝ)))
      (Eventually.of_forall fun _ => sq_nonneg _)
    rw [← heq]
    apply ENNReal.ofReal_le_ofReal
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith)]
    exact hR_bound R
  have hint : Integrable (fun ξ : ℝ => ‖fT k ξ‖ ^ 2) := by
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp (heq.trans_le hlint)

/-! ### Lemma 8 — `volume (T k) = 1` via Dominated Convergence -/

private lemma volume_T_eq_one {k : ℕ} (h : IsTerm k) (hmod : k % 3 = 1) :
    volume (T k) = 1 := by
  have hk := h.1
  set M := (volume (T k)).toReal
  have hM1 : 1 ≤ M := by
    have := ENNReal.toReal_mono (volume_T_lt_top k hk).ne (one_le_volume_T h)
    simpa using this
  have hM_pos : 0 < M := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_fT_lower_bound h hmod
  obtain ⟨hint_f, hint_le⟩ := integral_fT_norm_sq_le hk
  let hn : ℕ → ℝ → ℝ := fun n ξ =>
    (Icc (-(3 : ℝ) ^ n / 2) ((3 : ℝ) ^ n / 2)).indicator (fun ξ => ‖gProd k n ξ‖ ^ 2) ξ
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (hn n) volume := fun n =>
    (((gProd_continuous k n).norm.pow 2).measurable.indicator measurableSet_Icc).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ ξ : ℝ, ‖hn n ξ‖ ≤ (δ ^ 2)⁻¹ * ‖fT k ξ‖ ^ 2 := fun n =>
    Eventually.of_forall fun ξ => by
      by_cases hξ : ξ ∈ Icc (-(3 : ℝ) ^ n / 2) ((3 : ℝ) ^ n / 2)
      · simp only [hn, Set.indicator_of_mem hξ, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖gProd k n ξ‖)]
        have hη : ξ / (3 : ℝ) ^ n ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
          ⟨by rw [le_div_iff₀ (by positivity)]; linarith [hξ.1],
           by rw [div_le_iff₀ (by positivity)]; linarith [hξ.2]⟩
        have hlow := hδ _ hη
        have hsc : ‖fT k ξ‖ ^ 2 = ‖gProd k n ξ‖ ^ 2 * ‖fT k (ξ / (3 : ℝ) ^ n)‖ ^ 2 := by
          rw [fT_iter_scaling hk hmod n ξ, norm_mul, mul_pow]
        have hsq_low : δ ^ 2 ≤ ‖fT k (ξ / (3 : ℝ) ^ n)‖ ^ 2 := by nlinarith
        calc ‖gProd k n ξ‖ ^ 2
            = (δ ^ 2)⁻¹ * (‖gProd k n ξ‖ ^ 2 * δ ^ 2) := by field_simp
          _ ≤ (δ ^ 2)⁻¹ * (‖gProd k n ξ‖ ^ 2 * ‖fT k (ξ / (3 : ℝ) ^ n)‖ ^ 2) := by gcongr
          _ = (δ ^ 2)⁻¹ * ‖fT k ξ‖ ^ 2 := by rw [← hsc]
      · simp only [hn, Set.indicator_of_notMem hξ, norm_zero]
        positivity
  have hlim : ∀ᵐ ξ : ℝ, Tendsto (fun n : ℕ => hn n ξ) atTop (nhds ((M ^ 2)⁻¹ * ‖fT k ξ‖ ^ 2)) :=
    Eventually.of_forall fun ξ => by
      have htend_arg : Tendsto (fun n : ℕ => ξ / (3 : ℝ) ^ n) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).inv_tendsto_atTop).const_mul ξ
      have htend_f : Tendsto (fun n : ℕ => ‖fT k (ξ / (3 : ℝ) ^ n)‖ ^ 2) atTop (nhds (M ^ 2)) := by
        have hcont_f : Continuous (fun t : ℝ => ‖fT k t‖ ^ 2) := (fT_continuous k hk).norm.pow 2
        have := (hcont_f.tendsto 0).comp htend_arg
        simpa [Function.comp_def, fT_zero k hk, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hM_pos] using this
      have hev_mem : ∀ᶠ n : ℕ in atTop, ξ ∈ Icc (-(3 : ℝ) ^ n / 2) ((3 : ℝ) ^ n / 2) := by
        have hgrow : Tendsto (fun n : ℕ => (3 : ℝ) ^ n / 2) atTop atTop :=
          Tendsto.atTop_div_const (by norm_num)
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
        filter_upwards [hgrow.eventually_ge_atTop |ξ|] with n hn
        exact ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
      have htend_q : Tendsto (fun n : ℕ => ‖fT k ξ‖ ^ 2 / ‖fT k (ξ / (3 : ℝ) ^ n)‖ ^ 2)
          atTop (nhds (‖fT k ξ‖ ^ 2 / M ^ 2)) :=
        tendsto_const_nhds.div htend_f (by positivity)
      rw [show (M ^ 2)⁻¹ * ‖fT k ξ‖ ^ 2 = ‖fT k ξ‖ ^ 2 / M ^ 2 by ring]
      refine htend_q.congr' ?_
      filter_upwards [hev_mem, htend_f.eventually_ne (by positivity)] with n hmem hne
      simp only [hn, Set.indicator_of_mem hmem]
      have hsc : ‖fT k ξ‖ ^ 2 = ‖gProd k n ξ‖ ^ 2 * ‖fT k (ξ / (3 : ℝ) ^ n)‖ ^ 2 := by
        rw [fT_iter_scaling hk hmod n ξ, norm_mul, mul_pow]
      rw [hsc, mul_div_cancel_right₀ _ hne]
  have hdct := tendsto_integral_of_dominated_convergence
    (fun ξ : ℝ => (δ ^ 2)⁻¹ * ‖fT k ξ‖ ^ 2) hmeas (hint_f.const_mul _) hbound hlim
  have hconst : ∀ n : ℕ, ∫ ξ : ℝ, hn n ξ = 1 := fun n => by
    simp only [hn]
    rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) n])]
    exact integral_gProd_sq hmod n
  simp_rw [hconst] at hdct
  have heq_one : (M ^ 2)⁻¹ * ∫ ξ : ℝ, ‖fT k ξ‖ ^ 2 = 1 := by
    have h1 := tendsto_nhds_unique hdct tendsto_const_nhds
    rwa [integral_const_mul] at h1
  have hM_le : M ≤ 1 := by
    have : 1 ≤ (M ^ 2)⁻¹ * M := by
      calc (1 : ℝ) = (M ^ 2)⁻¹ * ∫ ξ : ℝ, ‖fT k ξ‖ ^ 2 := heq_one.symm
        _ ≤ (M ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left hint_le (by positivity)
    have : 1 ≤ M⁻¹ := by
      have : (M ^ 2)⁻¹ * M = M⁻¹ := by field_simp
      linarith
    have := mul_le_mul_of_nonneg_left this hM_pos.le
    rw [mul_one, mul_inv_cancel₀ hM_pos.ne'] at this
    exact this
  have hM_eq : M = 1 := le_antisymm hM_le hM1
  rw [← ENNReal.ofReal_toReal (volume_T_lt_top k hk).ne, show (volume (T k)).toReal = M from rfl,
      hM_eq, ENNReal.ofReal_one]

/-! ### Lemma 9 — `H1_int_fin`: Every Integer Has a Finite Expansion -/

/-- **Lemma 9 (`H1_int_fin`)**: Every integer belongs to `S k`. -/
theorem H1_int_fin (k : ℕ) (h : IsTerm k) (c : ℤ) : c ∈ S k := by
  have hk := h.1
  have hmod := H1_mod3 k h
  have hvol := volume_T_eq_one h hmod
  have hge1 : ∀ x : ℝ, 1 ≤ Mfn k x := fun x => by
    obtain ⟨s, _, hs⟩ := covering_of_isTerm h x
    have hmem : x + ((-s : ℤ) : ℝ) ∈ T k := by
      rw [Int.cast_neg, ← sub_eq_add_neg]; exact hs
    have : (T k).indicator (1 : ℝ → ℝ≥0∞) (x + ((-s : ℤ) : ℝ)) = 1 :=
      Set.indicator_of_mem hmem 1
    calc (1 : ℝ≥0∞) = (T k).indicator (1 : ℝ → ℝ≥0∞) (x + ((-s : ℤ) : ℝ)) := this.symm
      _ ≤ Mfn k x := ENNReal.le_tsum (-s)
  have hzero : ∫⁻ x in Ico (0 : ℝ) 1, (Mfn k x - 1) = 0 := by
    rw [lintegral_sub measurable_const (by simp [Real.volume_Ico]) (Eventually.of_forall hge1),
        lintegral_Mfn_Ico k hk, hvol]
    simp [Real.volume_Ico]
  have hae_Ico : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), Mfn k x = 1 := by
    have := (lintegral_eq_zero_iff ((measurable_Mfn k hk).sub measurable_const)).mp hzero
    filter_upwards [this] with x hx
    exact le_antisymm (tsub_eq_zero_iff_le.mp hx) (hge1 x)
  have hae_R : ∀ᵐ x : ℝ, Mfn k x = 1 := by
    rw [ae_iff]
    have hcov : {x : ℝ | Mfn k x ≠ 1} ⊆ ⋃ m : ℤ,
        (fun y : ℝ => y + (m : ℝ)) '' (Ico (0 : ℝ) 1 ∩ {y : ℝ | Mfn k y ≠ 1}) := by
      intro x hx
      have hper : ∀ (z : ℤ) (t : ℝ), Mfn k (t + (z : ℝ)) = Mfn k t := fun z t => by
        induction z using Int.induction_on with
        | zero => simp
        | succ i ih =>
          rw [show t + ((i + 1 : ℤ) : ℝ) = (t + (i : ℝ)) + 1 by push_cast; ring, Mfn_periodic]
          simpa using ih
        | pred i ih =>
          have := Mfn_periodic k (t + (-(i : ℤ) - 1 : ℤ))
          rw [show t + (-(i : ℤ) - 1 : ℤ) + 1 = t + (-(i : ℤ) : ℤ) by push_cast; ring] at this
          rw [← this, ih]
      refine mem_iUnion.mpr ⟨⌊x⌋, x - ⌊x⌋, ⟨⟨by linarith [Int.floor_le x],
        by linarith [Int.lt_floor_add_one x]⟩, ?_⟩, by ring⟩
      intro heq
      apply hx
      rw [show x = (x - ⌊x⌋) + (⌊x⌋ : ℝ) by ring, hper, heq]
    refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
    have hnull0 : volume (Ico (0 : ℝ) 1 ∩ {y : ℝ | Mfn k y ≠ 1}) = 0 := by
      rw [ae_iff] at hae_Ico
      simpa [Measure.restrict_apply', measurableSet_Ico, Set.inter_comm] using hae_Ico
    have heq_img : (fun y : ℝ => y + (m : ℝ)) '' (Ico (0 : ℝ) 1 ∩ {y : ℝ | Mfn k y ≠ 1}) =
        (fun z : ℝ => z + (-(m : ℝ))) ⁻¹' (Ico (0 : ℝ) 1 ∩ {y : ℝ | Mfn k y ≠ 1}) := by
      ext z; simp only [mem_image, mem_preimage]; constructor
      · rintro ⟨y, hy, rfl⟩; convert hy using 1; ring
      · intro hz; exact ⟨z + (-(m : ℝ)), hz, by ring⟩
    rw [heq_img, measure_preimage_add_right, hnull0]
  have hdisj_ae : ∀ a b : ℤ, a ≠ b →
      volume (((fun y : ℝ => y + (a : ℝ)) '' T k) ∩ ((fun y : ℝ => y + (b : ℝ)) '' T k)) = 0 := by
    intro a b hab
    refine measure_mono_null (t := {x : ℝ | Mfn k x ≠ 1}) ?_ (ae_iff.mp hae_R)
    rintro x ⟨⟨ya, hya, rfl⟩, ⟨yb, hyb, hybe⟩⟩
    intro hM1
    have h1 : (T k).indicator (1 : ℝ → ℝ≥0∞) (ya + (a : ℝ) + ((-a : ℤ) : ℝ)) = 1 := by
      have : ya + (a : ℝ) + ((-a : ℤ) : ℝ) = ya := by push_cast; ring
      rw [this]; simp [Set.indicator, hya]
    have h2 : (T k).indicator (1 : ℝ → ℝ≥0∞) (ya + (a : ℝ) + ((-b : ℤ) : ℝ)) = 1 := by
      have : ya + (a : ℝ) + ((-b : ℤ) : ℝ) = yb := by push_cast; linarith
      rw [this]; simp [Set.indicator, hyb]
    have hle2 : (2 : ℝ≥0∞) ≤ Mfn k (ya + (a : ℝ)) := by
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ = (T k).indicator (1 : ℝ → ℝ≥0∞) (ya + (a : ℝ) + ((-a : ℤ) : ℝ)) +
            (T k).indicator (1 : ℝ → ℝ≥0∞) (ya + (a : ℝ) + ((-b : ℤ) : ℝ)) := by rw [h1, h2]
        _ = ∑ m ∈ ({-a, -b} : Finset ℤ),
              (T k).indicator (1 : ℝ → ℝ≥0∞) (ya + (a : ℝ) + (m : ℝ)) := by
            rw [Finset.sum_pair (by omega)]
        _ ≤ Mfn k (ya + (a : ℝ)) := ENNReal.sum_le_tsum _
    rw [hM1] at hle2
    norm_num at hle2
  by_contra hc_not
  have hcov_c : (fun y : ℝ => y + (c : ℝ)) '' T k ⊆
      ⋃ s : S k, ((fun y : ℝ => y + (c : ℝ)) '' T k) ∩ ((fun y : ℝ => y + (s.val : ℝ)) '' T k) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := covering_of_isTerm h x
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hx, x - (s : ℝ), hxs, by ring⟩
  have hvol_c : volume ((fun y : ℝ => y + (c : ℝ)) '' T k) = 1 := by
    have : (fun y : ℝ => y + (c : ℝ)) '' T k = (fun z : ℝ => z + (-(c : ℝ))) ⁻¹' T k := by
      ext z; simp only [mem_image, mem_preimage]; constructor
      · rintro ⟨y, hy, rfl⟩; convert hy using 1; ring
      · intro hz; exact ⟨z + (-(c : ℝ)), hz, by ring⟩
    rw [this, measure_preimage_add_right, hvol]
  have hle0 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = volume ((fun y : ℝ => y + (c : ℝ)) '' T k) := hvol_c.symm
      _ ≤ volume (⋃ s : S k,
            ((fun y : ℝ => y + (c : ℝ)) '' T k) ∩ ((fun y : ℝ => y + (s.val : ℝ)) '' T k)) :=
          measure_mono hcov_c
      _ ≤ ∑' s : S k,
            volume (((fun y : ℝ => y + (c : ℝ)) '' T k) ∩ ((fun y : ℝ => y + (s.val : ℝ)) '' T k)) :=
          measure_iUnion_le _
      _ = 0 :=
          ENNReal.tsum_eq_zero.mpr fun s =>
            hdisj_ae c s.val (fun heq => hc_not (heq ▸ s.property))
  exact not_le_of_gt zero_lt_one hle0

/-! ### Lemma 10 — Equivalent `R1.H1` List Form, Orbit Form, and `k % 6 = 1` Corollary -/

private lemma exists_list_of_eval_sum (k N : ℕ) (e : Fin N → Fin 3) :
    ∃ digits : List ℤ,
      (∀ d ∈ digits, d = 0 ∨ d = 1 ∨ d = -(k : ℤ)) ∧
      digits.foldr (fun d t => d + 3 * t) 0 =
        ∑ i : Fin N, digitVal k (e i) * (3 : ℤ) ^ (N - 1 - i.val) := by
  induction N with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ N ih =>
    obtain ⟨ds, hds, hval⟩ := ih (fun i => e i.castSucc)
    refine ⟨digitVal k (e (Fin.last N)) :: ds, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact digitVal_mem k _
      · exact hds d hmem
    · simp only [List.foldr_cons, hval, Fin.sum_univ_castSucc, Fin.val_last,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      rw [Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : N - i.val = (N - 1 - i.val) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ]
      ring

/-- **Target `R1.H1` (exact match to `OMA.R_oeis_a110081_R1.H1`)**. -/
theorem H1_list : ∀ k : ℕ, IsTerm k → ∀ x : ℤ, ∃ digits : List ℤ,
    (∀ d ∈ digits, d = 0 ∨ d = 1 ∨ d = -(k : ℤ)) ∧
    digits.foldr (fun d t => d + 3 * t) 0 = x := by
  intro k h x
  obtain ⟨N, e, hx⟩ := H1_int_fin k h x
  obtain ⟨digits, hd, hval⟩ := exists_list_of_eval_sum k N e
  exact ⟨digits, hd, hval.trans hx.symm⟩

private lemma step_digit_removal {k d t : ℤ} (hk : k % 3 = 1)
    (hd : d = 0 ∨ d = 1 ∨ d = -k) :
    (if (d + 3 * t) % 3 = 2 then (d + 3 * t + k) / 3 else (d + 3 * t) / 3) = t := by
  rcases hd with rfl | rfl | rfl <;> split <;> omega

/-- Orbit termination form of `H1`. -/
theorem H1_orbit (k : ℕ) (h : IsTerm k) (c : ℤ) :
    ∃ N : ℕ, (step k)^[N] c = 0 := by
  have hmod : (k : ℤ) % 3 = 1 := by exact_mod_cast H1_mod3 k h
  obtain ⟨digits, hd, hval⟩ := H1_list k h c
  have hhit : ∀ (ds : List ℤ), (∀ d ∈ ds, d = 0 ∨ d = 1 ∨ d = -(k : ℤ)) →
      (step k)^[ds.length] (ds.foldr (fun d t => d + 3 * t) 0) = 0 := by
    intro ds; induction ds with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hds
      have hd' := hds d (by simp)
      simp only [List.length_cons, List.foldr_cons, Function.iterate_succ_apply]
      change (step k)^[ds.length]
        (if (d + 3 * ds.foldr (fun d t => d + 3 * t) 0) % 3 = 2
          then (d + 3 * ds.foldr (fun d t => d + 3 * t) 0 + (k : ℤ)) / 3
          else (d + 3 * ds.foldr (fun d t => d + 3 * t) 0) / 3) = 0
      rw [step_digit_removal hmod hd']
      exact ih (fun d' hm => hds d' (List.mem_cons_of_mem _ hm))
  exact ⟨digits.length, hval ▸ hhit digits hd⟩

/-- **Mod-6 Corollary (`H1_mod6`)**: Every term `k` of OEIS A110081 satisfies `k % 6 = 1`. -/
theorem H1_mod6 (k : ℕ) (h : IsTerm k) : k % 6 = 1 := by
  have h3 := H1_mod3 k h
  have hk := h.1
  by_contra h6
  have h4 : k % 6 = 4 := by omega
  have hfix : step k ((k / 2 : ℕ) : ℤ) = ((k / 2 : ℕ) : ℤ) := by
    unfold step
    have hmod2 : ((k / 2 : ℕ) : ℤ) % 3 = 2 := by omega
    rw [if_pos hmod2]; omega
  obtain ⟨N, hN⟩ := H1_orbit k h ((k / 2 : ℕ) : ℤ)
  rw [Function.iterate_fixed hfix N] at hN
  omega

end OEIS_A110081_H1

theorem OMA.solution : OMA.R_oeis_a110081_R2.H1 := by
  intro k _ hk
  have hk' : OEIS_A110081_H1.IsTerm k := hk
  exact ⟨OEIS_A110081_H1.H1_mod6 k hk', OEIS_A110081_H1.H1_list k hk'⟩
