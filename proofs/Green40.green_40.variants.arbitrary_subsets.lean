import FormalConjectures.GreensOpenProblems.«40»

-- Credit: @laurencedeclan
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green40.green_40.lean (via LTS Wiki)

/-
# A negative answer to Green 40 (arbitrary subsets variant)

Combines the upstream inequality `Green40.green_40.f_tilde_le_f` (`f_tilde r ≤ f r`)
with the exact covering-density theorem `Green40.f j = 1` for all `j` (reused from
the merged proof of `Green40.green_40` via LTS Wiki) to deduce `f_tilde r ≤ 1` for all `r`,
disproving `Tendsto f_tilde atTop (𝓝 ⊤)`.
-/

namespace Green40Research

open Finset

/-- Each target is a sum of exactly `r` columns with distinct indices. The columns
themselves may repeat. -/
def ExactCover {I G : Type*} [AddCommMonoid G] (r : ℕ) (column : I → G) : Prop :=
  ∀ g : G, ∃ pick : Fin r ↪ I, ∑ j, column (pick j) = g

/-- Replace each tagged column by one column per field element. -/
def liftColumn {I G F : Type*} [Field F] (r : ℕ) (tag : I → G) (address : I → F)
    (p : I × F) : G × (Fin r → F) :=
  (tag p.1, fun j => p.2 * address p.1 ^ (j : ℕ))

/-- Interpolate every tail above one specified base representation. -/
theorem lifted_hit {r : ℕ} {I G F : Type*} [AddCommMonoid G] [Field F]
    (tag : I → G) (address : I → F) (ha : Function.Injective address)
    {g : G} (pick : Fin r ↪ I) (hpick : ∑ j, tag (pick j) = g) (z : Fin r → F) :
    ∃ p : Fin r ↪ I × F, ∑ j, liftColumn r tag address (p j) = (g,z) := by
  classical
  let v := fun i => address (pick i)
  let A := Matrix.vandermonde v
  have hdet : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (ha.comp pick.injective)
  let x : Fin r → F := Matrix.vecMul z A⁻¹
  have hx : Matrix.vecMul x A = z := by
    dsimp [x]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one]
  let pick' : Fin r ↪ I × F :=
    ⟨fun j => (pick j, x j), fun _ _ hh => pick.injective (congrArg Prod.fst hh)⟩
  refine ⟨pick', Prod.ext ?_ ?_⟩
  · change (AddMonoidHom.fst G (Fin r → F)) (∑ j, liftColumn r tag address (pick' j)) = g
    rw [map_sum]
    exact hpick
  · change (AddMonoidHom.snd G (Fin r → F)) (∑ j, liftColumn r tag address (pick' j)) = z
    rw [map_sum]
    funext j
    rw [Finset.sum_apply]
    exact congrFun hx j

/-- Distinct interpolation addresses allow every new coordinate to be prescribed. -/
theorem lifted_cover {r : ℕ} {I G F : Type*} [AddCommMonoid G] [Field F]
    (tag : I → G) (address : I → F) (ha : Function.Injective address)
    (h : ExactCover r tag) : ExactCover r (liftColumn r tag address) := by
  classical
  rintro ⟨g, z⟩
  obtain ⟨pick, hpick⟩ := h g
  exact lifted_hit tag address ha pick hpick z

end Green40Research

/- Covering densities of binary codes constructed from exact-weight templates. -/

namespace Green40Research

open Finset Filter Green40
open scoped ENNReal Pointwise Topology

theorem ExactCover.reindex {I J G : Type*} [AddCommMonoid G] {r : ℕ}
    {column : I → G} (h : ExactCover r column) (e : I ≃ J) :
    ExactCover r (column ∘ e.symm) := by
  intro g
  obtain ⟨p, hp⟩ := h g
  exact ⟨p.trans e.toEmbedding, by simpa using hp⟩

noncomputable def syndrome {n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (column : Fin n → G) : (Fin n → ZMod 2) →ₗ[ZMod 2] G :=
  ∑ i, (LinearMap.proj i).smulRight (column i)

theorem syndrome_apply {n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (column : Fin n → G) (v : Fin n → ZMod 2) :
    syndrome column v = ∑ i, v i • column i := by
  simp [syndrome, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem small_preimage {n r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {column : Fin n → G} (h : ExactCover r column) (g : G) :
    ∃ v, hammingNorm v ≤ r ∧ syndrome column v = g := by
  classical
  obtain ⟨pick, hpick⟩ := h g
  let S := univ.map pick
  let v : Fin n → ZMod 2 := fun i => if i ∈ S then 1 else 0
  refine ⟨v, ?_, ?_⟩
  · have hc := Finset.card_image_le (f := (pick : Fin r → Fin n)) (s := Finset.univ)
    simpa [v, hammingNorm, Finset.filter_mem_eq_inter, S] using hc
  · rw [syndrome_apply]
    calc ∑ i, v i • column i = ∑ i ∈ S, column i := by
           simp [v, ite_smul]
         _ = g := by simpa [S] using hpick

theorem code_from_template {n r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {column : Fin n → G} (h : ExactCover r column) :
    ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2), IsCoveringSubspace n r V ∧
      Nat.card V * Nat.card G = 2 ^ n := by
  classical
  let P := syndrome column
  have hs : Function.Surjective P := fun g => by
    obtain ⟨v, _, hv⟩ := small_preimage h g
    exact ⟨v, hv⟩
  refine ⟨P.ker, Set.eq_univ_of_forall (fun x => ?_), ?_⟩
  · obtain ⟨v, hnorm, hv⟩ := small_preimage h (P x)
    exact Set.mem_add.mpr ⟨x - v, by
      change P (x - v) = 0
      rw [map_sub, show P v = P x from hv, sub_self], v, hnorm, sub_add_cancel _ _⟩
  · have ho := Submodule.card_eq_card_quotient_mul_card P.ker
    rw [Nat.card_congr (P.quotKerEquivOfSurjective hs).toEquiv] at ho
    simpa [Nat.card_fun] using ho.symm

/-- The support map counts binary words of weight at most `r`. The binomial
bound follows the counting argument in Anatolii Horodnyk's proof of the
fixed-radius upper bound for Green 40 (Apache 2.0, revision 5da9642). -/
theorem ball_factorial_le (n r : ℕ) :
    Nat.card (hammingBall n r) * r.factorial ≤ (n + r) ^ r := by
  classical
  let T : Finset (Finset (Fin n)) :=
    (range (r + 1)).biUnion fun k => powersetCard k univ
  let supp (x : hammingBall n r) : T :=
    ⟨univ.filter (fun i => x.val i ≠ 0), by
      simp only [T, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
      exact ⟨_, Nat.lt_succ_of_le x.property, rfl⟩⟩
  have hinj : Function.Injective supp := by
    intro x y h
    apply Subtype.ext
    funext i
    have hw := congrArg (fun a : T => i ∈ a.val) h
    simp [supp] at hw
    have hone (b : ZMod 2) (hb : b ≠ 0) : b = 1 := by
      fin_cases b
      · exact (hb rfl).elim
      · rfl
    by_cases hx : x.val i = 0
    · have hy : y.val i = 0 := by
        by_contra hy
        exact hw.mpr hy hx
      exact hx.trans hy.symm
    · exact (hone _ hx).trans (hone _ (hw.mp hx)).symm
  have hball : Nat.card (hammingBall n r) ≤ ∑ k ∈ range (r + 1), n.choose k := by
    calc Nat.card (hammingBall n r) ≤ Nat.card T := Nat.card_le_card_of_injective supp hinj
         _ = T.card := by simp
         _ ≤ ∑ k ∈ range (r + 1), (powersetCard k (univ : Finset (Fin n))).card :=
           card_biUnion_le
         _ = _ := by simp
  have hsum : (∑ k ∈ range (r + 1), n.choose k) ≤ (n + r).choose r := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_le_sum
    intro k hk
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le _ _))
  calc Nat.card (hammingBall n r) * r.factorial ≤ (n + r).choose r * r.factorial :=
         Nat.mul_le_mul_right _ (hball.trans hsum)
       _ = (n + r).descFactorial r := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
       _ ≤ (n + r) ^ r := Nat.descFactorial_le_pow _ _

theorem finite_density_bound {n r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Finite G] {column : Fin n → G} (h : ExactCover r column) :
    minDensity n r ≤ ENNReal.ofReal (((n : ℝ) + r) ^ r / (r.factorial * (Nat.card G : ℝ))) := by
  obtain ⟨V, hV, hcard⟩ := code_from_template h
  have hVpos : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  have hGpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hcard' : (Nat.card V : ℝ) * Nat.card G = 2 ^ n := by exact_mod_cast hcard
  have hv : (Nat.card (hammingBall n r) : ℝ) * r.factorial ≤ ((n : ℝ) + r) ^ r := by
    exact_mod_cast ball_factorial_le n r
  calc minDensity n r ≤ (Nat.card V : ℝ≥0∞) * Nat.card (hammingBall n r) / 2 ^ n :=
         iInf₂_le V hV
       _ = ENNReal.ofReal ((Nat.card V : ℝ) * Nat.card (hammingBall n r) / 2 ^ n) := by
         rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
         simp
       _ ≤ _ := ENNReal.ofReal_le_ofReal (by
         rw [← hcard']
         field_simp
         nlinarith [mul_nonneg (sub_nonneg.mpr hv) (mul_nonneg hVpos.le hGpos.le)])

/-- The lifted field with `2^m` elements supplies a code of length `d * 2^m`. -/
theorem lifted_density_bound {r d : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Finite G] {tag : Fin d → G} (h : ExactCover r tag) {m : ℕ}
    (hm : m ≠ 0) (hd : d ≤ 2 ^ m) :
    minDensity (d * 2 ^ m) r ≤ ENNReal.ofReal
      (((d : ℝ) + (r : ℝ) / 2 ^ m) ^ r / (r.factorial * (Nat.card G : ℝ))) := by
  classical
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm
  have hd' : Fintype.card (Fin d) ≤ Fintype.card F := by simpa [hc] using hd
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hd'
  let e : (Fin d × F) ≃ Fin (d * 2 ^ m) :=
    Fintype.equivFinOfCardEq (by simp [hc])
  have hbound := finite_density_bound ((lifted_cover tag a a.injective h).reindex e)
  have hc' : Nat.card (G × (Fin r → F)) = Nat.card G * (2 ^ m) ^ r := by
    simp [Nat.card_prod, hc]
  rw [hc'] at hbound
  apply hbound.trans
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hq : (2 : ℝ) ^ m ≠ 0 := by positivity
  apply le_of_eq
  rw [show (d : ℝ) + r / 2 ^ m = (d * 2 ^ m + r) / 2 ^ m by field_simp, div_pow]
  field_simp

/-- A single finite exact-weight template bounds the original length-liminf. -/
theorem f_le_template_score {r d : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Finite G] {tag : Fin d → G} (h : ExactCover r tag) (hd : 0 < d) :
    f r ≤ ENNReal.ofReal ((d : ℝ) ^ r / (r.factorial * (Nat.card G : ℝ))) := by
  let L : ℕ → ℕ := fun m => d * 2 ^ m
  let b : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal
    (((d : ℝ) + (r : ℝ) / 2 ^ m) ^ r / (r.factorial * (Nat.card G : ℝ)))
  have hq : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hn : Tendsto L atTop atTop := by
    apply tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ hd) hq
  have he : (minDensity · r) ∘ L ≤ᶠ[atTop] b := by
    filter_upwards [eventually_ge_atTop 1, hq.eventually_ge_atTop d] with m hm hm'
    exact lifted_density_bound h (by omega) hm'
  have hqr : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun m : ℕ => (r : ℝ) / 2 ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hqr
  have hc : Tendsto (fun m : ℕ => (d : ℝ) + (r : ℝ) / 2 ^ m) atTop (𝓝 (d : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (d : ℝ))).add ht
  have hb : Tendsto b atTop (𝓝 (ENNReal.ofReal ((d : ℝ) ^ r /
      (r.factorial * (Nat.card G : ℝ))))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hc.pow r).div_const _)
  calc f r ≤ liminf ((minDensity · r) ∘ L) atTop := hn.liminf_le_liminf_comp
       _ ≤ liminf b atTop := liminf_le_liminf he
       _ = _ := hb.liminf_eq

end Green40Research

/- Finite shells and a common bank for arbitrary missing heads. -/

namespace Green40Leaders
open Finset
variable {G : Type*} [AddCommGroup G]

def total {I : Type*} (tag : I → G) (S : Finset I) : G := ∑ i ∈ S, tag i
end Green40Leaders

namespace Green40HoleShadow
open Finset Green40Leaders
variable {I G : Type*} [Fintype I] [DecidableEq G] [AddCommGroup G]

noncomputable def shell (t : I → G) (r : ℕ) : Finset G :=
  ((univ : Finset I).powersetCard r).image (total t)
end Green40HoleShadow

namespace Green40RepairGlobalThree
open Finset Green40Leaders Green40HoleShadow
variable {I G : Type*} [Fintype I] [DecidableEq G] [AddCommGroup G]

theorem shell_mem (t : I → G) (k : ℕ) (y : G) :
    y ∈ shell t k ↔ ∃ S : Finset I, S.card = k ∧ total t S = y := by
  simp only [shell,mem_image,mem_powersetCard,subset_univ,true_and]
end Green40RepairGlobalThree

namespace Green40PairDrop
open Green40Research
variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] {r : ℕ}

/-- Reindex an arbitrary repaired template without changing cardinalities. -/
theorem finite_tag {I : Type} [Fintype I] {t : I → G} (cv : ExactCover r t) :
    ∃ u : ℕ, ∃ v : Fin (Fintype.card I) → Fin u → ZMod 2,
      ExactCover r v ∧ 2^u = Fintype.card G := by
  classical
  let e := Fintype.equivFin I
  let u := Module.finrank (ZMod 2) G
  let b : G ≃ₗ[ZMod 2] (Fin u → ZMod 2) := (Module.finBasis (ZMod 2) G).equivFun
  refine ⟨u,fun i => b (t (e.symm i)),?_,?_⟩
  · intro y
    obtain ⟨p,hp⟩ := (cv.reindex e) (b.symm y)
    refine ⟨p,?_⟩
    simpa only [map_sum, Function.comp_apply, LinearEquiv.apply_symm_apply] using congrArg b hp
  · simpa using (Fintype.card_congr b.toEquiv).symm

end Green40PairDrop

namespace Green40Shared
open Finset Green40Research Green40Leaders Green40HoleShadow Green40RepairGlobalThree
open scoped Classical
variable {H I : Type} [AddCommGroup H] [Fintype I]

theorem shell_pick (w : I → H) (k : ℕ) (y : H) :
    y ∈ shell w k ↔ ∃ p : Fin k ↪ I, ∑ i, w (p i) = y := by
  constructor
  · intro h
    obtain ⟨S,sc,sh⟩ := (shell_mem ..).mp h
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using sc)).symm
    refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
    exact (e.sum_comp (fun x : S => w x.1)).trans ((sum_attach S w).trans sh)
  · rintro ⟨pick,hp⟩
    exact (shell_mem ..).mpr ⟨univ.map pick,by simp,by simpa [total] using hp⟩

theorem exact_shell (w : I → H) (k : ℕ) :
    ExactCover k w ↔ ∀ y, y ∈ shell w k :=
  forall_congr' fun y => (shell_pick w k y).symm

abbrev Block (l m : ℕ) := Fin l × (Fin m → ZMod 2)

theorem add_rows {J : Type} [Fintype J] {u : I → H} {v : J → H}
    {j l : ℕ} {x y : H} (old : x ∈ shell u j) (new : y ∈ shell v l) :
    x+y ∈ shell (Sum.elim u v) (j+l) := by
  obtain ⟨A,ha,rfl⟩ := (shell_mem ..).mp old
  obtain ⟨B,hb,rfl⟩ := (shell_mem ..).mp new
  let a : I ↪ I ⊕ J := Function.Embedding.inl
  let b : J ↪ I ⊕ J := Function.Embedding.inr
  have sep : Disjoint (A.map a) (B.map b) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hi
    obtain ⟨k,_,eq⟩ := mem_map.mp hj
    exact Sum.inr_ne_inl eq
  refine (shell_mem ..).mpr ⟨A.map a ∪ B.map b,?_,?_⟩
  · rw [card_union_of_disjoint sep,card_map,card_map,ha,hb]
  · rw [total,sum_union sep,sum_map,sum_map]
    rfl

variable [Fintype H] {l m : ℕ} [Module (ZMod 2) H]

/-- Use the binary coordinates of the desired element, divided into
l chunks of at most m bits. -/
theorem block_cover (space : Fintype.card H ≤ 2^(l*m)) :
    ∃ f : Block l m → H, ExactCover l f := by
  let a := Module.finrank (ZMod 2) H
  let e : H ≃ₗ[ZMod 2] (Fin a → ZMod 2) := (Module.finBasis (ZMod 2) H).equivFun
  have card : Fintype.card H = 2^a := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr e.toEquiv
  have dim := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (card.symm.le.trans space)
  obtain ⟨ix⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin a) (β:=Fin l × Fin m) (by
    simpa only [Fintype.card_prod,Fintype.card_fin] using dim)
  let f : Block l m → H := fun p =>
    e.symm (fun t => if (ix t).1 = p.1 then p.2 (ix t).2 else 0)
  refine ⟨f,?_⟩
  intro y
  let X := Function.extend ix (e y) (fun _ => 0)
  let pick : Fin l ↪ Block l m := ⟨fun i => (i,fun z => X (i,z)),
    fun _ _ eq => congrArg Prod.fst eq⟩
  refine ⟨pick,e.injective ?_⟩
  rw [map_sum]
  funext t
  simp only [Finset.sum_apply,f,LinearEquiv.apply_symm_apply,pick]
  change (∑ i : Fin l, if (ix t).1 = i then X (i,(ix t).2) else 0) = e y t
  rw [sum_ite_eq,if_pos (mem_univ _)]
  exact ix.injective.extend_apply _ _ t

variable {L j r N : ℕ}

theorem dyadic_room (jp : 1 ≤ j) (lp : 0 < L) (small : (4*r^2*j)^j*L ≤ N^j) :
    ∃ m : ℕ, L ≤ 2^(j*m) ∧ 2*r^2*(j*2^m) ≤ N := by
  have poss : ∃ m : ℕ, L ≤ 2^(j*m) := by
    refine ⟨L,(Nat.lt_two_pow_self (n:=L)).le.trans ?_⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left L jp)
  refine ⟨Nat.find poss,Nat.find_spec poss,?_⟩
  apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
  cases h : Nat.find poss with
  | zero =>
    refine le_trans ?_ small
    rw [pow_zero,mul_one]
    exact (Nat.pow_le_pow_left (show 2*r^2*j ≤ 4*r^2*j by
      nlinarith [Nat.zero_le (r^2*j)]) j).trans (Nat.le_mul_of_pos_right _ lp)
  | succ k =>
    have less : 2^(j*k) < L := lt_of_not_ge (Nat.find_min poss (by omega : k < Nat.find poss))
    rw [pow_succ 2 k,show 2*r^2*(j*(2^k*2)) = 4*r^2*j*2^k by ring,mul_pow,← pow_mul,mul_comm k]
    exact (Nat.mul_le_mul_left _ less.le).trans small

end Green40Shared

/- An arbitrary finite family of heads, with unrestricted binary tails.
The first block encodes the chosen head and a small part of its tail.
Every other block is reused across all heads. -/
namespace Green40Record.RFTail
open Finset Green40Research Green40Leaders Green40Shared Green40HoleShadow
  Green40RepairGlobalThree
open scoped Classical
noncomputable section
variable {H I : Type} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H] [Fintype I]
  {u : I → H} {V : Submodule (ZMod 2) H} {x : H} {r j M L : ℕ}
local instance (priority := 2000) {X Y : Type} : DecidableEq (X × Y) :=
  fun x y => Classical.propDecidable (x=y)

variable {B : Finset H} {T : Type} [AddCommGroup T] [Module (ZMod 2) T] [Fintype T]
    {a m b : ℕ}

abbrev Bits (b : ℕ) := Fin b → ZMod 2
abbrev Bank (B : Finset H) (j a b : ℕ) := ((↥B × Bits b) ⊕ Block (j-1) a)

theorem space_equiv {X Y : Type} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
    (sz : Fintype.card X = Fintype.card Y) : Nonempty (X ≃ₗ[ZMod 2] Y) := by
  rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=X),
    Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Y),ZMod.card] at sz
  exact ⟨LinearEquiv.ofFinrankEq _ _ (Nat.pow_right_injective (by decide : 2 ≤ 2) sz)⟩

set_option maxHeartbeats 620000 in
omit [Fintype H] [Module (ZMod 2) H] in
theorem cover_tails (B : Finset H) (jp : 1 ≤ j)
    (size : Fintype.card T = 2^(b+(j-1)*a)) :
    ∃ f : Bank B j a b → H × T, ∀ y ∈ B, ∀ z, (y,z) ∈ shell f j := by
  let X := Bits b
  let Y := Bits ((j-1)*a)
  have card : Fintype.card (X × Y) = Fintype.card T := by
    simp [X,Y,Bits,size,pow_add]
  obtain ⟨e⟩ := space_equiv card
  obtain ⟨w,ok⟩ := block_cover (H:=Y) (l:=j-1) (m:=a) (by simp [Y,Bits])
  let f : ↥B × X → H × T := fun p => (p.1.val,e (p.2,0))
  let g : Block (j-1) a → H × T := fun p => (0,e (0,w p))
  refine ⟨Sum.elim f g,?_⟩
  intro y hy z
  obtain ⟨⟨x,v⟩,rfl⟩ := e.surjective z
  have one : (y,e (x,0)) ∈ shell f 1 :=
    (shell_mem ..).mpr ⟨{(⟨y,hy⟩,x)},card_singleton _,by rw [total,sum_singleton]⟩
  have rest : (0,e (0,v)) ∈ shell g (j-1) := by
    obtain ⟨p,eq⟩ := ok v
    refine (shell_mem ..).mpr ⟨univ.map p,by simp,?_⟩
    rw [total,sum_map]
    apply Prod.ext
    · simp [Prod.fst_sum,g]
    · rw [Prod.snd_sum]
      change (∑ i, e (0,w (p i))) = e (0,v)
      rw [←map_sum]
      apply congrArg
      exact Prod.ext (by simp [Prod.fst_sum]) (by rw [Prod.snd_sum];exact eq)
  have h := add_rows one rest
  have equiv : (y,e (x,0)) + ((0,e (0,v)) : H × T) = (y,e (x,v)) := by
    apply Prod.ext
    · simp
    · simp only [←map_add,Prod.mk_add_mk,add_zero,zero_add]
  rwa [equiv,show 1+(j-1)=j by omega] at h

end
end Green40Record.RFTail

/- Lift any finite list and cover all missing heads without asking
that they lie in a small subspace. -/
namespace Green40Record.RFTail
open Finset Green40Research Green40Leaders Green40Shared Green40HoleShadow
  Green40RepairGlobalThree
open scoped Classical
noncomputable section
variable {H I : Type} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H] [Fintype I]
  {u : I → H} {V : Submodule (ZMod 2) H} {x : H} {r j M L : ℕ}
local instance (priority := 2000) {X Y : Type} : DecidableEq (X × Y) :=
  fun x y => Classical.propDecidable (x=y)

variable {B : Finset H} {T : Type} [AddCommGroup T] [Module (ZMod 2) T] [Fintype T]
    {a m b : ℕ}

omit [Fintype H] [Module (ZMod 2) H] [AddCommGroup H] in
theorem size_bank (jp : 1 ≤ j) (room : B.card ≤ 2^(j*a))
    (large : (j-1)*a ≤ m) :
    Fintype.card (Bank B j (m+a) (m-(j-1)*a)) ≤ j*2^a*2^m := by
  simp only [Bank,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Bits,
    Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have eq : j*a + (m-(j-1)*a) = m+a := by
    have h : j*a = (j-1)*a+a := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel jp]
    omega
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ room) _).trans
  rw [←pow_add,eq,add_comm,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel jp,pow_add]
  exact le_of_eq (by ring)

theorem fill_tail (jp : 1 ≤ j) (room : (shell u j)ᶜ.card ≤ 2^(j*a)) :
    ∃ (q n s : ℕ) (w : Fin n → Fin s → ZMod 2),
      0 < q ∧ n ≤ (Fintype.card I + j*2^a)*q ∧
      2^s = Fintype.card H*q^j ∧ ExactCover j w := by
  let m := Fintype.card I+(j-1)*a+1
  have big : (j-1)*a ≤ m := by unfold m;omega
  have nz : m ≠ 0 := by unfold m;omega
  let F := GaloisField 2 m
  let _ : Fintype F := Fintype.ofFinite F
  have fc : Fintype.card F = 2^m := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card 2 m nz
  have enough : Fintype.card I ≤ Fintype.card F := by
    rw [fc]
    exact (show Fintype.card I ≤ m by unfold m;omega).trans (Nat.lt_two_pow_self (n:=m)).le
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le enough
  let B := (shell u j)ᶜ
  let f := liftColumn j u (⇑w)
  have sz : Fintype.card (Fin j → F) = 2^(m-(j-1)*a+(j-1)*(m+a)) := by
    rw [Fintype.card_fun,Fintype.card_fin,fc,←pow_mul]
    congr 1
    rw [mul_add,←add_assoc,add_right_comm,Nat.sub_add_cancel big,mul_comm m j,add_comm,
      ←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel jp]
  obtain ⟨g,full⟩ := cover_tails B jp sz
  have all : ExactCover j (Sum.elim f g) := by
    apply (exact_shell ..).mpr
    rintro ⟨y,z⟩
    by_cases present : y ∈ shell u j
    · obtain ⟨p,hp⟩ := (shell_pick ..).mp present
      obtain ⟨l,hl⟩ := lifted_hit u w w.injective p hp z
      exact (shell_pick ..).mpr ⟨l.trans (Function.Embedding.inl),hl⟩
    · obtain ⟨l,hl⟩ := (shell_pick ..).mp (full y (mem_compl.mpr present) z)
      exact (shell_pick ..).mpr ⟨l.trans (Function.Embedding.inr),hl⟩
  obtain ⟨s,v,ok,dim⟩ := Green40PairDrop.finite_tag all
  refine ⟨2^m,_,s,v,by positivity,?_,?_,ok⟩
  · rw [Fintype.card_sum,Fintype.card_prod,fc,add_mul]
    exact Nat.add_le_add_left (size_bank jp room big) _
  · rw [dim,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,fc]

end
end Green40Record.RFTail

/- A simultaneous completion experiment. At each position choose a
linear map with image in the prescribed allowed subspace. Evaluation
at a word attains every allowed subspace with a nonzero coordinate. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

abbrev RankTrial (T : I → Submodule F H) (t : ℕ) :=
  ∀ i, (Fin t → F) →ₗ[F] ↥(T i)

def rankMix (T : I → Submodule F H) (s : Fin j ↪ I) (f : RankTrial T t) :
    (Fin j → Fin t → F) →ₗ[F] H where
  toFun x := ∑ a, ((f (s a) (x a) : T (s a)) : H)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [smul_sum]

def rankEvaluate (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F) :
    RankTrial T t →ₗ[F] H where
  toFun f := rankMix T s f x
  map_add' f g := by simp [rankMix,sum_add_distrib]
  map_smul' c f := by simp [rankMix,smul_sum]

theorem rank_reach (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F)
    (a : Fin j) (nz : x a ≠ 0) :
    T (s a) ≤ LinearMap.range (rankEvaluate T s x) := by
  intro y hy
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one F nz
  let g : (Fin t → F) →ₗ[F] T (s a) := p.smulRight ⟨y,hy⟩
  let f : RankTrial T t := Pi.single (s a) g
  refine ⟨f,?_⟩
  change (∑ b, ((f (s b) (x b) : T (s b)) : H)) = y
  rw [sum_eq_single a]
  · simp [f,g,hp]
  · intro b _ ne
    have sep : s b ≠ s a := s.injective.ne ne
    simp [f,Pi.single_eq_of_ne sep]
  · simp

theorem rank_surjects (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F)
    (full : ∀ a, x a ≠ 0) :
    (⨆ a, T (s a)) ≤ LinearMap.range (rankEvaluate T s x) :=
  iSup_le fun a => rank_reach T s x a (full a)



end
end Green40Record.RFChar

/- Kernel size controls the probability of a fixed input being a
witness, and every failed trial produces at least q−1 witnesses. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]

variable {A : Type} [AddCommGroup A] [Module F A] [Fintype A]

omit [Fintype H] in
theorem rank_kernel_size (L : A →ₗ[F] H) :
    (univ.filter (fun x => L x = 0)).card * Fintype.card (LinearMap.range L) =
      Fintype.card A := by
  have eq : (univ.filter (fun x => L x = 0)).card = Fintype.card (LinearMap.ker L) := by
    simp only [Fintype.card_subtype,LinearMap.mem_ker]
  rw [eq,Module.card_eq_pow_finrank (K:=F) (V:=LinearMap.ker L),
    Module.card_eq_pow_finrank (K:=F) (V:=LinearMap.range L),
    Module.card_eq_pow_finrank (K:=F) (V:=A),←pow_add,add_comm,L.finrank_range_add_finrank_ker]

omit [Fintype H] in
theorem rank_many (L : A →ₗ[F] H) (bad : ¬ Function.Injective L) :
    Fintype.card F-1 ≤ (univ.filter fun x => x ≠ 0 ∧ L x = 0).card := by
  obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp bad
  let z := x-y
  have nz : z ≠ 0 := sub_ne_zero.mpr ne
  have vanish : L z = 0 := by simp [z,eq]
  have inj : Function.Injective (fun c : F => c • z) := by
    intro a b h
    change a • z=b • z at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (a-b) • z = 0 by
      rw [sub_smul,h,sub_self])).resolve_right nz)
  have sub : (univ.erase (0:F)).image (fun c => c • z) ⊆ univ.filter fun x => x ≠ 0 ∧ L x = 0 := by
    intro w hw
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,smul_ne_zero (mem_erase.mp hc).1 nz,by simp [vanish]⟩
  have count := card_le_card sub
  rwa [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ] at count

scoped instance rankTrialFintype (T : I → Submodule F H) (t : ℕ) : Fintype (RankTrial T t) :=
  Fintype.ofInjective (fun f : RankTrial T t => fun (i : I) (x : Fin t → F) => (f i x : H))
    (by
      intro f g h
      funext i
      exact LinearMap.ext fun x => Subtype.ext (congrFun (congrFun h i) x))

theorem rank_test (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F)
    {n : ℕ} (large : n ≤ Fintype.card (LinearMap.range (rankEvaluate T s x))) :
    (univ.filter (fun f => rankMix T s f x = 0)).card * n ≤ Fintype.card (RankTrial T t) :=
  (Nat.mul_le_mul_left _ large).trans_eq (rank_kernel_size (rankEvaluate T s x))




end
end Green40Record.RFChar

/- The nonzero inputs split into full words and words with at least
one zero coordinate. The latter use a union bound over j positions. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]


theorem rank_zero_size (F : Type) [Field F] [Fintype F] (t : ℕ) (a : Fin j) :
    (univ.filter (fun x : Fin j → Fin t → F => x a=0)).card ≤ Fintype.card F^((j-1)*t) := by
  let D := univ.filter (fun x : Fin j → Fin t → F => x a=0)
  let f := fun p : ↥D × (Fin t → F) => p.1.val+Pi.single a p.2
  have read (p : ↥D × (Fin t → F)) : f p a=p.2 := by
    simp only [f,Pi.add_apply,(mem_filter.mp p.1.property).2,Pi.single_eq_same,zero_add]
  have inj : Function.Injective f := by
    rintro ⟨u,y⟩ ⟨v,z⟩ h
    have eq : y = z := (read (u,y)).symm.trans ((congrFun h a).trans (read (v,z)))
    subst z
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,mul_comm t j] at bound
  have decomp : j*t = (j-1)*t+t := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel
    (show 1 ≤ j by have := a.isLt;omega)]
  rw [decomp,pow_add] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

def rankPartial (F : Type) [Field F] [Fintype F] (j t : ℕ) :=
  univ.filter fun x : Fin j → Fin t → F => x ≠ 0 ∧ ¬ ∀ a, x a ≠ 0

def rankFull (F : Type) [Field F] [Fintype F] (j t : ℕ) :=
  univ.filter fun x : Fin j → Fin t → F => x ≠ 0 ∧ ∀ a, x a ≠ 0

theorem rank_partial_size (large : j ≤ Fintype.card F) (t : ℕ) :
    (rankPartial F j t).card ≤ Fintype.card F^((j-1)*t+1) := by
  let S := fun a : Fin j => univ.filter fun x : Fin j → Fin t → F => x a=0
  have sub : rankPartial F j t ⊆ univ.biUnion S := by
    intro x hx
    have h := (mem_filter.mp hx).2.2
    push Not at h
    obtain ⟨a,eq⟩ := h
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ S _ fun a _ => rank_zero_size F t a).trans
  rw [card_univ,Fintype.card_fin,pow_succ']
  exact Nat.mul_le_mul_right _ large

theorem rank_full_size (F : Type) [Field F] [Fintype F] (j t : ℕ) :
    (rankFull F j t).card ≤ Fintype.card F^(j*t) :=
  (card_le_univ _).trans_eq (by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,mul_comm])




end
end Green40Record.RFChar

/- Bound the total number of kernel certificates over all simultaneous
trials. One unit of expected loss comes from each of the two strata. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]


theorem rank_stratum (T : I → Submodule F H) (s : Fin j ↪ I)
    (D : Finset (Fin j → Fin t → F)) {n : ℕ} (np : 0 < n) (small : D.card ≤ n)
    (large : ∀ x ∈ D, n ≤ Fintype.card (LinearMap.range (rankEvaluate T s x))) :
    (∑ x ∈ D, (univ.filter (fun f => rankMix T s f x = 0)).card) ≤
      Fintype.card (RankTrial T t) := by
  have step := sum_le_sum fun x hx => rank_test T s x (large x hx)
  rw [←sum_mul,sum_const,smul_eq_mul] at step
  apply Nat.le_of_mul_le_mul_right _ np
  exact step.trans ((Nat.mul_le_mul_right _ small).trans_eq (mul_comm ..))

omit [Fintype I] [Fintype F] [Fintype H] in
theorem rank_space_card {U W : Submodule F H} [Fintype U] [Fintype W] (le : U ≤ W) :
    Fintype.card U ≤ Fintype.card W :=
  Fintype.card_le_of_injective _ (Submodule.inclusion_injective le)

theorem rank_witness_sum (T : I → Submodule F H) (s : Fin j ↪ I) (t : ℕ)
    (big : ∀ i, Fintype.card F^((j-1)*t+1) ≤ Fintype.card (T i))
    (span : Fintype.card F^(j*t) ≤ Fintype.card (⨆ a, T (s a) : Submodule F H))
    (large : j ≤ Fintype.card F) :
    (∑ x ∈ univ.filter (fun x : Fin j → Fin t → F => x ≠ 0),
      (univ.filter fun f => rankMix T s f x=0).card) ≤ 2*Fintype.card (RankTrial T t) := by
  have first := rank_stratum T s (rankPartial F j t) (by positivity)
    (rank_partial_size large t) (by
      intro x hx
      have nz := (mem_filter.mp hx).2.1
      obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
      exact (big (s a)).trans (rank_space_card (rank_reach T s x a ha)))
  have second := rank_stratum T s (rankFull F j t) (by positivity)
    (rank_full_size F j t) (fun x hx =>
      span.trans (rank_space_card (rank_surjects T s x (mem_filter.mp hx).2.2)))
  have dis : Disjoint (rankPartial F j t) (rankFull F j t) := disjoint_left.mpr
    (fun _ h k => (mem_filter.mp h).2.2 (mem_filter.mp k).2.2)
  have eq : univ.filter (fun x : Fin j → Fin t → F => x ≠ 0) =
      rankPartial F j t ∪ rankFull F j t := by
    ext x
    simp only [rankPartial,rankFull,mem_filter,mem_univ,true_and,mem_union]
    tauto
  rw [eq,sum_union dis,two_mul]
  exact Nat.add_le_add first second




end
end Green40Record.RFChar

/- One trial family shared among all prescribed supports. The failure
rate bound 2/(q−1) is independent of the size of this family. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]


theorem swap_count {A B : Type} (D : Finset A) (Y : Finset B) (p : A → B → Prop)
    [∀ a b, Decidable (p a b)] :
    (∑ a ∈ D, (Y.filter (fun b => p a b)).card) =
      ∑ b ∈ Y, (D.filter (fun a => p a b)).card := by
  calc
    _ = ∑ a ∈ D, ∑ b ∈ Y, if p a b then 1 else 0 := by simp
    _ = _ := by rw [sum_comm];simp

theorem rank_bound (T : I → Submodule F H) (s : Fin j ↪ I) (t : ℕ)
    (big : ∀ i, Fintype.card F^((j-1)*t+1) ≤ Fintype.card (T i))
    (span : Fintype.card F^(j*t) ≤ Fintype.card (⨆ a, T (s a) : Submodule F H))
    (large : j ≤ Fintype.card F) :
    (Fintype.card F-1)*(univ.filter (fun f : RankTrial T t =>
      ¬ Function.Injective (rankMix T s f))).card ≤ 2*Fintype.card (RankTrial T t) := by
  let D := univ.filter (fun x : Fin j → Fin t → F => x ≠ 0)
  let Y := univ.filter (fun f : RankTrial T t => ¬ Function.Injective (rankMix T s f))
  have each (f : RankTrial T t) (hf : f ∈ Y) :
      Fintype.card F-1 ≤ (D.filter (fun x => rankMix T s f x=0)).card := by
    apply (rank_many (rankMix T s f) (mem_filter.mp hf).2).trans
    apply card_le_card
    intro x hx
    simp only [D,mem_filter,mem_univ,true_and] at hx ⊢
    exact hx
  have step := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_comm] at step
  apply step.trans
  apply le_trans (sum_le_sum_of_subset (subset_univ _))
  rw [swap_count _ _ (fun f x => rankMix T s f x=0)]
  exact rank_witness_sum T s t big span large

theorem rank_average {E : Type} [Fintype E]
    (T : I → Submodule F H) (s : E → Fin j ↪ I) (t : ℕ)
    (big : ∀ i, Fintype.card F^((j-1)*t+1) ≤ Fintype.card (T i))
    (span : ∀ e, Fintype.card F^(j*t) ≤ Fintype.card (⨆ a, T (s e a) : Submodule F H))
    (large : j ≤ Fintype.card F) :
    ∃ f : RankTrial T t, (Fintype.card F-1)*(univ.filter (fun e =>
      ¬ Function.Injective (rankMix T (s e) f))).card ≤ 2*Fintype.card E := by
  let p := fun (e : E) (f : RankTrial T t) => ¬ Function.Injective (rankMix T (s e) f)
  have step := sum_le_sum (s:=univ) fun e _ => rank_bound T (s e) t big (span e) large
  have bound :
      (∑ f : RankTrial T t, (Fintype.card F-1)*(univ.filter fun e => p e f).card) ≤
      ∑ _ : RankTrial T t, 2*Fintype.card E := by
    rw [←mul_sum,←swap_count _ _ p,sum_const,smul_eq_mul,card_univ]
    rw [←mul_sum,sum_const,smul_eq_mul,card_univ] at step
    exact step.trans_eq (by ring)
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty bound
  exact ⟨f,h⟩




end
end Green40Record.RFChar

/- A head coordinate is a plane over K. A slope cuts one line
through the origin in its plane. Distinct slopes have disjoint nonzero
parts. A common padding block provides the lower bound on room at
every position, independently of the incidences. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section

abbrev Ambient (K Y : Type) [Fintype Y] (j : ℕ) :=
  (Y → K × K) × (Fin ((j-1)*(2*Fintype.card Y)+1) → K)

variable {K Y E I : Type} [Field K] [Fintype Y] {j : ℕ}

def eval (K : Type) [Field K] (j : ℕ) (y : Y) : Ambient K Y j →ₗ[K] K × K where
  toFun z := z.1 y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def defect (j : ℕ) (y : Y) (m : K) : Ambient K Y j →ₗ[K] K where
  toFun z := (z.1 y).2 - m*(z.1 y).1
  map_add' a b := by simp; ring
  map_smul' a b := by simp; ring

def cut (j : ℕ) (y : Y) (m : K) := LinearMap.ker (defect j y m)

def U (head : E → Y) (slope : E → K) (s : E → Fin j ↪ I) (i : I) :
    Submodule K (Ambient K Y j) :=
  ⨅ e : E, ⨅ a : Fin j, ⨅ _ : s e a = i, cut j (head e) (slope e)

theorem mem_cut {y : Y} {m : K} {z : Ambient K Y j} :
    z ∈ cut j y m ↔ (z.1 y).2 = m*(z.1 y).1 := by
  rw [cut,LinearMap.mem_ker]
  exact sub_eq_zero

theorem mem_U {head : E → Y} {slope : E → K} {s : E → Fin j ↪ I} {i : I}
    {z : Ambient K Y j} :
    z ∈ U head slope s i ↔ ∀ e a, s e a = i → z ∈ cut j (head e) (slope e) := by
  simp only [U,Submodule.mem_iInf]

variable [Fintype K]

def mark (j : ℕ) (y : Y) (m : K) :=
  univ.filter fun z : Ambient K Y j => z ∈ cut j y m ∧ (z.1 y).1 ≠ 0

theorem mem_mark {y : Y} {m : K} {z : Ambient K Y j} :
    z ∈ mark j y m ↔ z ∈ cut j y m ∧ (z.1 y).1 ≠ 0 := by simp [mark]

theorem disjoint_mark (j : ℕ) (y : Y) {m n : K} (ne : m ≠ n) :
    Disjoint (mark j y m) (mark j y n) := by
  refine disjoint_left.mpr fun z h g => ne ?_
  obtain ⟨a,nz⟩ := mem_mark.mp h
  exact mul_right_cancel₀ nz ((mem_cut.mp a).symm.trans (mem_cut.mp (mem_mark.mp g).1))

theorem card_ambient (K Y : Type) [Field K] [Fintype K] [Fintype Y] (jp : 1 ≤ j) :
    Fintype.card (Ambient K Y j) = Fintype.card K ^ (j*(2*Fintype.card Y)+1) := by
  simp only [Ambient,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_two,←pow_mul,
    ←pow_add]
  congr 1
  rw [← add_assoc,←one_add_mul,show 1 + (j - 1) = j by omega]

omit [Fintype K] in
theorem card_ker {H D : Type} [AddCommGroup H] [Module K H] [Fintype H]
    [AddCommGroup D] [Module K D] [Fintype D] (f : H →ₗ[K] D)
    (surj : Function.Surjective f) :
    Fintype.card (LinearMap.ker f) * Fintype.card D = Fintype.card H := by
  have h := (LinearMap.ker f).card_eq_card_quotient_mul_card
  rw [Nat.card_congr (f.quotKerEquivOfSurjective surj).toEquiv] at h
  simpa only [Nat.card_eq_fintype_card] using h.symm

theorem card_cut (jp : 1 ≤ j) (y : Y) (m : K) :
    Fintype.card (cut j y m) = Fintype.card K ^ (j*(2*Fintype.card Y)) := by
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=K))
  rw [←pow_succ,←card_ambient K Y jp]
  apply card_ker (defect j y m)
  intro z
  exact ⟨(fun _ => (0,z),0),by simp [defect]⟩

theorem card_mark (jp : 1 ≤ j) (y : Y) (m : K) :
    (mark j y m).card = (Fintype.card K-1)*Fintype.card K^(j*(2*Fintype.card Y)-1) := by
  let d := j*(2*Fintype.card Y)
  have pos : 0 < d := Nat.mul_pos jp (Nat.mul_pos (by decide)
    (Fintype.card_pos_iff.mpr ⟨y⟩))
  have eq : d-1+1 = d := by omega
  let Z := LinearMap.ker (eval K j y)
  have zcard : Fintype.card Z = Fintype.card K^(d-1) := by
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=K × K))
    rw [card_ker (eval K j y) (by intro v; exact ⟨(fun _ => v,0),rfl⟩),
      card_ambient K Y jp,Fintype.card_prod,←mul_assoc (Fintype.card K^(d-1)),←pow_succ,eq,←pow_succ]
  have decomp : (mark j y m).card + Fintype.card Z = Fintype.card (cut j y m) := by
    let T := univ.filter fun z : Ambient K Y j => z ∈ cut j y m
    have split := card_filter_add_card_filter_not (s:=T) (fun z => (z.1 y).1 ≠ 0)
    have first : T.filter (fun z => (z.1 y).1 ≠ 0) = mark j y m := by
      ext z
      simp [T,mark]
    have rest : T.filter (fun z => ¬(z.1 y).1 ≠ 0) =
        univ.filter (fun z : Ambient K Y j => z ∈ Z) := by
      ext z
      simp only [T,Z,mem_filter,mem_univ,true_and,not_not,mem_cut,LinearMap.mem_ker]
      change _ ↔ z.1 y = 0
      rw [Prod.ext_iff]
      simp only [Prod.fst_zero,Prod.snd_zero]
      constructor
      · rintro ⟨a,b⟩; exact ⟨b,by rw [a,b,mul_zero]⟩
      · rintro ⟨a,b⟩; exact ⟨by rw [a,b,mul_zero],a⟩
    rw [first,rest] at split
    simpa only [T,Fintype.card_subtype] using split
  rw [zcard,card_cut jp,show j*(2*Fintype.card Y) = d from rfl] at decomp
  rw [Nat.sub_mul,one_mul,mul_comm (Fintype.card K),←pow_succ,eq]
  exact Nat.eq_sub_of_add_eq decomp

theorem card_U (head : E → Y) (slope : E → K) (s : E → Fin j ↪ I) (i : I) :
    Fintype.card K ^ ((j-1)*(2*Fintype.card Y)+1) ≤ Fintype.card (U head slope s i) := by
  let f : (Fin ((j-1)*(2*Fintype.card Y)+1) → K) → U head slope s i :=
    fun z => ⟨(0,z),mem_U.mpr fun _ _ _ => mem_cut.mpr (by simp)⟩
  have inj : Function.Injective f := fun _ _ h => congrArg (fun v => v.val.2) h
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f inj










end
end Green40Record.RFSpread

/- Unrestricted sums on each designated support span its entire cut.
At a different head a position is either free, or the support meets
two different slopes. Two distinct lines span a plane. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section

variable {K Y E I : Type} [Field K] [Fintype Y] {j : ℕ}
  {head : E → Y} {slope : E → K} {s : E → Fin j ↪ I}

def point (j : ℕ) (y : Y) (v : K × K) : Ambient K Y j :=
  (fun x => if x = y then v else 0,0)

theorem point_add (j : ℕ) (y : Y) (v w : K × K) :
    point j y v + point j y w = point j y (v+w) := by
  apply Prod.ext
  · funext x; by_cases h : x = y <;> simp [point,h]
  · simp [point]

theorem point_sum (z : Ambient K Y j) :
    (∑ y, point j y (z.1 y)) + (0,z.2) = z := by
  apply Prod.ext
  · funext x; simp [Prod.fst_sum,Finset.sum_apply,point]
  · simp [Prod.snd_sum,point]

theorem split_lines {m n : K} (ne : m ≠ n) (z : K × K) :
    ∃ v w : K × K, v.2 = m*v.1 ∧ w.2 = n*w.1 ∧ v+w=z := by
  let a := (z.2 - n*z.1)/(m-n)
  refine ⟨(a,m*a),(z.1-a,n*(z.1-a)),rfl,rfl,Prod.ext ?_ ?_⟩
  · exact add_sub_cancel _ _
  · change m*a+n*(z.1-a) = z.2
    have h : (m-n)*a = z.2 - n*z.1 := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
    linear_combination h

theorem point_mem {i : I} {y : Y} {v : K × K}
    (constraint : ∀ f b, head f = y → s f b = i → v.2 = slope f*v.1) :
    point j y v ∈ U head slope s i := by
  apply mem_U.mpr
  intro f b h
  apply mem_cut.mpr
  by_cases eq : head f = y
  · simpa only [point,if_pos eq] using constraint f b eq h
  · simp [point,eq]

theorem point_free (e : E) (a : Fin j) (y : Y)
    (free : ¬∃ f b, head f = y ∧ s f b = s e a) (v : K × K) :
    point j y v ∈ ⨆ a : Fin j, U head slope s (s e a) := by
  apply (le_iSup (fun a => U head slope s (s e a)) a : U head slope s (s e a) ≤ _)
  exact point_mem (fun f b he hi => (free ⟨f,b,he,hi⟩).elim)

theorem point_line (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (e f : E) (a b : Fin j) (y : Y) (eq : head f = y) (hit : s f b = s e a)
    {v : K × K} (onLine : v.2 = slope f*v.1) :
    point j y v ∈ ⨆ a : Fin j, U head slope s (s e a) := by
  apply (le_iSup (fun a => U head slope s (s e a)) a : U head slope s (s e a) ≤ _)
  apply point_mem
  intro g c hg h
  rwa [sep g f (hg.trans eq.symm) c b (h.trans hit.symm)]

theorem span_point (jp : 1 ≤ j) (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) (e : E) (y : Y)
    (z : Ambient K Y j) (hz : z ∈ cut j (head e) (slope e)) :
    point j y (z.1 y) ∈ ⨆ a : Fin j, U head slope s (s e a) := by
  let a : Fin j := ⟨0,jp⟩
  by_cases he : head e = y
  · exact point_line sep e e a a y he rfl (he ▸ mem_cut.mp hz)
  by_cases free : ∃ a : Fin j, ¬∃ f b, head f = y ∧ s f b = s e a
  · obtain ⟨a',h⟩ := free
    exact point_free e a' y h _
  have each : ∀ a : Fin j, ∃ f b, head f = y ∧ s f b = s e a :=
    fun a => by_contra fun h => free ⟨a,h⟩
  obtain ⟨f,b,hf,hit⟩ := each a
  have drop : ∃ c, ¬∃ b, s e c = s f b := by
    by_contra! all
    exact he ((congrArg head (uniq e f all)).trans hf)
  obtain ⟨c,miss⟩ := drop
  obtain ⟨g,d,hg,other⟩ := each c
  have diff : slope f ≠ slope g := by
    intro same
    have eq := inj f g (hf.trans hg.symm) same
    exact miss ⟨d,by rwa [eq,eq_comm]⟩
  obtain ⟨v,w,onF,onG,split⟩ := split_lines diff (z.1 y)
  rw [←split,←point_add]
  exact Submodule.add_mem _ (point_line sep e f a b y hf hit onF)
    (point_line sep e g c d y hg other onG)

theorem span_U (jp : 1 ≤ j) (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) (e : E) :
    (⨆ a : Fin j, U head slope s (s e a)) = cut j (head e) (slope e) := by
  apply le_antisymm
  · exact iSup_le fun a _ h => mem_U.mp h e a rfl
  intro z hz
  rw [←point_sum z]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun y _ =>
    span_point jp inj sep uniq e y z hz) ?_
  let a : Fin j := ⟨0,jp⟩
  apply (le_iSup (fun a => U head slope s (s e a)) a : U head slope s (s e a) ≤ _)
  exact mem_U.mpr (fun _ _ _ => mem_cut.mpr (by simp))









end
end Green40Record.RFSpread

/- Counting disjoint marked parts of the successful hyperplanes. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}

theorem mark_error {D E F S L : ℕ}
    (big : 3*n+1 ≤ q) (dp : 0 < D)
    (room : B ≤ Q) (few : n*B ≤ Q) (edges : E = (Q-B)*q) (count : S+F = E)
    (fail : (q-1)*F ≤ 2*E) (hit : L+S*((q-1)*q^(D-1)) ≤ Q*q^(D+1)) :
    n*L ≤ 2*(Q*q^(D+1)) := by
  have le : E ≤ Q*q := edges.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have miss : n*(E+(q-1)*F) ≤ Q*q^2 := by
    calc
      _ ≤ n*(E+2*E) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*n*E := by ring
      _ ≤ q*(Q*q) := Nat.mul_le_mul (by omega) le
      _ = _ := by ring
  have eq : S*(q-1)+(E+(q-1)*F)+B*q^2 = Q*q^2 := by
    have a : E+B*q=Q*q := by rw [edges,←add_mul,Nat.sub_add_cancel room]
    calc
      _ = (S+F)*(q-1)+E+B*q^2 := by ring
      _ = E*((q-1)+1)+B*q^2 := by rw [count,mul_add,mul_one]
      _ = (E+B*q)*q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)];ring
      _ = _ := by rw [a];ring
  have bound : n*(E+(q-1)*F+B*q^2) ≤ 2*(Q*q^2) := by
    rw [mul_add n _ (B*q^2),←mul_assoc n B,two_mul]
    exact Nat.add_le_add miss (Nat.mul_le_mul_right _ few)
  have split : Q*q^(D+1)=Q*q^2*q^(D-1) := by
    rw [mul_assoc,←pow_add,show 2+(D-1)=D+1 by omega]
  rw [split,←eq,add_mul,add_mul,←mul_assoc S] at hit
  rw [split,←mul_assoc 2]
  apply (Nat.mul_le_mul_left n (show L ≤ (E+(q-1)*F+B*q^2)*q^(D-1) by
    rw [add_mul (E+_)];omega)).trans
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ bound

variable {Y K E : Type} [Field K] [Fintype K] [Fintype Y]

def part (j : ℕ) (y : Y) (m : K) : Finset (Y × Ambient K Y j) :=
  (mark j y m).image (fun z => (y,z))

theorem mark_count (jp : 1 ≤ j) (head : E → Y) (slope : E → K)
    (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (S : Finset E) (A : Finset (Y × Ambient K Y j))
    (hit : ∀ e ∈ S, ∀ z ∈ mark j (head e) (slope e), (head e,z) ∈ A) :
    Aᶜ.card+S.card*((Fintype.card K-1)*Fintype.card K^(j*(2*Fintype.card Y)-1)) ≤
      Fintype.card Y*Fintype.card K^(j*(2*Fintype.card Y)+1) := by
  let p := fun e => part j (head e) (slope e)
  have dis : (S : Set E).PairwiseDisjoint p := by
    intro e _ f _ ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,h⟩ := mem_image.mp hy
    obtain ⟨hh,eq⟩ := Prod.mk.inj h
    rw [eq,hh] at hb
    exact disjoint_left.mp (disjoint_mark j _ (show slope e ≠ slope f from
      fun h => ne (inj _ _ hh.symm h))) ha hb
  have sub : S.biUnion p ⊆ A := by
    intro x hx
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hit _ he _ hz
  have cards (e) : (p e).card =
      (Fintype.card K-1)*Fintype.card K^(j*(2*Fintype.card Y)-1) :=
    (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).trans (card_mark jp _ _)
  have size := card_le_card sub
  rw [card_biUnion dis] at size
  simp only [cards,sum_const,smul_eq_mul] at size
  refine (Nat.add_le_add_left size Aᶜ.card).trans_eq ?_
  rw [card_compl_add_card,Fintype.card_prod,card_ambient K Y jp]




end
end Green40Record.RFSpread

/- Injective templates attain the full cut. Taking one tagged copy
at each support position gives an exact shell representation. -/
namespace Green40Record.RFSpread
open Finset Green40Leaders Green40HoleShadow RFChar
open scoped Classical
noncomputable section

variable {K Y E I : Type} [Field K] [Fintype K] [Fintype Y] {j : ℕ}
  {head : E → Y} {slope : E → K} {s : E → Fin j ↪ I}
  {f : RankTrial (U head slope s) (2*Fintype.card Y)} {e : E}

def columns (u : I → Y) (head : E → Y) (slope : E → K) (s : E → Fin j ↪ I)
    (f : RankTrial (U head slope s) (2*Fintype.card Y))
    (p : I × (Fin (2*Fintype.card Y) → K)) : Y × Ambient K Y j :=
  (u p.1, (f p.1 p.2).val)

theorem cut_hit (jp : 1 ≤ j) (inj : Function.Injective (rankMix (U head slope s) (s e) f))
    {z} (hz : z ∈ cut j (head e) (slope e)) :
    ∃ x, rankMix (U head slope s) (s e) f x = z := by
  let W := cut j (head e) (slope e)
  let mix := rankMix (U head slope s) (s e) f
  have lands (x) : mix x ∈ W := by
    change (∑ a, (f (s e a) (x a)).val) ∈ W
    exact W.sum_mem (fun a _ => mem_U.mp (f (s e a) (x a)).property e a rfl)
  let g := fun x => (⟨mix x,lands x⟩ : W)
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,
      mul_comm (2*Fintype.card Y),card_cut jp]
  obtain ⟨x,hx⟩ := bij.surjective ⟨z,hz⟩
  exact ⟨x,congrArg Subtype.val hx⟩

variable [Fintype I] [AddCommGroup Y] {u : I → Y}

theorem mark_hit (jp : 1 ≤ j) (sum : ∑ a, u (s e a) = head e)
    (inj : Function.Injective (rankMix (U head slope s) (s e) f))
    {z} (hz : z ∈ mark j (head e) (slope e)) :
    (head e,z) ∈ shell (columns u head slope s f) j := by
  obtain ⟨x,hx⟩ := cut_hit jp inj (mem_mark.mp hz).1
  let p : Fin j ↪ I × (Fin (2*Fintype.card Y) → K) :=
    ⟨fun a => (s e a,x a),fun _ _ h => (s e).injective (congrArg Prod.fst h)⟩
  refine mem_image.mpr ⟨univ.map p,mem_powersetCard.mpr ⟨subset_univ _,by simp⟩,?_⟩
  rw [total,sum_map]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact sum
  · rw [Prod.snd_sum]
    exact hx



end
end Green40Record.RFSpread

/- For random head labels a prescribed collision of distinct supports
has probability at most the reciprocal of the head group order. -/
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

def ties (X : Finset (Finset I × Finset I)) (u : I → H) :=
  X.filter fun p => total u p.1 = total u p.2

theorem one_collision (H : Type) [AddCommGroup H] [Fintype H] {i : I}
    (ha : i ∈ A) (hb : i ∉ B) :
    Fintype.card H * (univ.filter fun u : I → H => total u A = total u B).card ≤
      Fintype.card (I → H) := by
  let D := univ.filter fun u : I → H => total u A = total u B
  let f := fun p : H × ↥D => Function.update p.2.val i p.1
  have inj : Function.Injective f := by
    rintro ⟨a,⟨u,hu⟩⟩ ⟨b,⟨v,hv⟩⟩ eq
    have off (k : I) (hk : k ≠ i) : u k = v k := by
      simpa [f,hk] using congrFun eq k
    have eb : total u B = total v B :=
      sum_congr rfl (fun k hk => off k (by rintro rfl; contradiction))
    have ea : total u A = total v A := (mem_filter.mp hu).2.trans
      (eb.trans (mem_filter.mp hv).2.symm)
    have erase : (∑ k ∈ A.erase i, u k) = ∑ k ∈ A.erase i, v k :=
      sum_congr rfl (fun k hk => off k (mem_erase.mp hk).1)
    have same : u i = v i := by
      apply add_left_cancel (a:=∑ k ∈ A.erase i,u k)
      rw [sum_erase_add _ _ ha,erase,sum_erase_add _ _ ha]
      exact ea
    refine Prod.ext (by simpa [f] using congrFun eq i) (Subtype.ext ?_)
    funext k
    by_cases e : k = i
    · exact e.symm ▸ same
    · exact off k e
  simpa only [D,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem collision (H : Type) [AddCommGroup H] [Fintype H] (ne : A ≠ B) :
    Fintype.card H * (univ.filter fun u : I → H => total u A = total u B).card ≤
      Fintype.card (I → H) := by
  by_cases ab : A ⊆ B
  · obtain ⟨i,ib,ia⟩ := not_subset.mp (show ¬B ⊆ A from fun ba => ne (Subset.antisymm ab ba))
    simpa only [eq_comm] using one_collision H ib ia
  · obtain ⟨i,ia,ib⟩ := not_subset.mp ab
    exact one_collision H ia ib

theorem mean_ties (H : Type) [AddCommGroup H] [Fintype H]
    (ne : ∀ p ∈ X, p.1 ≠ p.2) :
    Fintype.card H * (∑ u : I → H, (ties X u).card) ≤ Fintype.card (I → H)*X.card := by
  have swap : (∑ u : I → H, (ties X u).card) =
      ∑ p ∈ X, (univ.filter fun u : I → H => total u p.1 = total u p.2).card := by
    simp only [ties,card_filter]
    rw [sum_comm]
  rw [swap,mul_sum]
  apply (sum_le_sum (fun p hp => collision H (ne p hp))).trans
  simp [mul_comm]




end
end Green40Record.Head

/- Deleting rows that meet a competing row costs no more than the
number of ordered intersecting pairs. -/
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

def crowd (T : Finset (Finset I)) :=
  T.offDiag.filter fun p => ¬Disjoint p.1 p.2

def thin (T : Finset (Finset I)) := T \ (crowd T).image Prod.fst

omit [Fintype I] in
theorem mem_crowd {A B : Finset I} :
    (A,B) ∈ crowd T ↔ A ∈ T ∧ B ∈ T ∧ A ≠ B ∧ ¬Disjoint A B := by
  rw [crowd,mem_filter,mem_offDiag]
  tauto

omit [Fintype I] in
theorem thin_loss (T : Finset (Finset I)) :
    T.card ≤ (thin T).card + (crowd T).card := by
  have eq : (crowd T).image Prod.fst ⊆ T := by
    intro A ha
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp ha
    exact (mem_crowd.mp h).1
  exact (card_sdiff_add_card_eq_card eq).symm.trans_le (Nat.add_le_add_left card_image_le _)

omit [Fintype I] in
theorem thin_disjoint (T : Finset (Finset I)) : (thin T : Set (Finset I)).PairwiseDisjoint id := by
  intro A ha B hb ne
  by_contra clash
  exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(A,B),mem_crowd.mpr
    ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,ne,clash⟩,rfl⟩)

theorem crowd_count (I : Type) [Fintype I] (j : ℕ) :
    (crowd ((univ : Finset I).powersetCard j)).card ≤
      (Fintype.card I).choose j * j * (Fintype.card I-1).choose (j-1) := by
  let T := (univ : Finset I).powersetCard j
  let pairs := fun A : Finset I => fun i : I =>
    ((univ.erase i).powersetCard (j-1)).image (fun B => (A,insert i B))
  have each (A : Finset I) (i : I) :
      (pairs A i).card ≤ (Fintype.card I-1).choose (j-1) := by
    apply card_image_le.trans
    rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]
  have sub : crowd T ⊆ T.biUnion (fun A => A.biUnion (pairs A)) := by
    rintro ⟨A,B⟩ h
    obtain ⟨a,b,_,meet⟩ := mem_crowd.mp h
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp meet
    refine mem_biUnion.mpr ⟨A,a,mem_biUnion.mpr ⟨i,ia,
      mem_image.mpr ⟨B.erase i,mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩,
        by rw [insert_erase ib]⟩⟩⟩
    rw [card_erase_of_mem ib,(mem_powersetCard.mp b).2]
  apply (card_le_card sub).trans
  rw [mul_assoc,show (Fintype.card I).choose j = T.card by
    unfold T; rw [card_powersetCard,card_univ]]
  apply card_biUnion_le_card_mul
  intro A ha
  rw [←(mem_powersetCard.mp ha).2]
  apply card_biUnion_le_card_mul
  intro i _
  rw [(mem_powersetCard.mp ha).2]
  exact each A i





end
end Green40Record.Head

/- One choice of all labels simultaneously controls total square
load and actual intersections. No independence between those two
statistics is assumed. -/
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

def row (u : I → H) (T : Finset (Finset I)) (y : H) := T.filter fun A => total u A = y

omit [Fintype I] in
theorem row_sum (u : I → H) (T : Finset (Finset I)) :
    ∑ y : H, (row u T y).card = T.card :=
  (card_eq_sum_card_fiberwise (s:=T) (t:=univ) (f:=total u) (fun _ _ => mem_univ _)).symm

omit [Fintype I] in
theorem square_sum (u : I → H) (T : Finset (Finset I)) :
    ∑ y : H, (row u T y).card^2 = (ties T.offDiag u).card + T.card := by
  have eq (y : H) :
      ((ties T.offDiag u).filter fun p => total u p.1 = y) = (row u T y).offDiag := by
    ext ⟨A,B⟩
    simp only [ties,mem_filter,mem_offDiag,row]
    constructor
    · rintro ⟨⟨⟨a,b,n⟩,eq⟩,f⟩
      exact ⟨⟨a,f⟩,⟨b,eq.symm.trans f⟩,n⟩
    · rintro ⟨⟨a,f⟩,⟨b,g⟩,n⟩
      exact ⟨⟨⟨a,b,n⟩,f.trans g.symm⟩,f⟩
  rw [card_eq_sum_card_fiberwise (s:=ties T.offDiag u) (t:=univ)
      (f:=fun p => total u p.1) (fun _ _ => mem_univ _),←row_sum u T,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [eq,offDiag_card,pow_two]
  exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm

omit [Fintype I] in
theorem crowd_sum (u : I → H) (T : Finset (Finset I)) :
    ∑ y : H, (crowd (row u T y)).card = (ties (crowd T) u).card := by
  rw [card_eq_sum_card_fiberwise (s:=ties (crowd T) u) (t:=univ)
      (f:=fun p => total u p.1) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro y _
  apply congrArg Finset.card
  ext ⟨A,B⟩
  simp only [ties,mem_filter,mem_crowd,row]
  constructor
  · rintro ⟨⟨a,f⟩,⟨b,g⟩,n,h⟩
    exact ⟨⟨⟨a,b,n,h⟩,f.trans g.symm⟩,f⟩
  · rintro ⟨⟨⟨a,b,n,h⟩,eq⟩,f⟩
    exact ⟨⟨a,f⟩,⟨b,eq.symm.trans f⟩,n,h⟩

theorem average (H : Type) [AddCommGroup H] [Fintype H] (T : Finset (Finset I)) (g : ℕ) :
    ∃ u : I → H,
      (Fintype.card H)^2 * (ties T.offDiag u).card +
      2*Fintype.card H*g * (ties (crowd T) u).card ≤
      Fintype.card H*T.card^2 + 2*g*(crowd T).card := by
  let Q := Fintype.card H
  let f := fun u : I → H => Q^2 * (ties T.offDiag u).card + 2*Q*g * (ties (crowd T) u).card
  have first := mean_ties H (X:=T.offDiag) fun _ h => (mem_offDiag.mp h).2.2
  have second := mean_ties H (X:=crowd T) fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).2.2
  have cmp : T.offDiag.card ≤ T.card^2 := by rw [offDiag_card,pow_two];omega
  have mass : (∑ u : I → H, f u) ≤ ∑ _u : I → H, (Q*T.card^2 + 2*g*(crowd T).card) := by
    unfold f Q
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,smul_eq_mul]
    linarith only [Nat.mul_le_mul_left (Fintype.card H)
      (first.trans (Nat.mul_le_mul_left _ cmp)),Nat.mul_le_mul_left (2*g) second]
  obtain ⟨u,_,win⟩ := exists_le_of_sum_le univ_nonempty mass
  exact ⟨u,win⟩





end
end Green40Record.Head

/- A shortage of disjoint representatives consumes either quadratic
load deviation or a proportionate number of intersecting pairs. -/
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

omit [Fintype I] in
theorem local_cost (Q q g : ℕ) (T : Finset (Finset I)) :
    g^2 * (if (thin T).card < q then 1 else 0) + 2*Q*(q*Q+g)*T.card ≤
    Q^2*T.card^2 + (q*Q+g)^2 + 2*Q*g*(crowd T).card := by
  split
  next few =>
    have cover : T.card ≤ q + (crowd T).card := (thin_loss T).trans (Nat.add_le_add_right few.le _)
    linarith only [two_mul_le_add_sq (Q*T.card) (q*Q),Nat.mul_le_mul_left (2*Q*g) cover]
  next =>
    linarith only [two_mul_le_add_sq (Q*T.card) (q*Q+g),Nat.zero_le (2*Q*g*(crowd T).card)]

def misses (u : I → H) (T : Finset (Finset I)) (q : ℕ) :=
  univ.filter fun y => (thin (row u T y)).card < q

omit [Fintype I] in
theorem cost (u : I → H) (T : Finset (Finset I)) (eq : q*Fintype.card H+g = T.card) :
    g^2*(misses u T q).card + Fintype.card H*T.card^2 ≤
      (Fintype.card H)^2*(ties T.offDiag u).card + (Fintype.card H)^2*T.card +
      2*Fintype.card H*g*(ties (crowd T) u).card := by
  have mass := sum_le_sum (s:=univ) (fun y _ => local_cost (Fintype.card H) q g (row u T y))
  simp only [eq,sum_add_distrib,←mul_sum,row_sum,square_sum,crowd_sum,
    sum_const,card_univ,smul_eq_mul] at mass
  rw [misses,card_filter]
  linarith only [mass]

theorem balanced (H : Type) [AddCommGroup H] [Fintype H] (T : Finset (Finset I))
    (eq : q*Fintype.card H+g = T.card) :
    ∃ (u : I → H) (B : Finset H) (P : H → Finset (Finset I)),
      g^2*B.card ≤ (Fintype.card H)^2*T.card + 2*g*(crowd T).card ∧
      ∀ y ∉ B, (P y).card = q ∧ P y ⊆ row u T y ∧ (P y : Set (Finset I)).PairwiseDisjoint id := by
  obtain ⟨u,avg⟩ := average H T g
  let B := misses u T q
  let P := fun y => thin (row u T y)
  have choose (y : H) : ∃ A ⊆ P y, y ∉ B → A.card = q := by
    by_cases hy : y ∈ B
    · exact ⟨∅,empty_subset _,fun h => (h hy).elim⟩
    have le : q ≤ (P y).card := not_lt.mp (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq le
    exact ⟨A,sub,fun _ => sz⟩
  choose A sub sz using choose
  refine ⟨u,B,A,?_,?_⟩
  · unfold B
    linarith only [cost u T eq,avg]
  · intro y hy
    exact ⟨sz y hy,fun _ h => (mem_sdiff.mp (sub y h)).1,
      fun _ ha _ hb ne => thin_disjoint _ (sub y ha) (sub y hb) ne⟩




end
end Green40Record.Head

/- Random heads for a spread construction. Outside one exceptional
set of explicitly bounded cardinality there are q pairwise disjoint
exact j-supports for each head. -/
namespace Green40Record
open Finset Green40Leaders
open scoped Classical
noncomputable section

theorem rf_spread_heads (H : Type) [AddCommGroup H] [Fintype H] (j d q : ℕ)
    (room : q*Fintype.card H ≤ d.choose j) :
    ∃ (u : Fin d → H) (B : Finset H) (P : H → Finset (Finset (Fin d))),
      (d.choose j - q*Fintype.card H)^2 * B.card ≤
      (Fintype.card H)^2 * d.choose j +
        2*(d.choose j - q*Fintype.card H)*d.choose j*j*(d-1).choose (j-1) ∧
      ∀ y ∉ B, (P y).card = q ∧ (∀ A ∈ P y, A.card = j ∧ total u A = y) ∧
        (P y : Set (Finset (Fin d))).PairwiseDisjoint id := by
  let T := (univ : Finset (Fin d)).powersetCard j
  let g := d.choose j - q*Fintype.card H
  have sz : T.card = d.choose j := by rw [show T = _ from rfl,card_powersetCard,card_univ,Fintype.card_fin]
  have eq : q*Fintype.card H + g = T.card := (Nat.add_sub_of_le room).trans sz.symm
  obtain ⟨u,B,P,bound,ok⟩ := Head.balanced H T eq
  refine ⟨u,B,P,?_,?_⟩
  · have cnt := Head.crowd_count (Fin d) j
    rw [Fintype.card_fin] at cnt
    rw [sz] at bound
    exact bound.trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left (2*g) cnt).trans_eq (by unfold g; ring)) _)
  · intro y hy
    obtain ⟨n,sub,dis⟩ := ok y hy
    refine ⟨n,?_,dis⟩
    intro A ha
    obtain ⟨a,e⟩ := mem_filter.mp (sub ha)
    exact ⟨(mem_powersetCard.mp a).2,e⟩


end
end Green40Record

/- Index the chosen disjoint supports at each good head by slopes.
The embeddings remember the actual positions and their exact sum.
A family is distinguishable both by head/slope and by its support. -/
namespace Green40Record.RFSpread
open Finset Green40Leaders
open scoped Classical
noncomputable section

theorem head_family (K : Type) [Fintype K] {Y : Type} [AddCommGroup Y] [Fintype Y]
    {j d : ℕ} {u : Fin d → Y} {B : Finset Y} {P : Y → Finset (Finset (Fin d))}
    (hP : ∀ y ∉ B, (P y).card = Fintype.card K ∧
      (∀ A ∈ P y, A.card = j ∧ total u A = y) ∧
      (P y : Set (Finset (Fin d))).PairwiseDisjoint id) :
    ∃ s : ↥(Bᶜ) × K → Fin j ↪ Fin d,
      (∀ e, ∑ a, u (s e a) = e.1.val) ∧
      (∀ e f : ↥(Bᶜ) × K, e.1.val = f.1.val → e.2 = f.2 → e = f) ∧
      (∀ e f, e.1.val = f.1.val → ∀ a b, s e a = s f b → e = f) ∧
      (∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) := by
  let E := ↥(Bᶜ) × K
  let p (y : ↥(Bᶜ)) : K ≃ ↥(P y.val) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,(hP y.val (mem_compl.mp y.property)).1])
  let A := fun e : E => (p e.1 e.2).val
  have good (e : E) := hP e.1.val (mem_compl.mp e.1.property)
  have mem (e : E) : A e ∈ P e.1.val := (p e.1 e.2).property
  have size (e : E) : (A e).card = j := ((good e).2.1 _ (mem e)).1
  have head (e : E) : total u (A e) = e.1.val := ((good e).2.1 _ (mem e)).2
  let b (e : E) : Fin j ≃ ↥(A e) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,size])
  let s (e : E) : Fin j ↪ Fin d := (b e).toEmbedding.trans (Function.Embedding.subtype _)
  have labels (e f : E) (h : e.1.val = f.1.val) (k : e.2 = f.2) : e = f :=
    Prod.ext (Subtype.ext h) k
  have same (e f : E) (h : e.1.val = f.1.val) (eq : A e = A f) : e = f := by
    obtain ⟨y,m⟩ := e
    obtain ⟨z,n⟩ := f
    have yz : y = z := Subtype.ext h
    subst z
    exact labels _ _ rfl ((p y).injective (Subtype.ext eq))
  refine ⟨s,?_,labels,?_,?_⟩
  · intro e
    exact ((b e).sum_comp (fun i : ↥(A e) => u i.val)).trans
      (((A e).sum_attach u).trans (head e))
  · intro e f h a c eq
    apply same e f h
    by_contra ne
    have fm : A f ∈ P e.1.val := h.symm ▸ mem f
    have clash : Disjoint (A e) (A f) := (good e).2.2 (mem e) fm ne
    exact disjoint_left.mp clash ((b e a).property) (show s e a ∈ A f by
      rw [eq]; exact (b f c).property)
  · intro e f incl
    have sub : A e ⊆ A f := by
      intro i hi
      obtain ⟨a,ea⟩ := (b e).surjective ⟨i,hi⟩
      obtain ⟨c,ec⟩ := incl a
      have eq : s e a = i := congrArg Subtype.val ea
      rw [←eq,ec]
      exact (b f c).property
    have eq := eq_of_subset_of_card_le sub ((size f).trans (size e).symm).le
    exact same e f ((head e).symm.trans ((congrArg (total u) eq).trans (head f))) eq


end
end Green40Record.RFSpread

/- Picking a head space and a list length at any prescribed precision.
All rounding is done on natural numbers. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}

theorem size_data (jp : 1 ≤ j) (np : 1 ≤ n) (qp : 1 ≤ q) (L : ℕ) :
    ∃ h d : ℕ, L ≤ d ∧ 0 < d ∧ (n+1)*(q*2^h) ≤ n*d.choose j ∧
      (n*d)^j ≤ (n+2)^j*(j.factorial*(q*2^h)) ∧ d.choose j ≤ 3^j*(q*2^h) := by
  let l := L+n*(j+3)+2
  let h := l^j
  let A := j.factorial*(q*2^h)
  have big : l^j < A := (Nat.lt_two_pow_self (n:=h)).trans_le
    ((Nat.le_mul_of_pos_left _ qp).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))
  have poss : ∃ x : ℕ, A ≤ x^j := ⟨A,Nat.le_self_pow (by omega) _⟩
  let m := Nat.find poss
  have lo : A ≤ m^j := Nat.find_spec poss
  have lm : l < m := lt_of_not_ge fun le => big.not_ge (lo.trans (Nat.pow_le_pow_left le _))
  have hi : (m-1)^j ≤ A :=
    (lt_of_not_ge (Nat.find_min poss (show m-1 < m by omega))).le
  let d := m + m/n + j + 1
  have pos : 0 < d := by unfold d;generalize m / n = z;omega
  have a : n*(d+1-j) ≥ (n+1)*m := by
    have t := Nat.mod_add_div m n
    have z := Nat.mod_lt m np
    rw [show d+1-j=m+m/n+2 by unfold d;generalize m / n = z;omega,mul_add,mul_add,add_mul]
    omega
  have b : n*d ≤ (n+2)*(m-1) := by
    have t := Nat.div_mul_le_self m n
    rw [mul_comm (m/n)] at t
    have le : n*j+3*n+2 ≤ m := by unfold l at lm;nlinarith
    have p : m-1+1=m := by omega
    apply Nat.le_of_add_le_add_right (b:=n+2)
    rw [←mul_add_one (n+2) (m-1),p]
    unfold d
    nlinarith
  have price : (n*d)^j ≤ (n+2)^j*A :=
    (Nat.pow_le_pow_left b j).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ hi)
  have fac := Nat.pow_sub_le_descFactorial d j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at fac
  have upper := Nat.descFactorial_le_pow d j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at upper
  refine ⟨h,d,by unfold l at lm;unfold d;generalize m / n = z;omega,pos,?_,price,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < j.factorial*n^(j-1) by positivity)
    calc
      _ = (n+1)*n^(j-1)*A := by unfold A;ring
      _ ≤ (n+1)^j*A := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n ≤ n+1 by omega) (j-1))).trans_eq
          (by rw [←pow_succ',Nat.sub_add_cancel jp])
      _ ≤ (n+1)^j*m^j := Nat.mul_le_mul_left _ lo
      _ ≤ n^j*(d+1-j)^j := by rw [←mul_pow,←mul_pow];exact Nat.pow_le_pow_left a j
      _ ≤ n^j*(j.factorial*d.choose j) := Nat.mul_le_mul_left _ fac
      _ = _ := by rw [show n^j=n^(j-1)*n by rw [←pow_succ,Nat.sub_add_cancel jp]];ring
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n^j*j.factorial by positivity)
    calc
      _ ≤ (n*d)^j := by rw [mul_assoc,mul_pow]; exact Nat.mul_le_mul_left _ upper
      _ ≤ (3*n)^j*A := price.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by unfold A;rw [mul_pow];ring

theorem pair_eq (jp : 1 ≤ j) (dp : 1 ≤ d) :
    d*(d-1).choose (j-1) = d.choose j*j := by
  simpa only [Nat.sub_add_cancel jp, Nat.sub_add_cancel dp] using
    Nat.add_one_mul_choose_eq (d-1) (j-1)



end
end Green40Record.RFSpread

/- The head selection error for large enough field and list. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}

theorem few_heads (np : 1 ≤ n) (dp : 0 < d)
    (qp : 0 < q) (hp : 0 < Q)
    (big : 2*n^3*3^j ≤ q) (long : 4*n^2*(3^j)^2*j^2*q ≤ d)
    (gain : q*Q ≤ n*G) (lim : R ≤ 3^j*(q*Q)) (link : d*W=R*j)
    (loss : G^2 * B ≤ Q^2 * R + 2*G*R*j*W) : n*B ≤ Q := by
  have gp : 0 < G := Nat.pos_of_mul_pos_right
    (show 0 < G*n from by rw [mul_comm]; exact lt_of_lt_of_le (by positivity) gain)
  have h1 : 2*n*Q*R ≤ G^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    calc
      _ ≤ n^2*(2*n*Q*(3^j*(q*Q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim)
      _ = (2*n^3*3^j)*(q*Q^2) := by ring
      _ ≤ q*(q*Q^2) := Nat.mul_le_mul_right _ big
      _ = (q*Q)^2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left gain 2).trans_eq (mul_pow n G 2)
  have h2 : 4*n*R*j*W ≤ Q*G := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n*d by positivity)
    calc
      _ = 4*n^2*R*j*(d*W) := by ring
      _ = 4*n^2*j^2*R^2 := by rw [link];ring
      _ ≤ 4*n^2*j^2*(3^j*(q*Q))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 2)
      _ = (4*n^2*(3^j)^2*j^2*q)*(Q*(q*Q)) := by ring
      _ ≤ d*(Q*(n*G)) := Nat.mul_le_mul long (Nat.mul_le_mul_left _ gain)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*G^2 by positivity)
  calc
    _ = 2*n*(G^2*B) := by ring
    _ ≤ 2*n*(Q^2 * R + 2*G*R*j*W) := Nat.mul_le_mul_left _ loss
    _ = Q*(2*n*Q*R) + G*(4*n*R*j*W) := by ring
    _ ≤ Q*G^2+G*(Q*G) := Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = _ := by ring

theorem choose_field (j n : ℕ) :
    ∃ a : ℕ, a ≠ 0 ∧ j ≤ 2^a ∧ 2*n^3*3^j ≤ 2^a ∧ 3*n+1 ≤ 2^a := by
  let a := 2*n^3*3^j+3*n+j+1
  have := Nat.lt_two_pow_self (n:=a)
  exact ⟨a,by unfold a;omega,by omega,by omega,by omega⟩

theorem gain_le (np : 1 ≤ n) (low : (n+1)*(q*Q) ≤ n*R) :
    q*Q ≤ R ∧ q*Q ≤ n*(R-q*Q) := by
  rw [add_mul,one_mul] at low
  exact ⟨Nat.le_of_mul_le_mul_left (by omega : n*(q*Q) ≤ n*R) np,
    by rw [Nat.mul_sub];omega⟩




end
end Green40Record.RFSpread

/- A common choice of maps suffices. No independence between
the success events for the different supports is needed. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}
open RFChar Green40HoleShadow Green40Leaders

theorem place (K : Type) [Field K] [Fintype K] {Y : Type} [AddCommGroup Y] [Fintype Y]
    (jp : 1 ≤ j) (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    {u : Fin d → Y} {B : Finset Y} {P : Y → Finset (Finset (Fin d))}
    (few : n*B.card ≤ Fintype.card Y)
    (hP : ∀ y ∉ B, (P y).card = Fintype.card K ∧
      (∀ A ∈ P y, A.card = j ∧ total u A = y) ∧
      (P y : Set (Finset (Fin d))).PairwiseDisjoint id) :
    ∃ w : Fin d × (Fin (2*Fintype.card Y) → K) → Y × Ambient K Y j,
      n*(shell w j)ᶜ.card ≤ 2*Fintype.card (Y × Ambient K Y j) := by
  let E := ↥(Bᶜ) × K
  let head := fun e : E => e.1.val
  let slope := fun e : E => e.2
  obtain ⟨s,sum,inj,sep,uniq⟩ := head_family K hP
  let t := 2*Fintype.card Y
  let T := U head slope s
  have span (e : E) : Fintype.card K^(j*t) ≤
      Fintype.card (⨆ a, T (s e a) : Submodule K (Ambient K Y j)) := by
    unfold T
    rw [span_U (head:=head) (slope:=slope) (s:=s) jp inj sep uniq,card_cut jp]
  obtain ⟨f,bound⟩ := rank_average T s t (card_U head slope s) span large
  let S := univ.filter fun e => Function.Injective (rankMix T (s e) f)
  let w := columns u head slope s f
  have hit := mark_count jp head slope inj S (shell w j) (fun e he _ hz =>
    mark_hit (head:=head) (slope:=slope) (s:=s) (f:=f) jp (sum e) (mem_filter.mp he).2 hz)
  refine ⟨w,?_⟩
  rw [Fintype.card_prod,card_ambient K Y jp]
  refine mark_error big (by have : 0 < Fintype.card Y := Fintype.card_pos
                            positivity) (card_le_univ B) few ?_ ?_ bound hit
  · rw [Fintype.card_prod,Fintype.card_coe,card_compl]
  · unfold S
    rw [card_filter_add_card_filter_not,card_univ]

theorem place_bound (K Y : Type) [Field K] [Fintype K] [AddCommGroup Y] [Fintype Y]
    (jp : 1 ≤ j) (np : 1 ≤ n) (dp : 0 < d)
    (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    (field : 2*n^3*3^j ≤ Fintype.card K)
    (long : 4*n^2*(3^j)^2*j^2*Fintype.card K ≤ d)
    (lo : (n+1)*(Fintype.card K*Fintype.card Y) ≤ n*d.choose j)
    (lim : d.choose j ≤ 3^j*(Fintype.card K*Fintype.card Y)) :
    ∃ w : Fin d × (Fin (2*Fintype.card Y) → K) → Y × Ambient K Y j,
      n*(shell w j)ᶜ.card ≤ 2*Fintype.card (Y × Ambient K Y j) := by
  obtain ⟨room,gain⟩ := gain_le np lo
  obtain ⟨u,B,P,loss,hP⟩ := rf_spread_heads Y j d (Fintype.card K) room
  have few := few_heads np dp Fintype.card_pos Fintype.card_pos field long gain lim
    (pair_eq jp dp) loss
  exact place K jp large big few hP



end
end Green40Record.RFSpread

/- Near-optimal covering up to a vanishing fraction of syndromes.
The two spaces and the exact list length are finite. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}
open Green40HoleShadow

theorem almost_field (K Y : Type) [Field K] [Module (ZMod 2) K] [Fintype K]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
    (jp : 1 ≤ j) (np : 1 ≤ n) (dp : 0 < d)
    (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    (field : 2*n^3*3^j ≤ Fintype.card K)
    (long : 4*n^2*(3^j)^2*j^2*Fintype.card K ≤ d)
    (lo : (n+1)*(Fintype.card K*Fintype.card Y) ≤ n*d.choose j)
    (price : (n*d)^j ≤ (n+2)^j*(j.factorial*(Fintype.card K*Fintype.card Y)))
    (lim : d.choose j ≤ 3^j*(Fintype.card K*Fintype.card Y)) :
    ∃ (I : Type) (_ : Fintype I) (H : Type) (_ : AddCommGroup H)
      (_ : Module (ZMod 2) H) (_ : Fintype H) (w : I → H),
      n*(shell w j)ᶜ.card ≤ 2*Fintype.card H ∧ Fintype.card H ≤ (Fintype.card I)^j ∧
      (n*Fintype.card I)^j ≤ (n+2)^j*(j.factorial*Fintype.card H) := by
  obtain ⟨w,good⟩ := place_bound K Y jp np dp large big field long lo lim
  have small := (gain_le np lo).1.trans (Nat.choose_le_pow d j)
  have split : Fintype.card (Y × Ambient K Y j) =
      Fintype.card K*Fintype.card Y*(Fintype.card K^(2*Fintype.card Y))^j := by
    rw [Fintype.card_prod,card_ambient K Y jp,←pow_mul,mul_comm (2*Fintype.card Y) j,
      pow_succ];ring
  have cols : Fintype.card (Fin d × (Fin (2*Fintype.card Y) → K)) =
      d*Fintype.card K^(2*Fintype.card Y) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
  refine ⟨Fin d × (Fin (2*Fintype.card Y) → K),inferInstance,Y × Ambient K Y j,
    inferInstance,inferInstance,inferInstance,w,?_,?_,?_⟩
  · convert! good using 5
    congr 2
    apply Subsingleton.elim
  · rw [split,cols,mul_pow d]
    exact Nat.mul_le_mul_right _ small
  · rw [split,cols,←mul_assoc n,mul_pow (n*d)]
    exact (Nat.mul_le_mul_right _ price).trans_eq (by ring)

theorem almost (jp : 1 ≤ j) (np : 1 ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (H : Type) (_ : AddCommGroup H)
      (_ : Module (ZMod 2) H) (_ : Fintype H) (w : I → H),
      n*(shell w j)ᶜ.card ≤ 2*Fintype.card H ∧ Fintype.card H ≤ (Fintype.card I)^j ∧
      (n*Fintype.card I)^j ≤ (n+2)^j*(j.factorial*Fintype.card H) := by
  obtain ⟨a,apos,large,field,big⟩ := choose_field j n
  obtain ⟨h,d,long,dp,lo,price,lim⟩ := size_data jp np (by positivity : 0 < (2:ℕ)^a)
    (4*n^2*(3^j)^2*j^2*2^a)
  let Y := Fin h → ZMod 2
  let K := GaloisField 2 a
  let _ : Fintype K := Fintype.ofFinite K
  have size : Fintype.card Y = 2^h := by simp [Y,ZMod.card]
  have order : Fintype.card K = 2^a := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a apos
  exact almost_field K Y jp np dp (large.trans order.ge)
    (big.trans order.ge) (field.trans order.ge) (by rw [order];exact long)
    (by rw [order,size];exact lo) (by rw [order,size];exact price) (by rw [order,size];exact lim)



end
end Green40Record.RFSpread

/- Pay for the remaining syndromes out of a relative length reserve.
This calculation keeps both finite score comparisons integral. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}
open Green40Research Green40HoleShadow Green40Shared
variable {m x N L D : ℕ}

theorem complete {H I : Type} [Fintype I] [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] {u : I → H}
    (jp : 1 ≤ j) (mp : 1 ≤ m)
    (small : (4*m^2*j)^j*(shell u j)ᶜ.card ≤ (Fintype.card I)^j) :
    ∃ x s : ℕ, ∃ w : Fin x → Fin s → ZMod 2, ExactCover j w ∧
      (m*x)^j*Fintype.card H ≤ ((m+1)*Fintype.card I)^j*2^s := by
  by_cases none : (shell u j)ᶜ = ∅
  · have all : ExactCover j u := by
      apply (exact_shell ..).mpr
      intro y
      by_contra no
      have h := mem_compl.mpr no
      rw [none] at h
      exact notMem_empty y h
    obtain ⟨s,w,cv,dim⟩ := Green40PairDrop.finite_tag all
    refine ⟨_,_,w,cv,?_⟩
    rw [dim]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
  obtain ⟨a,room,budget⟩ :=
    dyadic_room jp (card_pos.mpr (nonempty_iff_ne_empty.mpr none)) small
  obtain ⟨q,x,s,w,_,cap,dim,cv⟩ := RFTail.fill_tail jp room
  have le : m*(j*2^a) ≤ Fintype.card I :=
    (Nat.mul_le_mul_right _ (show m ≤ 2*m^2 by nlinarith)).trans budget
  have size : m*x ≤ (m+1)*Fintype.card I*q := by
    apply (Nat.mul_le_mul_left _ cap).trans
    rw [←mul_assoc,mul_add,add_mul m 1,one_mul]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left le _)
  refine ⟨x,s,w,cv,?_⟩
  rw [dim]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)).trans_eq
    (by rw [mul_pow _ q]; ring)

theorem exact_price (mp : 1 ≤ m) (mn : m ≤ n) (hp : 0 < Q)
    (first : (n*N)^j ≤ (n+2)^j*(j.factorial*Q))
    (last : (m*x)^j*Q ≤ ((m+1)*N)^j*D) :
    (m*x)^j ≤ (m+5)^j*(j.factorial*D) := by
  have cmp : (m+1)*(n+2) ≤ n*(m+5) := by nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Q*n^j by have : 0 < n := by omega
                                                        positivity)
  calc
    _ = ((m*x)^j*Q)*n^j := by ring
    _ ≤ ((m+1)*N)^j*D*n^j := Nat.mul_le_mul_right _ last
    _ = (m+1)^j*D*(n*N)^j := by rw [mul_pow,mul_pow n];ring
    _ ≤ (m+1)^j*D*((n+2)^j*(j.factorial*Q)) := Nat.mul_le_mul_left _ first
    _ = ((m+1)*(n+2))^j*(D*j.factorial*Q) := by rw [mul_pow];ring
    _ ≤ (n*(m+5))^j*(D*j.factorial*Q) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cmp _)
    _ = _ := by rw [mul_pow n];ring



end
end Green40Record.RFSpread

/- An exact finite template arbitrarily close to the sphere bound. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}
open Green40Research Green40HoleShadow
variable {m : ℕ}

theorem templates (jp : 1 ≤ j) (mp : 1 ≤ m) :
    ∃ x s : ℕ, ∃ w : Fin x → Fin s → ZMod 2,
      ExactCover j w ∧ (m*x)^j ≤ (m+5)^j*(j.factorial*2^s) := by
  let n := m+2*(4*m^2*j)^j
  have mn : m ≤ n := by unfold n; omega
  obtain ⟨I,A,H,L,M,P,w,miss,vol,price⟩ := almost jp (mp.trans mn)
  have room : (4*m^2*j)^j*(shell w j)ᶜ.card ≤ (Fintype.card I)^j := by
    apply le_trans _ vol
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 2*(4*m^2*j)^j ≤ n by unfold n;omega)).trans miss
  obtain ⟨x,s,z,cv,limit⟩ := complete jp mp room
  exact ⟨x,s,z,cv,exact_price mp mn Fintype.card_pos price limit⟩


end
end Green40Record.RFSpread

/- The sphere bound, including radius zero. -/
namespace Green40Record.RFSpread
open Green40
open scoped Pointwise

theorem f_lower (j : ℕ) : 1 ≤ Green40.f j := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) <|
    Filter.Eventually.of_forall fun n => le_iInf₂ fun V hV => ?_
  let add : V × hammingBall n j → 𝔽₂ n := fun p => p.1.val + p.2.val
  have onto : Function.Surjective add := by
    intro x
    have cover : x ∈ (V : Set (𝔽₂ n)) + hammingBall n j := hV ▸ Set.mem_univ x
    obtain ⟨a,ha,b,hb,eq⟩ := cover
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),eq⟩
  have size : Nat.card (𝔽₂ n) = 2^n := by simp [Nat.card_eq_fintype_card,𝔽₂,𝔽,ZMod.card]
  have count := Nat.card_le_card_of_surjective add onto
  rw [size,Nat.card_prod] at count
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),one_mul]
  exact_mod_cast count


end Green40Record.RFSpread

/- At radius zero the whole binary space has density one. -/
namespace Green40Record.RFSpread
open Green40
open scoped Pointwise

theorem f_zero : Green40.f 0 = 1 := by
  refine le_antisymm ?_ (f_lower 0)
  apply Filter.liminf_le_of_frequently_le'
  refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)
  let W : Submodule (ZMod 2) (𝔽₂ n) := ⊤
  have ball : hammingBall n 0 = {0} := by
    ext x
    simp [hammingBall,hammingNorm_eq_zero]
  have cover : IsCoveringSubspace n 0 W := by
    rw [IsCoveringSubspace,ball]
    simp [W]
  have size : Nat.card W = 2^n := by
    have top : Nat.card W = Nat.card (𝔽₂ n) := Nat.card_congr Submodule.topEquiv.toEquiv
    rw [top]
    simp [Nat.card_eq_fintype_card,𝔽₂,𝔽,ZMod.card]
  refine iInf₂_le_of_le W cover ?_
  rw [size,ball,ENNReal.div_le_iff (by positivity) (by finiteness)]
  simp


end Green40Record.RFSpread

/- Pass from the finite bounds to Green's original liminf. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}
open Green40Research Green40 Filter
open scoped ENNReal Topology

theorem score_bound {m : ℕ} (jp : 1 ≤ j) (mp : 1 ≤ m) :
    f j ≤ ENNReal.ofReal ((1+5/(m:ℝ))^j) := by
  obtain ⟨x,s,w,cv,cost⟩ := templates jp mp
  obtain ⟨p,_⟩ := cv 0
  have xp : 0 < x := lt_of_lt_of_le jp
    (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective p p.injective)
  apply (f_le_template_score cv xp).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
    Nat.cast_ofNat]
  have pos : (0:ℝ) < m := by exact_mod_cast (show 0 < m from mp)
  rw [show 1+5/(m:ℝ)=(m+5)/(m:ℝ) by field_simp,div_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((m:ℝ)^j),←mul_pow]
  exact_mod_cast cost

theorem f_eq_one (j : ℕ) : Green40.f j = 1 := by
  by_cases hj : j = 0
  · exact hj.symm ▸ f_zero
  apply le_antisymm _ (f_lower j)
  have zero : Tendsto (fun m : ℕ => 5/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have limit : Tendsto (fun m : ℕ => ENNReal.ofReal ((1+5/(m:ℝ))^j)) atTop (𝓝 1) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x:=(1:ℝ))).add zero).pow j)
    simpa only [add_zero,one_pow,ENNReal.ofReal_one,Function.comp_def] using h
  apply ge_of_tendsto limit
  filter_upwards [eventually_ge_atTop 1] with m mp using score_bound (by omega) mp

theorem bounded : ¬ Tendsto Green40.f atTop (𝓝 ⊤) := by
  intro h
  have eq : Green40.f = fun _ => 1 := funext f_eq_one
  rw [eq] at h
  exact ENNReal.one_ne_top (tendsto_nhds_unique tendsto_const_nhds h)




end
end Green40Record.RFSpread

theorem OMA.disproof : ¬ (type_of% @Green40.green_40.variants.arbitrary_subsets) := by
  intro h
  have hle : ∀ r, Green40.f_tilde r ≤ 1 := fun r =>
    (Green40.green_40.f_tilde_le_f r).trans_eq (Green40Record.RFSpread.f_eq_one r)
  have htop : (⊤ : ENNReal) ≤ 1 := le_of_tendsto' h hle
  exact ENNReal.one_ne_top (top_unique htop)
