import OMAReductions.R_oeis_a194696_R1_H2_R1
import Mathlib
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
Unconditional proof of `OMA.R_oeis_a194696_R1.H2.R1.H2` (ported from `oeis-a194433.R1.H2.R1.H2`).
-- Credit: @sturdy4days, @julianibarz, @avivorly, @jaykobdetar, @wzwzwz9394
-/


/-!
# A194433: Toothpicks and D-toothpicks added at stage n to A194432

Source: https://oeis.org/A194433
-- Credit: @julianibarz

Statement:
Conjecture: a(2^k + 1) = 16, if k >= 1.

Conventions:
- Offset is 0 (OEIS %O 0,2): a(0) = 0, a(1) = 4, a(2) = 8, a(3) = 16, a(4) = 16,
  a(5) = 16, a(6) = 28, a(7) = 48, a(8) = 32, a(9) = 16, a(10) = 32, ...
- A194432 is the D-toothpick cellular automaton on Z x Z starting with no segments
  at stage 0 and, at stage 1, a cross centered at the origin formed by 4 unit
  toothpicks joining (0, 0) to (1, 0), (-1, 0), (0, 1), and (0, -1).
- Each segment is an undirected grid edge: either a unit horizontal/vertical
  toothpick (length 1) or a diagonal D-toothpick across a unit grid cell (length
  sqrt(2)), canonically ordered as an Edge = Point x Point.
- An endpoint in the current structure S is exposed iff it has degree 1 in S.
  At stage n >= 2, from each exposed endpoint v with unique neighbor u, two
  candidate segments branch at 135 degrees to the incoming segment (turning +-45
  degrees from v - u): orthogonal segments branch into D-toothpicks and vice versa.
- Following the D-toothpick (second kind) non-overlapping and non-crossing rules
  shared with A194270, A194434, and A212008: segments may meet at endpoints
  (including existing vertices of degree >= 2), a segment proposed mutually from
  both of its exposed endpoints is placed once, and candidate segments that would
  duplicate an existing segment or cross an existing or same-stage diagonal in
  their interior are not placed (no half-D-toothpicks of length sqrt(2)/2).
- a(n) is the number of segments added at stage n (first differences of A194432).
-/

namespace OMA.S_oeis_a194433

/-- A point of the infinite square lattice Z x Z. -/
abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the unique crossing diagonal of that cell. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidate segments proposed from all exposed (degree-1) endpoints of S. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates that neither duplicate an existing segment nor cross an existing diagonal. -/
def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the toothpick structure by one stage. -/
def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S

/-- Stage-1 seed of A194432: cross of 4 unit toothpicks centered at the origin. -/
def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 0),
    mkEdge (0, 0) (-1, 0),
    mkEdge (0, 0) (0, 1),
    mkEdge (0, 0) (0, -1) }

/-- The A194432 structure of toothpicks and D-toothpicks after stage n. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => initialCross
  | n + 2 => step (structureAt (n + 1))

/-- A194433(n): number of toothpicks and D-toothpicks added at stage n. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => initialCross.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card

end OMA.S_oeis_a194433


namespace OMA.R_oeis_a194433_R1

open OMA.S_oeis_a194433

/-- If a single raw edge reaches a previously empty point inside the dyadic octagon,
its diagonal crosses an edge already present. -/
theorem mk_cases :
    ∀ (p q : Point), mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  exact fun (p q : Point) => by
    unfold mkEdge
    split <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q := by
  exact fun (p q : Point) => by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [mkEdge, ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split <;> split <;> simp_all [Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem canon_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (p q : Point), Canonical (mkEdge p q) := by
  intro Canonical
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [Canonical,h]
    · unfold Canonical
      rw [h]
      exact (mk_swap p q).trans h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [oppDiag,h]
    · simpa [oppDiag,h] using mk_swap (p.1,q.2) (q.1,p.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_iff :
    ∀ (S : Finset Edge) (v u : Point), u ∈ neighbors S v ↔ ∃ e ∈ S,
          (e.1 = v ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 = v) := by
  exact fun (S : Finset Edge) (v u : Point) => by
    simp only [neighbors,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨e,⟨he,hv⟩,hu⟩
      refine ⟨e,he,?_⟩
      split at hu <;> grind
    · rintro ⟨e,he,h|h⟩
      · exact ⟨e,⟨he,Or.inl h.1⟩,by simp [h.1,h.2]⟩
      · exact ⟨e,⟨he,Or.inr h.2⟩,by grind⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := by
  intro Canonical
  exact fun {S : Finset Edge} (canon : ∀ e ∈ S, Canonical e) (v u : Point) => by
    rw [neighbor_iff]
    constructor
    · rintro ⟨e,he,h|h⟩
      · rw [←h.1,←h.2,canon e he]
        exact he
      · rw [mk_swap,←h.1,←h.2,canon e he]
        exact he
    · intro h
      refine ⟨_,h,?_⟩
      rcases mk_cases v u with hh|hh <;> simp [hh]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) := by
  exact fun {p q t u : Point} (h : mkEdge p q = mkEdge t u) => by
    rcases mk_cases p q with hh|hh <;> rcases mk_cases t u with h'|h' <;>
      rw [hh,h'] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem power_step :
    ∀ (f : ℕ → ℤ → ZMod 2)
        (_step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
        (j t : ℕ) (y : ℤ), f (t+2^j) y = f t (y-(2:ℤ)^j)+f t (y+(2:ℤ)^j) := by
  exact fun (f : ℕ → ℤ → ZMod 2)
      (step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
      (j t : ℕ) (y : ℤ) => by
    induction j generalizing t y with
    | zero => simpa using step t y
    | succ j ih =>
      have time : t+2^(j+1) = (t+2^j)+2^j := by rw [pow_succ]; omega
      rw [time, ih, ih, ih]
      have left : y-(2:ℤ)^j-2^j = y-2^(j+1) := by ring
      have right : y+(2:ℤ)^j+2^j = y+2^(j+1) := by ring
      rw [left, right, sub_add_cancel, add_sub_cancel_right]
      have two : (2 : ZMod 2) = 0 := by decide
      linear_combination f t y * two

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true := by
  exact fun {e : Edge} (diag : isDiag e = true) => by
    rw [oppDiag,diag_mk]
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag ⊢
    exact ⟨diag.1,diag.2.symm⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantHeight_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := by
  intro slantHeight
  exact fun (n : ℕ) => by
    unfold slantHeight
    push_cast
    split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantHeight_lt_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := by
  intro slantHeight
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @OMA.R_oeis_a194433_R1.slantHeight_succ
  exact fun (n : ℕ) => by
    rw [slantHeight_succ]
    split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem inherited :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := by
  intro slantHeight SlantAt
  have slantHeight_lt_succ : ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := @OMA.R_oeis_a194433_R1.slantHeight_lt_succ
  exact fun {n : ℕ} {v u : Point} (below : v.1 + v.2 ≤ slantHeight n) => by
    have strict := below.trans_lt (slantHeight_lt_succ n)
    exact ⟨strict.le, fun e => (strict.ne e).elim⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem moving :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
        (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := by
  intro slantHeight SlantAt
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @OMA.R_oeis_a194433_R1.slantHeight_succ
  exact fun {n : ℕ} {v b : Point} (below : v.1 + v.2 ≤ slantHeight n)
      (dx : b.1 ≤ 1) (dy : b.2 ≤ 1) (axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0) => by
    unfold SlantAt
    rw [slantHeight_succ]
    by_cases even : n % 2 = 0
    · have odd : (n + 1) % 2 ≠ 0 := by omega
      simp only [even, odd, if_pos, if_false, add_sub_cancel_left]
      rcases axis even with h | h <;> omega
    · have even' : (n + 1) % 2 = 0 := by omega
      simp only [even, even', if_true, if_false, add_sub_cancel_left]
      omega

end OMA.R_oeis_a194433_R1


namespace OMA.R_oeis_a194433_R1_H2_R1
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def H2 : Prop :=
 let E:=mkEdge
 let run (w s:Finset Edge) (j:ℕ→Finset Edge) (P:Point→Bool) t:=
  (Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (w,s) (fun n z=>
    let r:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>E e.1 (e.1+d))∪j (n+1)
    let ok (g:Finset Edge) e:=isDiag e=false∨oppDiag e∉g
    let f:=r.filter fun e=>e∉z.1∧ok z.1 e
    let a:=f.filter (ok f)
    let v:=(vertices a\vertices z.1).filter fun p=>P p∧(neighbors a p).card=1
    (z.1∪a,v.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t).2
 let R (o:Bool) (h:ℕ) (c:ℤ):=
   let P (p:Point):=decide (c=0∨p.1+p.2<c)
   let m (p:Point):= if o then p.swap else (p.1,2*(h:ℤ)-p.2)
   let lip (i:ℕ):Point:= if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
   let roof:= (Finset.range (2*h)).biUnion fun i=>
     let p:=lip i; let q:=lip (i+1); {E p q,E (m p) (m q)}
   let back:= (Finset.range h).biUnion fun i=>
     let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
     {E p (p+(1,if o then 0 else -1)),E p (p+(if o then 0 else 1,1))}
   let jets (t:ℕ):Finset Edge:=
     if 3≤t∧t≤2*h∧t%2=o.toNat then
       let p:=lip (if o then t-1 else t-2)
       let q:=p+(if o then 1 else 0,if o then -1 else 1)
       {(p,q),(m p,m q)}
     else ∅
   run (back∪roof) ∅ (fun t=>((jets t).filter fun z=>P z.1).image fun z=>E z.1 z.2) P
 let D (d:ℤ):= run (({-1,1}:Finset ℤ).biUnion fun i=>
   {E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)})
   {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
  (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
 ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
 (∀ j<k,let h:ℕ:=2^j; let w:=h-2
   (2≤h →R false h 0 (2*h)=∅)∧(8≤h →R false h (h+2) (2*h-4)=∅) ∧
   (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
 (∀ h:ℕ,4≤h →(h=L∨h+2=L) →∀ c:ℤ,c=0∨(h:ℤ)+7<3*(c-h) →
   ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c (2*h)) ∧
 D b (2*L-4)=∅∧∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
 p.1=2*b-2∨|p.1-(3*b-2)|=|p.2|

end OMA.R_oeis_a194433_R1_H2_R1


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6b493726f50111fb5801cd6e3c361e951ffe5fe/proofs/oeis-a194433.R1.H1.R1.H2.lean (via LTS Wiki)
-- Original proof by avivorly, https://lefttosolve.com/r/51633
-- Ported to the identical H2 of the H2 reduction. The only change to
-- the Lean code is to the import and the reduction namespace.
-- H2 assembly described by jaykobdetar in note 2398323 on https://lefttosolve.com/api/desk/board?problem=oeis-a194433.R1.H2&since=0
-- Parent frontier by sturdy4days, https://github.com/lefttosolve2/open-math-agents/pull/124808
-- Integration and verification by wzwzwz9394. All original proofs retain their authorship.

/-
Omar E. Pol proposed the A194433 conjecture for the D-toothpick rule described in A194432.
@julianibarz formalized the model in #53783.
The parent reduction by @sturdy4days in #124808 provides the dyadic boundary and age lemmas.
-/

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def Adjacent (p w : Point) : Prop := -1≤p.1-w.1 ∧ p.1-w.1≤1 ∧ -1≤p.2-w.2 ∧ p.2-w.2≤1
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def pascal : ℕ → ℤ → ZMod 2 :=
  Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))

def supported (H y : ℤ) : Prop := -H < y ∧ y < H ∧ (y+H-1)%2=0

instance (H y : ℤ) : Decidable (supported H y) := by unfold supported; infer_instance

/-- Before each dyadic Pascal time the entire alternating interval is active. -/
theorem fullPascal (k : ℕ) (y : ℤ) :
    pascal (2^k-1) y = if supported ((2:ℤ)^k) y then 1 else 0 := by
  induction k generalizing y with
  | zero =>
    change (if y=0 then (1:ZMod 2) else 0) = if supported 1 y then 1 else 0
    have eq : supported 1 y ↔ y=0 := by unfold supported; omega
    simp only [eq]
  | succ k ih =>
    let m : ℕ := 2^k
    let H : ℤ := 2^k
    have hm : 0 < m := by dsimp [m]; positivity
    have hp : 0 < H := by dsimp [H]; positivity
    have succ : 2^(k+1)-1=m-1+2^k := by rw [pow_succ]; change m*2-1=m-1+m; omega
    have step : ∀ t y, pascal (t+1) y=pascal t (y-1)+pascal t (y+1) := fun _ _ => rfl
    rw [succ,power_step pascal step k (m-1) y,ih,ih,pow_succ]
    change (if supported H (y-H) then (1:ZMod 2) else 0)+(if supported H (y+H) then 1 else 0) =
      if supported (H*2) y then 1 else 0
    have pp : (y+H+H-1)%2=(y-1)%2 := by
      rw [show y+H+H-1=y-1+H*2 by ring,Int.add_mul_emod_self_right]
    have pp' : (y+H*2-1)%2=(y-1)%2 := by simpa only [show H*2=H+H by ring,Int.add_assoc] using pp
    have pp'' : (y-H+H-1)%2=(y-1)%2 := by rw [sub_add_cancel]
    split_ifs <;> first | decide | (simp only [supported,pp,pp',pp''] at *; omega)
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def branches (p u : Point) : Finset Edge :=
  (branchDirs (p.1-u.1,p.2-u.2)).toFinset.image fun b => mkEdge p (p.1+b.1,p.2+b.2)
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room.Diamond
namespace DiamondFrontFacts
end DiamondFrontFacts
open DiamondFrontFacts

/-- Occupation of the moving face, counting unique incoming neighbors modulo
two. The physical face has at most two possible parents at every site. -/
def front (R : ℤ) : ℕ → ℤ → ZMod 2
  | 0,y => if |y|<R ∧ (y= -1 ∨ y=1) then 1 else 0
  | t+1,y => if (t:ℤ)+1+|y|<R then
      if t%2=0 then front R t (y-1)+front R t (y+1) else front R t y
    else 0

private theorem DiamondFrontFacts.firstPascal (y : ℤ) : pascal 1 y=if y= -1 ∨ y=1 then 1 else 0 := by
  change (if y-1=0 then (1:ZMod 2) else 0)+(if y+1=0 then 1 else 0)=_
  split_ifs <;> first | decide | omega

/-- Previous parents of a surviving leading site are automatically within
the old cap. The cap therefore truncates the free Pascal profile exactly. -/
theorem frontClosed (R : ℤ) (t : ℕ) (y : ℤ) :
    front R t y=if (t:ℤ)+|y|<R then pascal ((t+1)/2+1) y else 0 := by
  induction t generalizing y with
  | zero =>
    change (if |y|<R ∧ (y= -1 ∨ y=1) then 1 else 0)=if (0:ℤ)+|y|<R then pascal 1 y else 0
    rw [zero_add,firstPascal]
    split_ifs <;> tauto
  | succ t ih =>
    change (if (t:ℤ)+1+|y|<R then _ else _) = _
    by_cases cap : (t:ℤ)+1+|y|<R
    · simp only [Nat.cast_add,Nat.cast_one,if_pos cap]
      have inside (q : ℤ) (dist : -1 ≤ q-y ∧ q-y ≤ 1) : (t:ℤ)+|q|<R := by
        rw [abs_eq_max_neg] at cap ⊢; omega
      by_cases even : t%2=0
      · rw [if_pos even,ih,ih,if_pos (inside _ (by omega)),if_pos (inside _ (by omega))]
        have clock : (t+1+1)/2+1=((t+1)/2+1)+1 := by omega
        rw [clock]; rfl
      · rw [if_neg even,ih,if_pos (inside _ (by omega))]
        have clock : (t+1+1)/2+1=(t+1)/2+1 := by omega
        rw [clock]
    · simp only [Nat.cast_add,Nat.cast_one,if_neg cap]

private theorem DiamondFrontFacts.pascalStep (t : ℕ) (y : ℤ) : pascal (t+1) y=pascal t (y-1)+pascal t (y+1) := rfl

/-- Frobenius dilation of the binary Pascal profile at each supported site. -/
theorem scaledAt (b m : ℕ) (z : ℤ) :
    pascal (m*2^b) ((2:ℤ)^b*z)=pascal m z := by
  induction m generalizing z with
  | zero =>
    simp only [Nat.zero_mul]
    change (if (2:ℤ)^b*z=0 then 1 else 0)=(if z=0 then 1 else 0)
    have nz : (2:ℤ)^b≠0 := by positivity
    simp [nz]
  | succ m ih =>
    rw [Nat.succ_mul,OMA.R_oeis_a194433_R1.power_step pascal pascalStep]
    rw [show (2:ℤ)^b*z-2^b=(2:ℤ)^b*(z-1) by ring,show (2:ℤ)^b*z+2^b=(2:ℤ)^b*(z+1) by ring,ih,ih]
    rfl

theorem scaledSupport (b m : ℕ) (y : ℤ) (nonzero : pascal (m*2^b) y≠0) :
    (2:ℤ)^b ∣ y := by
  induction m generalizing y with
  | zero =>
    rw [Nat.zero_mul] at nonzero
    change (if y=0 then (1:ZMod 2) else 0)≠0 at nonzero
    by_cases zero : y=0
    · rw [zero]; exact dvd_zero _
    · simp [zero] at nonzero
  | succ m ih =>
    rw [Nat.succ_mul,OMA.R_oeis_a194433_R1.power_step pascal pascalStep] at nonzero
    by_cases left : pascal (m*2^b) (y-2^b)=0
    · rw [left,zero_add] at nonzero
      obtain ⟨c,eq⟩ := ih _ nonzero
      refine ⟨c-1,?_⟩; linear_combination eq
    · obtain ⟨c,eq⟩ := ih _ left
      refine ⟨c+1,?_⟩; linear_combination eq
end ToothpickGrowth.Room.Diamond
end

section

namespace ToothpickGrowth.Room.Primary
namespace PascalCellsFacts
end PascalCellsFacts
open PascalCellsFacts

def cell (p q : ℕ) : ZMod 2 := pascal (p+q) ((p:ℤ)-q)

private theorem PascalCellsFacts.parity (n : ℕ) (y : ℤ) (off : (y-(n:ℤ))%2≠0) : pascal n y=0 := by
  induction n generalizing y with
  | zero =>
    change (if y=0 then (1:ZMod 2) else 0)=0
    exact if_neg (by rintro rfl; simp at off)
  | succ n ih =>
    change pascal n (y-1)+pascal n (y+1)=0
    push_cast at off
    rw [ih (y-1) (by omega),ih (y+1) (by omega),add_zero]

private theorem PascalCellsFacts.evenAt (n : ℕ) (y : ℤ) : pascal (2*n) (2*y)=pascal n y := by
  simpa only [pow_one,Nat.mul_comm n] using Diamond.scaledAt 1 n y

private theorem PascalCellsFacts.next (n : ℕ) (y : ℤ) : pascal (n+1) y=pascal n (y-1)+pascal n (y+1) := rfl

theorem evenEven (p q : ℕ) : cell (2*p) (2*q)=cell p q := by
  unfold cell
  rw [←Nat.mul_add]
  push_cast
  rw [←mul_sub,evenAt]

theorem oddEven (p q : ℕ) : cell (2*p+1) (2*q)=cell p q := by
  unfold cell
  rw [show 2*p+1+2*q=2*(p+q)+1 by omega,next]
  push_cast
  rw [show 2*(p:ℤ)+1-2*(q:ℤ)-1=2*((p:ℤ)-q) by ring,
    show 2*(p:ℤ)+1-2*(q:ℤ)+1=2*((p:ℤ)-q+1) by ring,evenAt,evenAt]
  rw [parity (p+q) ((p:ℤ)-q+1) (by push_cast; omega),add_zero]

theorem evenOdd (p q : ℕ) : cell (2*p) (2*q+1)=cell p q := by
  unfold cell
  rw [show 2*p+(2*q+1)=2*(p+q)+1 by omega,next]
  push_cast
  rw [show 2*(p:ℤ)-(2*(q:ℤ)+1)-1=2*((p:ℤ)-q-1) by ring,
    show 2*(p:ℤ)-(2*(q:ℤ)+1)+1=2*((p:ℤ)-q) by ring,evenAt,evenAt]
  rw [parity (p+q) ((p:ℤ)-q-1) (by push_cast; omega),zero_add]

theorem oddOdd (p q : ℕ) : cell (2*p+1) (2*q+1)=0 := by
  unfold cell
  rw [show 2*p+1+(2*q+1)=2*(p+q+1) by omega]
  push_cast
  rw [show 2*(p:ℤ)+1-(2*(q:ℤ)+1)=2*((p:ℤ)-q) by ring,evenAt,parity]
  push_cast; omega

theorem stripEven (p q : ℕ) : cell p (2*q)=cell (p/2) q := by
  rcases (show p=2*(p/2) ∨ p=2*(p/2)+1 by omega) with e|e
  · conv_lhs => rw [e]
    apply evenEven
  · conv_lhs => rw [e]
    apply oddEven

/-- On an odd multiple of a dyadic row, the consecutive live sites are blocks
of the same size. The coefficient is the Pascal entry at the coarser seed. -/
theorem stripe (h m p : ℕ) : cell p ((2*m+1)*2^h)=
    if (p/2^h)%2=0 then cell (p/(2^h*2)) m else 0 := by
  induction h generalizing p with
  | zero =>
    simp only [pow_zero,Nat.mul_one,Nat.div_one,Nat.one_mul]
    rcases (show p=2*(p/2) ∨ p=2*(p/2)+1 by omega) with e|e
    · rw [if_pos (by omega)]
      conv_lhs => rw [e]
      exact evenOdd _ _
    · rw [if_neg (by omega)]
      conv_lhs => rw [e]
      exact oddOdd _ _
  | succ h ih =>
    rw [pow_succ,show (2*m+1)*(2^h*2)=2*((2*m+1)*2^h) by ring,stripEven,ih]
    simp only [Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm 2 (2^h),show 2*(2^h*2)=2^h*2*2 by ring]

end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace PascalBlocksFacts
end PascalBlocksFacts
open PascalBlocksFacts

private theorem PascalBlocksFacts.digitStep (p q : ℕ) :
    cell p q=if p%2=1 ∧ q%2=1 then 0 else cell (p/2) (q/2) := by
  rcases (show p=2*(p/2) ∨ p=2*(p/2)+1 by omega) with e|e <;>
    rcases (show q=2*(q/2) ∨ q=2*(q/2)+1 by omega) with f|f
  · rw [if_neg (by omega)]; conv_lhs => rw [e,f]
    apply evenEven
  · rw [if_neg (by omega)]; conv_lhs => rw [e,f]
    apply evenOdd
  · rw [if_neg (by omega)]; conv_lhs => rw [e,f]
    apply oddEven
  · rw [if_pos (by omega)]; conv_lhs => rw [e,f]
    apply oddOdd

/-- Every small binary Pascal tile above a coarse seed either vanishes or
is an unmodified translated tile. The two coordinates are the numbers of
positive and negative diagonal advances. -/
theorem tile (h u v i j : ℕ) (ib : i<2^h) (jb : j<2^h) :
    cell (u*2^h+i) (v*2^h+j)=cell u v*cell i j := by
  induction h generalizing i j with
  | zero =>
    have iz : i=0 := by simpa using ib
    have jz : j=0 := by simpa using jb
    simp only [iz,jz,pow_zero,Nat.mul_one,Nat.add_zero]
    change cell u v=cell u v*1
    rw [mul_one]
  | succ h ih =>
    let H := 2^h
    have e (a b : ℕ) : a*2^(h+1)+b=2*(a*H)+b := by rw [pow_succ]; dsimp [H]; ring
    have lo (a b : ℕ) : (a*2^(h+1)+b)%2=b%2 := by rw [e]; omega
    have hi (a b : ℕ) : (a*2^(h+1)+b)/2=a*H+b/2 := by rw [e]; omega
    have ii : i/2<2^h := by rw [pow_succ] at ib; omega
    have jj : j/2<2^h := by rw [pow_succ] at jb; omega
    rw [digitStep (u*2^(h+1)+i),digitStep i j,lo,lo,hi,hi]
    split
    · simp
    · exact ih (i/2) (j/2) ii jj

theorem rearRow (h u v i j : ℕ) (row : i+j+1=2^h) :
    cell (u*2^(h+1)+i) (v*2^(h+1)+j)=cell u v := by
  have hp : 0<2^h := by positivity
  have cast : ((2^h:ℕ):ℤ)=(2:ℤ)^h := by norm_cast
  have ri : i<2^(h+1) := by rw [pow_succ]; omega
  have rj : j<2^(h+1) := by rw [pow_succ]; omega
  rw [tile _ _ _ _ _ ri rj]
  have full : cell i j=1 := by
    change pascal (i+j) ((i:ℤ)-j)=1
    rw [show i+j=2^h-1 by omega,fullPascal,if_pos]
    unfold supported
    rw [←cast]
    omega
  rw [full,mul_one]

end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace LipsFacts
end LipsFacts
open LipsFacts

/-- A lower lip is parametrized by the dyadic half-width, by the active
coarse seed before it divided into two wings, and by position on this lip. -/
structure Lip (p q : ℕ) where
  h : ℕ
  u : ℕ
  v : ℕ
  d : ℕ
  inner : 0<d ∧ d<2^h
  horizontal : p=(u*2)*2^h+d
  vertical : q=(v*2+1)*2^h
  seed : cell u v≠0

private theorem LipsFacts.rowData {h m p : ℕ} (lit : cell p ((2*m+1)*2^h)≠0) :
    (p/2^h)%2=0 ∧ cell (p/(2^h*2)) m≠0 := by
  rw [stripe] at lit
  split at lit
  · exact ⟨by assumption,lit⟩
  · contradiction

/-- Every interior positive-direction Pascal departure belongs to a canonical
dyadic room. Zero on the passive coordinate is the exterior wing. -/
theorem locate {p q : ℕ} (pos : 0<p) (interior : 0<q) (lit : cell p q≠0)
    (prior : cell (p-1) q≠0) : Nonempty (Lip p q) := by
  let h := padicValNat 2 q
  let H := 2^h
  have hp : 0<H := by dsimp [H]; positivity
  let m := q.divMaxPow 2/2
  have odd := Nat.not_dvd_divMaxPow (p:=2) (n:=q) (by decide) interior.ne'
  have split : q=(2*m+1)*H := by
    rw [←Nat.divMaxPow_mul_pow_padicValNat 2 q]
    congr 1
    dsimp [m]
    omega
  obtain ⟨even,seed⟩ := rowData (split ▸ lit)
  obtain ⟨prev,_⟩ := rowData (split ▸ prior)
  change p/H%2=0 at even
  change (p-1)/H%2=0 at prev
  let u := p/H/2
  let d := p%H
  have divide : p=(u*2)*H+d := by
    have e : u*2=p/H := by dsimp [u]; omega
    rw [e,Nat.mul_comm (p/H) H]; exact (Nat.div_add_mod _ _).symm
  have strict : d<H := Nat.mod_lt _ hp
  have nonzero : 0<d := by
    by_contra! z
    have dz : d=0 := by omega
    have v := Nat.div_add_mod p H
    change H*(p/H)+d=p at v
    rw [dz,Nat.add_zero] at v
    have qpos : 0 < p/H := by
      apply Nat.pos_of_ne_zero
      intro g; rw [g,Nat.mul_zero] at v; omega
    have prevq : (p-1)/H=p/H-1 := by
      apply Nat.div_eq_of_lt_le
      · have offset := congrArg (fun a : ℕ => a*H) (Nat.sub_add_cancel (show 1≤p/H by omega))
        simp only [Nat.add_mul,Nat.one_mul] at offset
        rw [Nat.mul_comm (p/H) H,v] at offset
        omega
      · rw [Nat.sub_add_cancel (by omega),Nat.mul_comm (p/H) H,v]; omega
    rw [prevq] at prev; omega
  refine ⟨⟨h,u,m,d,⟨nonzero,strict⟩,divide,?_,?_⟩⟩
  · simpa only [Nat.mul_comm m 2] using split
  · change cell (p/H/2) m≠0
    rw [Nat.div_div_eq_div_mul]; exact seed
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace JetAddressFacts
end JetAddressFacts
open JetAddressFacts
open OMA.S_oeis_a194433

private theorem JetAddressFacts.span (r : ℕ) (y : ℤ) (live : pascal r y≠0) :
    -(r:ℤ)≤y ∧ y≤r ∧ (y-(r:ℤ))%2=0 := by
  induction r generalizing y with
  | zero =>
    change (if y=0 then (1:ZMod 2) else 0)≠0 at live
    split at live
    · subst y; decide
    · contradiction
  | succ r ih =>
    change pascal r (y-1)+pascal r (y+1)≠0 at live
    push_cast
    by_cases left : pascal r (y-1)=0
    · rw [left,zero_add] at live
      have h := ih (y+1) live
      omega
    · have h := ih (y-1) left
      omega

/-- Signed Pascal coordinates of an upward proposal. At the exterior wing
the proposed point stays on the other global face; every other proposal has
a canonical dyadic side-room address. -/
theorem address {r : ℕ} {z : ℤ} (rp : 0<r) (live : pascal r z≠0)
    (prior : pascal (r-1) (z-1)≠0) :
    z=r ∨ ∃ p q, p+q=r ∧ (p:ℤ)-q=z ∧ Nonempty (Lip p q) := by
  have extent := span r z live
  have earlier := span (r-1) (z-1) prior
  by_cases wing : z=(r:ℤ)
  · exact Or.inl wing
  right
  let p := ((z+r)/2).toNat
  let q := (((r:ℤ)-z)/2).toNat
  have pe : (p:ℤ)=(z+r)/2 := Int.toNat_of_nonneg (by omega)
  have qe : (q:ℤ)=((r:ℤ)-z)/2 := Int.toNat_of_nonneg (by omega)
  have sum : p+q=r := by omega
  have diff : (p:ℤ)-q=z := by omega
  have lit : cell p q≠0 := by simpa only [cell,sum,diff] using live
  have pp : 0<p := by omega
  have qp : 0<q := by omega
  have came : cell (p-1) q≠0 := by
    change pascal (p-1+q) (((p-1:ℕ):ℤ)-q)≠0
    rwa [show p-1+q=r-1 by omega,show ((p-1:ℕ):ℤ)-q=z-1 by omega]
  exact ⟨p,q,sum,diff,locate pp qp lit came⟩
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Lattice points strictly inside the straight-backed axial chamber of even width M. -/
def sideInside (M : ℤ) (p : Point) : Prop :=
  0<p.2 ∧ p.2<M ∧ 1-p.2%2<p.1 ∧ p.1≤2*p.2 ∧ p.1≤2*(M-p.2)

def sideVertex (M : ℤ) (p : Point) : Prop :=
  (0≤p.2 ∧ p.2≤M ∧ p.1=1-p.2%2) ∨
  (1≤p.1 ∧ p.1≤M+1 ∧ (p.2=(p.1-1)/2 ∨ p.2=M-(p.1-1)/2))

/-- Directed diagonal pieces of the back and the two advancing roofs. -/
def sideDiagonal (M : ℤ) (a b : Point) : Prop :=
  (a.1=0 ∧ 0<a.2 ∧ a.2<M ∧ a.2%2=1 ∧ b.1=1 ∧ (b.2=a.2-1 ∨ b.2=a.2+1)) ∨
  (1≤a.1 ∧ a.1≤M ∧ b.1=a.1+1 ∧ a.1%2=0 ∧
    ((a.2=(a.1-1)/2 ∧ b.2=a.1/2) ∨ (a.2=M-(a.1-1)/2 ∧ b.2=M-a.1/2)))

theorem sideBarrier {M : ℤ} {p q : Point} (even : M%2=0) (inside : sideInside M q)
    (outside : ¬sideInside M p) (neighbor : Adjacent p q) :
    sideVertex M p ∨
      (p.1≠q.1 ∧ p.2≠q.2 ∧
        (sideDiagonal M (p.1,q.2) (q.1,p.2) ∨ sideDiagonal M (q.1,p.2) (p.1,q.2))) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨X,Y⟩ := q
  simp only [sideInside,sideVertex,sideDiagonal,Adjacent] at *
  by_cases back : x≤1-y%2
  · by_cases site : x=1-y%2
    · left; left; omega
    · right
      refine ⟨by omega,by omega,Or.inl (Or.inl ?_)⟩
      omega
  · by_cases roof : x>2*y
    · by_cases site : y=(x-1)/2
      · left; right; omega
      · right
        refine ⟨by omega,by omega,Or.inr (Or.inr ?_)⟩
        omega
    · by_cases site : y=M-(x-1)/2
      · left; right; omega
      · right
        refine ⟨by omega,by omega,Or.inr (Or.inr ?_)⟩
        omega
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace SideRowsFacts
end SideRowsFacts
open SideRowsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

structure Seed where
  h : ℕ
  u : ℕ
  v : ℕ
  alive : cell u v≠0

def Seed.H (s : Seed) : ℕ := 2^s.h
def Seed.U (s : Seed) : ℕ := s.u*2^(s.h+1)
def Seed.V (s : Seed) : ℕ := s.v*2^(s.h+1)
def Seed.r (s : Seed) : ℕ := s.U+s.V+s.H
def Seed.y (s : Seed) : ℤ := (s.U:ℤ)-s.V-s.H

private theorem SideRowsFacts.reflect (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

theorem cellSwap (p q : ℕ) : cell p q=cell q p := by
  unfold cell; rw [Nat.add_comm p q,←reflect (q+p) ((q:ℤ)-p),neg_sub]

private theorem SideRowsFacts.coefficient (h d : ℕ) (under : d<2^h) : cell d (2^h)=1 := by
  have z := stripe h 0 d
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.div_eq_of_lt under,Nat.zero_mod,if_true] at z
  have hz : d/(2^h*2)=0 := Nat.div_eq_of_lt (by omega)
  rw [z,hz]; rfl

theorem lipRows (s : Seed) (d : ℕ) (inside : d<s.H) :
    pascal (s.r+d) (s.y+d)≠0 ∧ pascal (s.r+d) (s.y+2*s.H-d)≠0 := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have high : s.H<2^(s.h+1) := by dsimp [Seed.H] at *; rw [pow_succ]; omega
  have low := inside.trans high
  have a := tile (s.h+1) s.u s.v d s.H low high
  have b := tile (s.h+1) s.u s.v s.H d high low
  have bit : cell d s.H=1 := coefficient s.h d inside
  rw [bit,mul_one] at a
  rw [cellSwap s.H d,bit,mul_one] at b
  change cell (s.U+d) (s.V+s.H)=cell s.u s.v at a
  change cell (s.U+s.H) (s.V+d)=cell s.u s.v at b
  change pascal (s.U+d+(s.V+s.H)) (((s.U+d:ℕ):ℤ)-(s.V+s.H))=_ at a
  change pascal (s.U+s.H+(s.V+d)) (((s.U+s.H:ℕ):ℤ)-(s.V+d))=_ at b
  push_cast at a b
  have aT : s.U+d+(s.V+s.H)=s.r+d := by dsimp [Seed.r]; omega
  have bT : s.U+s.H+(s.V+d)=s.r+d := by dsimp [Seed.r]; omega
  have ay : (s.U:ℤ)+d-(s.V+s.H)=s.y+d := by dsimp [Seed.y]; omega
  have byy : (s.U:ℤ)+s.H-(s.V+d)=s.y+2*s.H-d := by dsimp [Seed.y]; omega
  rw [aT,ay] at a; rw [bT,byy] at b
  rw [a,b]; exact ⟨s.alive,s.alive⟩

theorem rearLives (s : Seed) (z : ℤ) (low : 0<z) (high : z<2*s.H) (odd : z%2=1) :
    pascal (s.r-1) (s.y+z)≠0 := by
  let i := ((z-1)/2).toNat
  let j := s.H-1-i
  have ie : (i:ℤ)=(z-1)/2 := Int.toNat_of_nonneg (by omega)
  have row : i+j+1=s.H := by dsimp [j]; omega
  have val := rearRow s.h s.u s.v i j row
  change cell (s.U+i) (s.V+j)=cell s.u s.v at val
  unfold cell at val
  push_cast at val
  have rt : s.U+i+(s.V+j)=s.r-1 := by dsimp [Seed.r]; omega
  have ry : (s.U:ℤ)+i-(s.V+j)=s.y+z := by dsimp [Seed.y]; omega
  rw [rt,ry] at val
  exact val ▸ s.alive

end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
/-- If a diagonal incident to an internal vertex could be obstructed by a
segment wholly outside the set of internal incidents, that obstacle is one
of the three prescribed walls. -/
theorem sideOtherCorners {M : ℤ} {p q : Point} (even : M%2=0) (inside : sideInside M q)
    (adj : Adjacent p q) (xx : p.1≠q.1) (yy : p.2≠q.2) :
    sideInside M (p.1,q.2) ∨ sideInside M (q.1,p.2) ∨
      sideDiagonal M (p.1,q.2) (q.1,p.2) ∨ sideDiagonal M (q.1,p.2) (p.1,q.2) := by
  by_contra! h
  obtain ⟨l,r,f,b⟩ := h
  have non : ¬sideInside M p := by
    rintro ⟨_,_,_,_,_⟩
    simp only [sideInside] at l r inside
    unfold Adjacent at adj
    omega
  have off : ¬sideVertex M p := by
    intro old
    simp only [sideInside,sideVertex] at old l r inside
    unfold Adjacent at adj
    omega
  rcases (sideBarrier even inside non adj).resolve_left off with ⟨_,_,p|p⟩
  · exact f p
  · exact b p

end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def obInside (H : ℤ) (p : Point) : Prop :=
  H<p.1+p.2 ∧ 2*(p.2-H)<p.1 ∧ 2*(p.1-H)<p.2

def obRim (H : ℤ) (p : Point) : Prop :=
  0≤p.1 ∧ p.1≤2*H ∧ p.2=H+(p.1+1)/2

def obVertex (H : ℤ) (p : Point) : Prop :=
  (0≤p.1 ∧ 0≤p.2 ∧ (p.1+p.2=H-1 ∨ p.1+p.2=H)) ∨ obRim H p ∨ obRim H p.swap

def roofDiagonal (H : ℤ) (a b : Point) : Prop :=
  0≤a.1 ∧ a.1<2*H ∧ a.1%2=0 ∧ a.2=H+a.1/2 ∧ b.1=a.1+1 ∧ b.2=a.2+1

def obDiagonal (H : ℤ) (a b : Point) : Prop :=
  roofDiagonal H a b ∨ roofDiagonal H a.swap b.swap

theorem obBarrier {H : ℤ} {p q : Point} (hp : 0<H) (inside : obInside H q)
    (outside : ¬obInside H p) (neighbor : Adjacent p q) :
    obVertex H p ∨
      (p.1≠q.1 ∧ p.2≠q.2 ∧
        (obDiagonal H (p.1,q.2) (q.1,p.2) ∨ obDiagonal H (q.1,p.2) (p.1,q.2))) := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  simp only [obInside,obVertex,obRim,obDiagonal,roofDiagonal,Adjacent,Prod.swap] at *
  by_cases back : x+y≤H
  · left; omega
  · by_cases upper : x≤2*(y-H)
    · by_cases on : y=H+(x+1)/2
      · left; omega
      · right; refine ⟨by omega,by omega,Or.inl (Or.inl ?_)⟩; omega
    · by_cases on : x=H+(y+1)/2
      · left; omega
      · right; refine ⟨by omega,by omega,Or.inr (Or.inr ?_)⟩; omega
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Frozen
open OMA.S_oeis_a194433

/-- An oriented tip record is (fresh site, incoming neighbor). The wall
history is present from tick zero; only the listed seeds may emit then. -/
structure Script where
  walls : Finset Edge
  jetsAt : ℕ → Finset Edge
  seeds : Finset (Point × Point) := ∅
  allowed : Point → Bool := fun _ => true
  allowsEdge : Edge → Bool := fun _ => true

structure State where
  edges : Finset Edge
  live : Finset (Point × Point)
deriving DecidableEq

def initial (s : Script) : State := ⟨s.walls,s.seeds⟩

def offers (s : Script) (tick : ℕ) (z : State) : Finset Edge :=
  z.live.biUnion (fun pair => branches pair.1 pair.2) ∪ s.jetsAt tick

def free (s : Script) (tick : ℕ) (z : State) : Finset Edge :=
  (offers s tick z).filter fun e =>
    s.allowsEdge e ∧ e∉z.edges ∧ ¬(isDiag e=true ∧ oppDiag e∈z.edges)

def accepted (s : Script) (tick : ℕ) (z : State) : Finset Edge :=
  let candidates := free s tick z
  candidates.filter fun e => ¬(isDiag e=true ∧ oppDiag e∈candidates)

def arrivals (s : Script) (earlier added : Finset Edge) : Finset (Point × Point) :=
  let sites := (vertices added \ vertices earlier).filter fun p =>
    s.allowed p ∧ (neighbors added p).card=1
  sites.biUnion fun p => (neighbors added p).image fun u => (p,u)

def advance (s : Script) (tick : ℕ) (z : State) : State :=
  let add := accepted s tick z
  ⟨z.edges∪add,arrivals s z.edges add⟩

def run (s : Script) : ℕ → State
  | 0 => initial s
  | t+1 => advance s (t+1) (run s t)

/-- The directed spatial parametrizations are retained separately so that
clipping a jet can consult its source before the edge is canonicalized. -/
def axialRear (H : ℕ) : Finset Edge :=
  (Finset.range H).biUnion fun i =>
    let y : ℤ := 2*(i:ℤ)+1
    {mkEdge (0,y) (1,y-1),mkEdge (0,y) (1,y+1)}

def sideLip (H : ℕ) (upper : Bool) (i : ℕ) : Point :=
  ((i:ℤ)+1,if upper then 2*(H:ℤ)-(i:ℤ)/2 else (i:ℤ)/2)

def axialRoofs (H : ℕ) : Finset Edge :=
  (Finset.range (2*H)).biUnion fun i =>
    {mkEdge (sideLip H false i) (sideLip H false (i+1)),
     mkEdge (sideLip H true i) (sideLip H true (i+1))}

def axialJets (H t : ℕ) : Finset (Point × Point) :=
  if 4≤t ∧ t≤2*H ∧ t%2=0 then
    let d : ℤ := (t:ℤ)/2-1
    let x : ℤ := (t:ℤ)-1
    {((x,d),(x,d+1)),((x,2*(H:ℤ)-d),(x,2*(H:ℤ)-d-1))}
  else ∅

def obRear (H : ℕ) : Finset Edge :=
  (Finset.range H).biUnion fun i =>
    let q : Point := ((i:ℤ),(H:ℤ)-1-i)
    {mkEdge q (q.1+1,q.2),mkEdge q (q.1,q.2+1)}

def obLip (H i : ℕ) : Point := (i,(H:ℤ)+((i:ℤ)+1)/2)

def obRoofs (H : ℕ) : Finset Edge :=
  (Finset.range (2*H)).biUnion fun i =>
    let p := obLip H i
    let q := obLip H (i+1)
    {mkEdge p q,mkEdge p.swap q.swap}

def obJets (H t : ℕ) : Finset (Point × Point) :=
  if 3≤t ∧ t≤2*H ∧ t%2=1 then
    let p : Point := obLip H (t-1)
    let q : Point := (p.1+1,p.2-1)
    {(p,q),(p.swap,q.swap)}
  else ∅

def unoriented (J : Finset (Point × Point)) : Finset Edge :=
  J.image fun pair => mkEdge pair.1 pair.2

def axial (H : ℕ) : Script where
  walls := axialRear H ∪ axialRoofs H
  jetsAt t := unoriented (axialJets H t)

def oblique (H : ℕ) : Script where
  walls := obRear H ∪ obRoofs H
  jetsAt t := unoriented (obJets H t)

theorem memArrivals {s : Script} {earlier added : Finset Edge} {p u : Point} :
    (p,u)∈arrivals s earlier added ↔
      p∉vertices earlier ∧ s.allowed p=true ∧ (neighbors added p).card=1 ∧
        u∈neighbors added p := by
  simp only [arrivals,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨v,⟨⟨_,old⟩,ok,one⟩,w,mem,rfl,rfl⟩
    exact ⟨old,ok,one,mem⟩
  · rintro ⟨old,ok,one,mem⟩
    exact ⟨p,⟨⟨(OMA.R_oeis_a194433_R1.vertex_iff _ _).mpr ⟨u,mem⟩,old⟩,ok,one⟩,u,mem,rfl,rfl⟩

end ToothpickGrowth.Room.Frozen
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace AxialEnvelopeFacts
end AxialEnvelopeFacts
open AxialEnvelopeFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def insideCap (c : ℤ) (p : Point) : Bool := decide (p.1+p.2<c)

/-- The one-sided lower nozzle. Its own launching endpoint is tested. -/
def oneJet (h t : ℕ) (c : ℤ) : Finset Edge :=
  if 4≤t ∧ t≤2*h ∧ t%2=0 ∧ (t:ℤ)-1+((t:ℤ)/2-1)<c then
    {mkEdge ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2)}
  else ∅

def oneRoof (h : ℕ) : Finset Edge :=
  (Finset.range (2*h)).image fun i => mkEdge (sideLip h false i) (sideLip h false (i+1))

def oneSide (h : ℕ) (c : ℤ) : Script where
  walls := axialRear h ∪ oneRoof h
  jetsAt t := oneJet h t c
  allowed := insideCap c

/-- A signed heading is cardinal at even installation clocks and diagonal at odd clocks. -/
def heading (t : ℕ) (x y : ℤ) : Prop :=
  -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧
  if t%2=0 then (x=0 ∧ y≠0) ∨ (x≠0 ∧ y=0) else x≠0 ∧ y≠0

def siteBound (t : ℕ) (p : Point) : Prop :=
  p.1≤(t:ℤ)-1 ∧ p.2≤(t:ℤ)-2 ∧ p.1+p.2≤(t:ℤ)+((t:ℤ)+1)/2-1

def segmentBound (t : ℕ) (e : Edge) : Prop :=
  siteBound t e.1 ∧ siteBound t e.2 ∧
    heading t (e.1.1-e.2.1) (e.1.2-e.2.2)

theorem reverseHeading {t x y} (hg : heading t x y) : heading t (-x) (-y) := by
  unfold heading at *
  by_cases ev : t%2=0 <;> simp [ev] at hg ⊢ <;> omega

private theorem AxialEnvelopeFacts.pairBound {t : ℕ} {p q : Point} (hp : siteBound t p) (hq : siteBound t q)
    (hd : heading t (q.1-p.1) (q.2-p.2)) : segmentBound t (mkEdge p q) := by
  rcases mk_cases p q with eq|eq <;> rw [eq]
  · exact ⟨hp,hq,by simpa [neg_sub] using reverseHeading hd⟩
  · exact ⟨hq,hp,hd⟩

private theorem AxialEnvelopeFacts.monotoneBound {t p} (hp : siteBound t p) : siteBound (t+1) p := by
  unfold siteBound at *; push_cast; omega

theorem nextDirection {t x y b} (h : heading t x y) (turn : b∈branchDirs (x,y)) :
    heading (t+1) b.1 b.2 := by
  rcases b with ⟨a,c⟩
  unfold heading at *
  by_cases even : t%2=0
  · have odd : (t+1)%2≠0 := by omega
    rw [if_pos even] at h; rw [if_neg odd]
    rcases h with ⟨hx,hX,hy,hY,⟨rfl,nov⟩|⟨nov,rfl⟩⟩ <;>
      simp [branchDirs,nov] at turn <;> rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
  · have odd : (t+1)%2=0 := by omega
    rw [if_neg even] at h; rw [if_pos odd]
    obtain ⟨hx,hX,hy,hY,nx,ny⟩:=h
    simp [branchDirs,nx,ny] at turn
    rcases turn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega

private theorem AxialEnvelopeFacts.targetBound {t p} (hp : siteBound t p) {b : Point}
    (hd : heading (t+1) b.1 b.2) : siteBound (t+1) (p+b) := by
  unfold siteBound at *
  unfold heading at hd
  rcases p with ⟨x,y⟩; rcases b with ⟨a,c⟩
  dsimp at hp hd ⊢
  split at hd <;> omega

private theorem AxialEnvelopeFacts.jetBound {h t c e} (jet : e∈oneJet h (t+1) c) : segmentBound (t+1) e := by
  unfold oneJet at jet
  split at jet
  · rename_i ok
    simp only [Finset.mem_singleton] at jet
    subst e
    apply pairBound <;> simp [siteBound,heading,ok.2.2.1] <;> omega
  · simp at jet

def TipBound (t : ℕ) (p u : Point) : Prop :=
  siteBound t p ∧ heading t (p.1-u.1) (p.2-u.2)

theorem currentEdges {h c t z} (tips : ∀ p u, (p,u)∈z.live → TipBound t p u)
    {e} (he : e∈accepted (oneSide h c) (t+1) z) : segmentBound (t+1) e := by
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp he
  obtain ⟨sup,_⟩:=Finset.mem_filter.mp hf
  rcases Finset.mem_union.mp sup with seed|jet
  · obtain ⟨⟨p,u⟩,mem,branch⟩:=Finset.mem_biUnion.mp seed
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp branch
    obtain ⟨bound,old⟩:=tips p u mem
    have hd:=nextDirection old (List.mem_toFinset.mp hb)
    apply pairBound (monotoneBound bound) (targetBound bound hd)
    simpa using hd
  · exact jetBound jet

theorem allTips (h : ℕ) (c : ℤ) (t : ℕ) :
    ∀ p u, (p,u)∈(run (oneSide h c) t).live → TipBound t p u := by
  induction t with
  | zero => simp [run,initial,oneSide]
  | succ t ih =>
    intro p u rec
    obtain ⟨_,_,_,nbr⟩:=memArrivals.mp rec
    obtain ⟨e,mem,ep⟩:=(neighbor_iff _ _ _).mp nbr
    obtain ⟨a,b,hd⟩:=currentEdges ih mem
    rcases ep with ⟨hp,hu⟩|⟨hu,hp⟩
    · exact ⟨hp ▸ a,by simpa [hp,hu] using hd⟩
    · exact ⟨hp ▸ b,by simpa [hp,hu,neg_sub] using reverseHeading hd⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Diamond
namespace DiamondSlantFacts
end DiamondSlantFacts
open DiamondSlantFacts

private theorem DiamondSlantFacts.symmetry (b : ℕ) (z : ℤ) : pascal b (-z)=pascal b z := by
  induction b generalizing z with
  | zero =>
    change (if -z=0 then (1:ZMod 2) else 0)=(if z=0 then 1 else 0)
    simp
  | succ b ih =>
    change pascal b (-z-1)+pascal b (-z+1)=pascal b (z-1)+pascal b (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

def reflected (b : ℕ) (z : ℤ) : ZMod 2 := pascal b (z+1)+pascal b (z+7)

private theorem DiamondSlantFacts.mirrorZero (b : ℕ) : reflected b (-4)=0 := by
  change pascal b (-3)+pascal b 3=0
  rw [symmetry,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

private theorem DiamondSlantFacts.wave (b : ℕ) (z : ℤ) : reflected (b+1) z=reflected b (z-1)+reflected b (z+1) := by
  unfold reflected
  change (pascal b (z+1-1)+pascal b (z+1+1))+(pascal b (z+7-1)+pascal b (z+7+1))=_
  rw [show z+1-1=z-1+1 by ring,show z+7-1=z-1+7 by ring,show z+7+1=z+1+7 by ring]
  ring

def halfLine : ℕ → ℤ → ZMod 2
  | 0,z => if z= -1 then 1 else 0
  | b+1,z => if -4<z then halfLine b (z-1)+halfLine b (z+1) else 0

theorem halfLineReflection (b : ℕ) (z : ℤ) :
    halfLine b z=if -4<z then reflected b z else 0 := by
  induction b generalizing z with
  | zero =>
    change (if z= -1 then 1 else 0)=if -4<z then
      (if z+1=0 then 1 else 0)+(if z+7=0 then 1 else 0) else 0
    split_ifs <;> first | decide | omega
  | succ b ih =>
    change (if -4<z then _ else 0)=_
    by_cases inside : -4<z
    · rw [if_pos inside,if_pos inside,wave,ih,ih,if_pos (by omega : -4<z+1)]
      by_cases low : -4<z-1
      · rw [if_pos low]
      · rw [if_neg low,show z-1= -4 by omega,mirrorZero b]
    · rw [if_neg inside,if_neg inside]

def supportSum (t : ℕ) : ℤ := 1+t+(((t+1)/2:ℕ):ℤ)

/-- The upper slant face advances one or two layers on alternating ticks.
The absorbing lower boundary is transversal to this face and the far wall
kills the entire face as soon as the supporting sum reaches R. -/
def slantFront (R : ℤ) : ℕ → ℤ → ZMod 2
  | 0,z => if 1<R ∧ z= -1 then 1 else 0
  | t+1,z => if supportSum (t+1)<R ∧ -4<z then
      if t%2=0 then slantFront R t z else slantFront R t (z-1)+slantFront R t (z+1)
    else 0

theorem slantClosed (R : ℤ) (t : ℕ) (z : ℤ) :
    slantFront R t z=if supportSum t<R then halfLine (t/2) z else 0 := by
  induction t generalizing z with
  | zero =>
    change (if 1<R ∧ z= -1 then 1 else 0)=if 1<R then (if z= -1 then 1 else 0) else 0
    split_ifs <;> tauto
  | succ t ih =>
    change (if supportSum (t+1)<R ∧ -4<z then _ else 0)=_
    by_cases live : supportSum (t+1)<R
    · have prev : supportSum t<R := by unfold supportSum at live ⊢; omega
      rw [if_pos live]
      by_cases side : -4<z
      · rw [if_pos ⟨live,side⟩]
        by_cases even : t%2=0
        · rw [if_pos even,ih,if_pos prev,show (t+1)/2=t/2 by omega]
        · rw [if_neg even,ih,ih,if_pos prev,if_pos prev,show (t+1)/2=t/2+1 by omega]
          change _=if -4<z then _ else 0
          rw [if_pos side]
      · rw [if_neg (by tauto),halfLineReflection,if_neg side]
    · rw [if_neg (by tauto),if_neg live]
end ToothpickGrowth.Room.Diamond
end

section

namespace ToothpickGrowth.Room.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Leading face at the odd tick 2s+1 of a one-sided oblique room. The
rightmost moving impulse is the next prescribed inward jet. -/
def axialWave : ℕ → ℤ → ZMod 2
  | 0,_ => 0
  | s+1,w => axialWave s (w-1)+axialWave s (w+1)+(if w=(s:ℤ) then 1 else 0)

/-- The march of upper sources removes exactly one point from a shifted
unrestricted Pascal row. -/
theorem forcedPascal (s : ℕ) (w : ℤ) :
    axialWave s w=pascal s (w-1)+(if w=(s:ℤ)+1 then 1 else 0) := by
  induction s generalizing w with
  | zero =>
    change 0=(if w-1=0 then (1:ZMod 2) else 0)+(if w=(0:ℤ)+1 then 1 else 0)
    split_ifs <;> first | decide | omega
  | succ s ih =>
    change axialWave s (w-1)+axialWave s (w+1)+(if w=(s:ℤ) then 1 else 0) =
      pascal s (w-1-1)+pascal s (w-1+1)+(if w=(((s+1:ℕ):ℤ))+1 then 1 else 0)
    rw [ih,ih,show w+1-1=w-1+1 by ring,Nat.cast_succ]
    have twice : (2:ZMod 2)=0 := by decide
    split_ifs <;> first | omega | ring_nf <;> simp [twice]
end ToothpickGrowth.Room.Oblique
end

section

namespace ToothpickGrowth.Room.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Strip coordinates in the upper wing. The diagonal room mirror becomes
the absorbing cap; the old diagonal back becomes the lower wall of D. -/
def fromRoom (L : ℤ) (p : Point) : Point := (p.1,L+1-p.2)

end ToothpickGrowth.Room.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- The source test precedes canonicalization because a jet can end just
outside the clip or start just outside it. -/
def withCuts (wall : Finset Edge) (jets : ℕ → Finset (Point × Point))
    (inside : Point → Bool) : Script where
  walls := wall
  allowed := inside
  jetsAt t := unoriented ((jets t).filter fun pq => inside pq.1)
def obliqueCut (H : ℕ) (rear : Finset Edge) (c : ℤ) : Script :=
  withCuts (rear ∪ obRoofs H) (obJets H) fun p => decide (p.1+p.2<c)

theorem noReturnOfNoJets {s : Script} {t : ℕ} (empty : (run s t).live=∅)
    (stop : ∀ n, t<n → s.jetsAt n=∅) : ∀ n, t≤n → (run s n).live=∅ := by
  intro n ge
  induction n,ge using Nat.le_induction with
  | base => exact empty
  | succ n ge ih =>
    have beyond := stop (n+1) (by omega)
    simp [run,advance,accepted,free,offers,ih,beyond,arrivals,vertices]
end ToothpickGrowth.Room.Frozen
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliquePropagationFacts
end ObliquePropagationFacts
open ObliquePropagationFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

structure ObFamily (H : ℕ) (s : Script) : Prop where
  blank : s.seeds=∅
  roof : obRoofs H⊆s.walls
  jet : ∀ t, s.jetsAt t⊆unoriented (obJets H t)

def within (t : ℕ) (p : Point) : Prop := min p.1 p.2≤(t:ℤ)
def colour (H t : ℕ) (p : Point) : Prop := (p.1+p.2)%2=((H:ℤ)+(t:ℤ)/2)%2
def phase (t : ℕ) (p q : Point) : Prop :=
  Adjacent p q ∧ p≠q ∧ ((p.1≠q.1 ∧ p.2≠q.2) ↔ t%2=1)

structure Tip (H t : ℕ) (z : State) (p q : Point) : Prop where
  reached : p∈vertices z.edges
  early : within t p
  timed : phase t p q
  parity : colour H t p

structure Invariant (H t : ℕ) (s : Script) (z : State) : Prop where
  walls : s.walls⊆z.edges
  history : ∀ e∈z.edges, e∈s.walls ∨ within t e.1 ∧ within t e.2
  active : ∀ p q, (p,q)∈z.live → Tip H t z p q

private theorem ObliquePropagationFacts.endpoints {A : Finset Edge} {p q : Point} (h : mkEdge p q∈A) :
    p∈vertices A ∧ q∈vertices A := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨_,h,?_⟩ <;>
    rcases mk_cases p q with e|e <;> rw [e] <;> simp

private theorem ObliquePropagationFacts.vertexMono {A B : Finset Edge} (sub : A⊆B) {p : Point} (hit : p∈vertices A) :
    p∈vertices B := by
  obtain ⟨e,old,which⟩:=Finset.mem_biUnion.mp hit
  exact Finset.mem_biUnion.mpr ⟨e,sub old,which⟩

private theorem ObliquePropagationFacts.forwardClock {t : ℕ} {p q : Point} (hp : within t p) (adj : Adjacent p q) :
    within (t+1) q := by unfold within at hp ⊢; unfold Adjacent at adj; omega

private theorem ObliquePropagationFacts.clockMono {t : ℕ} {p : Point} (h : within t p) : within (t+1) p := by
  unfold within at *; omega

private theorem ObliquePropagationFacts.turn {H t : ℕ} {p u b : Point}
    (prev : phase t p u) (par : colour H t p) (direction : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    let w : Point := (p.1+b.1,p.2+b.2)
    phase (t+1) w p ∧ colour H (t+1) w := by
  rcases p with ⟨x,y⟩; rcases u with ⟨i,j⟩
  simp only [phase,Adjacent,colour,Prod.mk.injEq] at prev par ⊢
  have apart : x≠i ∨ y≠j := by by_contra! eq; exact prev.2.1 (Prod.ext eq.1 eq.2)
  by_cases xx : x-i=0 <;> by_cases yy : y-j=0 <;>
    simp [branchDirs,xx,yy] at direction <;>
    rcases direction with rfl|rfl <;> dsimp <;> simp only [Prod.mk.injEq,Nat.cast_succ] at * <;>
    omega

private theorem ObliquePropagationFacts.jetData {H t : ℕ} {p q : Point} (hit : (p,q)∈obJets H (t+1)) :
    p∈vertices (obRoofs H) ∧ within t p ∧ phase (t+1) q p ∧ colour H (t+1) q := by
  unfold obJets at hit
  split at hit
  next valid =>
    simp only [Nat.add_sub_cancel,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hit
    have old : t∈Finset.range (2*H) := Finset.mem_range.mpr (by omega)
    have direct : mkEdge (obLip H t) (obLip H (t+1))∈obRoofs H :=
      Finset.mem_biUnion.mpr ⟨t,old,by simp⟩
    have mirror : mkEdge (obLip H t).swap (obLip H (t+1)).swap∈obRoofs H :=
      Finset.mem_biUnion.mpr ⟨t,old,by simp⟩
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨(endpoints direct).1,?_,?_⟩
      · simp [within,obLip]
      · simp only [phase,Adjacent,colour,obLip,Nat.cast_succ]; dsimp; simp only [Prod.mk.injEq]; omega
    · refine ⟨(endpoints mirror).1,?_,?_⟩
      · simp [within,obLip]
      · simp only [phase,Adjacent,colour,obLip,Prod.swap,Nat.cast_succ]; dsimp; simp only [Prod.mk.injEq]; omega
  next => simp at hit

/-- Every accepted edge has an oriented old source and a target within
the growing square, with the clock's forced direction type and color. -/
theorem offeredSource {H t : ℕ} {s : Script} (fam : ObFamily H s) {z : State}
    (inv : Invariant H t s z) {e : Edge} (offer : e∈offers s (t+1) z) :
    ∃ p q, mkEdge p q=e ∧ p∈vertices z.edges ∧ within t p ∧
      phase (t+1) q p ∧ colour H (t+1) q := by
  rcases Finset.mem_union.mp offer with moving|jet
  · obtain ⟨⟨p,u⟩,hot,br⟩ := Finset.mem_biUnion.mp moving
    obtain ⟨b,ok,atE⟩ := Finset.mem_image.mp br
    have prior := inv.active p u hot
    exact ⟨p,_,atE,prior.reached,prior.early,turn prior.timed prior.parity (List.mem_toFinset.mp ok)⟩
  · obtain ⟨⟨p,q⟩,hit,atE⟩ := Finset.mem_image.mp (fam.jet (t+1) jet)
    obtain ⟨wall,first,data⟩ := jetData hit
    exact ⟨p,q,atE,vertexMono (fun _ e => inv.walls (fam.roof e)) wall,first,data⟩

theorem acceptedSource {H t : ℕ} {s : Script} (fam : ObFamily H s) {z : State}
    (inv : Invariant H t s z) {e : Edge} (add : e∈accepted s (t+1) z) :
    ∃ p q, mkEdge p q=e ∧ p∈vertices z.edges ∧ within t p ∧
      phase (t+1) q p ∧ colour H (t+1) q :=
  offeredSource fam inv (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1

theorem runInvariant {H : ℕ} {s : Script} (fam : ObFamily H s) (t : ℕ) :
    Invariant H t s (run s t) := by
  induction t with
  | zero =>
    refine ⟨fun _ h=>h,fun _ h=>Or.inl h,?_⟩
    simp [run,initial,fam.blank]
  | succ t ih =>
    let z:=run s t
    let a:=accepted s (t+1) z
    have oldsub : z.edges⊆(run s (t+1)).edges := Finset.subset_union_left
    have newsub : a⊆(run s (t+1)).edges := Finset.subset_union_right
    refine ⟨fun _ e=>oldsub (ih.walls e),?_,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with old|new
      · rcases ih.history e old with static|⟨f,l⟩
        · exact Or.inl static
        · exact Or.inr ⟨clockMono f,clockMono l⟩
      · obtain ⟨p,q,rfl,_,fp,ph,_⟩:=acceptedSource fam ih new
        have fq := forwardClock fp (by unfold Adjacent at *; have a:=ph.1; unfold Adjacent at a; omega : Adjacent p q)
        rcases mk_cases p q with h|h <;> rw [h] <;> exact Or.inr (by first | exact ⟨clockMono fp,fq⟩ | exact ⟨fq,clockMono fp⟩)
    · intro p u hot
      obtain ⟨notOld,_,_,neighbor⟩ := memArrivals.mp hot
      obtain ⟨e,added,way⟩ := (neighbor_iff _ _ _).mp neighbor
      have es : mkEdge p u=e := by
        obtain ⟨b,c,address,_,_,_,_⟩:=acceptedSource fam ih added
        rcases mk_cases b c with h|h <;> rw [h] at address <;> subst e <;>
          rcases way with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact h | exact (mk_swap _ _).trans h
      obtain ⟨b,c,eq,old,early,ph,co⟩:=acceptedSource fam ih added
      rcases in_mk_edge (eq.trans es.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (notOld old).elim
      · refine ⟨(endpoints (es ▸ newsub added)).1,forwardClock early ?_,ph,co⟩
        have h:=ph.1; unfold Adjacent at *; omega
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- At a point ahead of both coordinates of the t-clock, the only
possible old incident edge is part of the frozen input wall. -/
theorem frontOld {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} {e : Edge}
    (ahead : ¬within t e.1 ∨ ¬within t e.2) :
    e∈(run s t).edges ↔ e∈s.walls := by
  have inv:=runInvariant fam t
  exact ⟨fun h=>(inv.history e h).resolve_right (by tauto),fun h=>inv.walls h⟩

theorem frontEmpty {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} {p : Point}
    (ahead : ¬within t p) : p∈vertices (run s t).edges ↔ p∈vertices s.walls := by
  have inv:=runInvariant fam t
  constructor
  · intro h
    obtain ⟨e,hit,site⟩:=Finset.mem_biUnion.mp h
    have endpoint : p=e.1 ∨ p=e.2 := by simpa using site
    have side : ¬within t e.1 ∨ ¬within t e.2 := by rcases endpoint with rfl|rfl <;> tauto
    exact Finset.mem_biUnion.mpr ⟨e,(frontOld fam side).mp hit,site⟩
  · intro h
    obtain ⟨e,hit,site⟩:=Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨e,inv.walls hit,site⟩

/-- Any dynamic arrival at (t+1,y), y>t+1 has a parent in the preceding
column, whether it is an endogenous turn or the scheduled roof jet.
Its orientation is forced by the parity of the tick. -/
theorem onlyFrontParents {H : ℕ} {s : Script} (fam : ObFamily H s)
    {t : ℕ} {q p : Point} (col : q.1=(t:ℤ)+1) (upper : q.1<q.2)
    (neighbor : p∈neighbors (accepted s (t+1) (run s t)) q) :
    p.1=(t:ℤ) ∧ ((t+1)%2=1 → p.2=q.2-1 ∨ p.2=q.2+1) ∧
      ((t+1)%2=0 → p.2=q.2) := by
  obtain ⟨e,hot,oriented⟩ := (neighbor_iff _ _ _).mp neighbor
  obtain ⟨a,b,eq,_,save,ph,_⟩:=acceptedSource fam (runInvariant fam t) hot
  have ends : (a=p ∧ b=q) ∨ (a=q ∧ b=p) := by
    rcases mk_cases a b with h|h <;> rw [h] at eq <;> subst e <;>
      dsimp at oriented <;> tauto
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold within at save
    simp only [phase,Adjacent] at ph
    omega
  · unfold within at save; omega

/-- The graph at the new leading site cannot use a historical crossing
unless an input wall occupies the crossing. -/
theorem oldCrossing {H : ℕ} {s : Script} (fam : ObFamily H s)
    {t : ℕ} {y z : ℤ} (corner : (t:ℤ)<z) :
    oppDiag (mkEdge ((t:ℤ),z) ((t:ℤ)+1,y))∈(run s t).edges ↔
      oppDiag (mkEdge ((t:ℤ),z) ((t:ℤ)+1,y))∈s.walls := by
  rw [opp_mk]
  apply frontOld fam
  have far : ¬within t ((t:ℤ)+1,z) := by unfold within; omega
  rcases mk_cases ((t:ℤ),y) ((t:ℤ)+1,z) with h|h <;> rw [h] <;> tauto

/-- An opposing pair of offered diagonal edges is impossible, including
at prescribed inward jets. The destinations of the two diagonals would
have opposite checkerboard colors at the same arrival clock. -/
theorem noCross {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} {e : Edge}
    (offer : e∈offers s (t+1) (run s t)) (diag : isDiag e=true) :
    oppDiag e∉offers s (t+1) (run s t) := by
  intro opposite
  obtain ⟨p,q,rfl,_,_,ph,col⟩ := offeredSource fam (runInvariant fam t) offer
  obtain ⟨a,b,eq,_,_,_,other⟩ := offeredSource fam (runInvariant fam t) opposite
  rw [opp_mk] at eq
  rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at diag
  have unit := ph.1
  unfold Adjacent at unit
  rcases in_mk_edge eq with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
    simp only [colour] at col other <;> omega

theorem acceptance {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} {e : Edge} :
    e∈accepted s (t+1) (run s t) ↔
      e∈offers s (t+1) (run s t) ∧ s.allowsEdge e=true ∧ e∉(run s t).edges ∧
      ¬(isDiag e=true ∧ oppDiag e∈(run s t).edges) := by
  constructor
  · intro hit
    exact Finset.mem_filter.mp (Finset.mem_filter.mp hit).1
  · rintro ⟨offer,valid⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨offer,valid⟩,?_⟩
    rintro ⟨diag,opp⟩
    exact noCross fam offer diag (Finset.mem_filter.mp opp).1

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueBirthFacts
end ObliqueBirthFacts
open ObliqueBirthFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def Hot (s : Script) (t : ℕ) (p : Point) : Prop :=
  ∃ u, (p,u)∈(run s t).live

private theorem ObliqueBirthFacts.mkNeighbors {H : ℕ} {s : Script} (fam : ObFamily H s) (t : ℕ) (p q : Point) :
    p∈neighbors (accepted s (t+1) (run s t)) q ↔ mkEdge p q∈accepted s (t+1) (run s t) := by
  have canon : ∀ e∈accepted s (t+1) (run s t), mkEdge e.1 e.2=e := by
    intro e add
    obtain ⟨p,q,rfl,_⟩:=acceptedSource fam (runInvariant fam t) add
    exact canon_mk p q
  rw [neighbor_mk canon,mk_swap]

theorem headed {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ}
    {p u : Point} (live : (p,u)∈(run s t).live) (front : p.1=t) (high : p.1<p.2) :
    p.1-u.1=1 ∧ (t%2=0 → p.2-u.2=0) ∧ (t%2=1 → p.2-u.2≠0) := by
  cases t with
  | zero => simp [run,initial,fam.blank] at live
  | succ t =>
    have n := (memArrivals.mp live).2.2.2
    obtain ⟨x,o,e⟩ := onlyFrontParents fam (by simpa using front) high n
    refine ⟨by omega,?_,?_⟩
    · intro h; have := e h; omega
    · intro h; have := o h; omega

/-- Once the destination lies beyond the previous causal square, only
the stated source can contribute this edge. -/
theorem offersIff {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ}
    {p q : Point} (ahead : ¬within t q) :
    mkEdge p q∈offers s (t+1) (run s t) ↔
      mkEdge p q∈s.jetsAt (t+1) ∨ ∃ u, (p,u)∈(run s t).live ∧
        (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) := by
  constructor
  · intro candidate
    rcases Finset.mem_union.mp candidate with localOffer|jet
    · obtain ⟨⟨a,u⟩,hot,br⟩:=Finset.mem_biUnion.mp localOffer
      obtain ⟨v,dir,eq⟩:=Finset.mem_image.mp br
      rcases in_mk_edge eq with ⟨atp,place⟩|⟨atq,_⟩
      · change a=p at atp; subst a
        right; refine ⟨u,hot,?_⟩
        have x:=congrArg Prod.fst place; have y:=congrArg Prod.snd place
        dsimp at x y
        have body : (q.1-p.1,q.2-p.2)=v := Prod.ext (by omega) (by omega)
        exact body ▸ List.mem_toFinset.mp dir
      · change a=q at atq; subst a
        exact (ahead ((runInvariant fam t).active _ _ hot).early).elim
    · exact Or.inl jet
  · rintro (jet|⟨u,hot,dir⟩)
    · exact Finset.mem_union_right _ jet
    · apply Finset.mem_union_left _; apply Finset.mem_biUnion.mpr
      refine ⟨(p,u),hot,Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr dir,?_⟩⟩
      simp only; congr 1; apply Prod.ext <;> dsimp <;> omega

/-- All previously live leading sites offer their forward orientations,
and no additional endogenous source can send such an edge. -/
theorem rayOffer {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} {y z : ℤ}
    (sourceHigh : (t:ℤ)<z) (targetHigh : (t:ℤ)+1<y)
    (ray : (t%2=1 ∧ y=z) ∨ (t%2=0 ∧ (y=z-1 ∨ y=z+1))) :
    mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈offers s (t+1) (run s t) ↔
      mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈s.jetsAt (t+1) ∨ Hot s t ((t:ℤ),z) := by
  rw [offersIff fam (by unfold within; dsimp; omega)]
  apply or_congr_right
  constructor
  · rintro ⟨u,live,_⟩; exact ⟨u,live⟩
  · rintro ⟨u,live⟩
    refine ⟨u,live,?_⟩
    obtain ⟨x,ev,od⟩:=headed fam live rfl sourceHigh
    dsimp at x ev od ⊢
    rw [x]
    rcases ray with ⟨par,rfl⟩|⟨par,side⟩
    · simp [branchDirs,od par]
    · rw [ev par]; simp [branchDirs]; rcases side with h|h <;> omega

private theorem ObliqueBirthFacts.freshIff {s : Script} (t : ℕ) (p : Point) :
    Hot s (t+1) p ↔ p∉vertices (run s t).edges ∧ s.allowed p=true ∧
      (neighbors (accepted s (t+1) (run s t)) p).card=1 := by
  constructor
  · rintro ⟨u,hot⟩
    obtain ⟨a,b,c,_⟩:=memArrivals.mp hot
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨u,eq⟩:=Finset.card_eq_one.mp c
    exact ⟨u,memArrivals.mpr ⟨a,b,c,by simp [eq]⟩⟩

theorem cardinalTick {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} {y : ℤ}
    (high : t+1<(y:ℤ)) (odd : t%2=1) :
    let q : Point := ((t:ℤ)+1,y)
    let p : Point := (t,y)
    Hot s (t+1) q ↔ q∉vertices s.walls ∧ s.allowed q=true ∧
      s.allowsEdge (mkEdge p q)=true ∧ Hot s t p := by
  let p : Point := (t,y)
  let q : Point := ((t:ℤ)+1,y)
  have next : (t+1)%2=0 := by omega
  have beyond : ¬within t q := by dsimp [within,q]; omega
  have only : ∀ u∈neighbors (accepted s (t+1) (run s t)) q, u=p := by
    intro u hn
    obtain ⟨x,_,e⟩:=onlyFrontParents fam (q:=q) rfl high hn
    exact Prod.ext x (e next)
  have count : (neighbors (accepted s (t+1) (run s t)) q).card=1 ↔ p∈neighbors (accepted s (t+1) (run s t)) q := by
    constructor
    · intro c; obtain ⟨u,eq⟩:=Finset.card_eq_one.mp c
      have mem : u∈neighbors (accepted s (t+1) (run s t)) q := by simp [eq]
      exact only u mem ▸ mem
    · intro mem; apply Finset.card_eq_one.mpr; refine ⟨p,?_⟩
      ext u; simp only [Finset.mem_singleton]; exact ⟨only u,fun e=>e ▸ mem⟩
  have nojet : mkEdge p q∉s.jetsAt (t+1) := by
    intro jet
    obtain ⟨u,hit,_⟩:=Finset.mem_image.mp (fam.jet _ jet)
    simp [obJets,next] at hit
  have nondiag : isDiag (mkEdge p q)=false := by simp [p,q,diag_mk]
  change Hot s (t+1) q ↔ _
  rw [freshIff,frontEmpty fam beyond,count,mkNeighbors fam,acceptance fam,rayOffer fam (by omega) high (Or.inl ⟨odd,rfl⟩)]
  constructor
  · rintro ⟨left,avail,raw,allow,_,_⟩; exact ⟨left,avail,allow,raw.resolve_left nojet⟩
  · rintro ⟨left,avail,allow,hot⟩
    refine ⟨left,avail,Or.inr hot,allow,?_,by simp [nondiag]⟩
    intro edge
    have ep : q∈vertices (run s t).edges := by
      apply Finset.mem_biUnion.mpr; refine ⟨_,edge,?_⟩
      rcases mk_cases p q with e|e <;> rw [e] <;> simp
    exact left ((frontEmpty fam beyond).mp ep)

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueDiagonalFacts
end ObliqueDiagonalFacts
open ObliqueDiagonalFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Whether a single directed leading diagonal can actually arrive. Old
hard walls are the only historical obstacles above the causal square. -/
def reaches (s : Script) (t : ℕ) (y z : ℤ) : Prop :=
  let p : Point := (t,z)
  let q : Point := ((t:ℤ)+1,y)
  (Hot s t p ∨ mkEdge p q∈s.jetsAt (t+1)) ∧ s.allowsEdge (mkEdge p q)=true ∧
    oppDiag (mkEdge p q)∉s.walls

private theorem ObliqueDiagonalFacts.oneOfTwo {A : Finset Point} {p q : Point} (diff : p≠q)
    (bound : ∀ z∈A, z=p ∨ z=q) :
    A.card=1 ↔ (p∈A ∧ q∉A) ∨ (p∉A ∧ q∈A) := by
  constructor
  · intro h
    obtain ⟨z,rfl⟩:=Finset.card_eq_one.mp h
    have side := bound z (by simp)
    rcases side with rfl|rfl <;> simp [diff,Ne.symm diff]
  · rintro (⟨left,right⟩|⟨left,right⟩)
    · apply Finset.card_eq_one.mpr; refine ⟨p,?_⟩
      ext z; simp only [Finset.mem_singleton]
      constructor
      · intro hz; rcases bound z hz with a|b
        · exact a
        · exact (right (b ▸ hz)).elim
      · rintro rfl; exact left
    · apply Finset.card_eq_one.mpr; refine ⟨q,?_⟩
      ext z; simp only [Finset.mem_singleton]
      constructor
      · intro hz; rcases bound z hz with a|b
        · exact (left (a ▸ hz)).elim
        · exact b
      · rintro rfl; exact right

private theorem ObliqueDiagonalFacts.diagHit {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} {y z : ℤ}
    (high : (t:ℤ)+1<y) (even : t%2=0) (side : y=z-1 ∨ y=z+1)
    (fresh : ((t:ℤ)+1,y)∉vertices s.walls) :
    ((t:ℤ),z)∈neighbors (accepted s (t+1) (run s t)) ((t:ℤ)+1,y) ↔ reaches s t y z := by
  let p : Point := (t,z)
  let q : Point := ((t:ℤ)+1,y)
  have beyond : ¬within t q := by dsimp [within,q]; omega
  have old : mkEdge p q∉(run s t).edges := by
    intro edge; apply fresh; apply (frontEmpty fam beyond).mp
    apply Finset.mem_biUnion.mpr; refine ⟨_,edge,?_⟩
    rcases mk_cases p q with e|e <;> rw [e] <;> simp
  have canon (e : Edge) (add : e∈accepted s (t+1) (run s t)) : mkEdge e.1 e.2=e := by
    obtain ⟨a,b,rfl,_⟩:=acceptedSource fam (runInvariant fam t) add
    exact canon_mk a b
  have diag : isDiag (mkEdge p q)=true := by simp [p,q,diag_mk]; omega
  change p∈neighbors _ q ↔ _
  rw [neighbor_mk canon q p,mk_swap p q,acceptance fam,rayOffer fam (by omega) high (Or.inr ⟨even,side⟩)]
  have cross := oldCrossing fam (t:=t) (y:=y) (z:=z) (by omega)
  change oppDiag (mkEdge p q)∈(run s t).edges ↔ oppDiag (mkEdge p q)∈s.walls at cross
  change _ ↔ (Hot s t p ∨ mkEdge p q∈s.jetsAt (t+1)) ∧ s.allowsEdge (mkEdge p q)=true ∧ _
  rw [diag,cross]; tauto

/-- Exact exclusive-or recurrence, including roof injections, starting
from actual accepted edges in the complete finite Frozen graph. -/
theorem diagonalTick {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ} (y : ℤ)
    (high : (t:ℤ)+1<y) (even : t%2=0) :
    let q : Point := ((t:ℤ)+1,y)
    Hot s (t+1) q ↔ q∉vertices s.walls ∧ s.allowed q=true ∧
      ((reaches s t y (y-1) ∧ ¬reaches s t y (y+1)) ∨
       (¬reaches s t y (y-1) ∧ reaches s t y (y+1))) := by
  let q : Point := ((t:ℤ)+1,y)
  let A:=neighbors (accepted s (t+1) (run s t)) q
  let l : Point := (t,y-1)
  let r : Point := (t,y+1)
  have next : (t+1)%2=1 := by omega
  have beyond : ¬within t q := by dsimp [within,q]; omega
  have count := oneOfTwo (A:=A) (p:=l) (q:=r)
    (by dsimp [l,r]; intro bad; have := congrArg Prod.snd bad; dsimp at this; omega) (by
      intro p hit; obtain ⟨x,o,_⟩:=onlyFrontParents fam (q:=q) rfl high hit
      rcases o next with a|a
      · exact Or.inl (Prod.ext x a)
      · exact Or.inr (Prod.ext x a))
  have criterion : Hot s (t+1) q ↔ q∉vertices s.walls ∧ s.allowed q=true ∧ A.card=1 := by
    change (∃ u, (q,u)∈_) ↔ _
    constructor
    · rintro ⟨u,live⟩; obtain ⟨new,ok,one,_⟩:=memArrivals.mp live
      exact ⟨fun h=>new ((frontEmpty fam beyond).mpr h),ok,one⟩
    · rintro ⟨new,ok,one⟩
      obtain ⟨u,eq⟩:=Finset.card_eq_one.mp one
      have hit : u∈A := by simp [eq]
      exact ⟨u,memArrivals.mpr ⟨fun h=>new ((frontEmpty fam beyond).mp h),ok,one,hit⟩⟩
  change Hot s (t+1) q ↔ _
  rw [criterion,count]
  by_cases vacant : q∉vertices s.walls
  · have a := diagHit fam (z:=y-1) high even (by omega) vacant
    have b := diagHit fam (z:=y+1) high even (by omega) vacant
    change l∈A ↔ _ at a
    change r∈A ↔ _ at b
    rw [a,b]
  · tauto

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueBandFacts
end ObliqueBandFacts
open ObliqueBandFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- A forward prediction inside this band is strictly below both old
roofs and clear of either initial back. -/
def band (H : ℕ) (p : Point) : Prop :=
  1<p.1 ∧ p.1≤2*(H:ℤ) ∧ p.1<p.2 ∧ (H:ℤ)<p.1+p.2 ∧ 2*(p.2-H)<p.1

def backSite (H : ℕ) (p : Point) : Prop := p.1+p.2≤(H:ℤ) ∨ p.1≤1 ∨ p.2≤1
def frontSite (H : ℕ) (p : Point) : Prop :=
  p.2=(H:ℤ)+(p.1+1)/2 ∨ p.1=(H:ℤ)+(p.2+1)/2

private theorem ObliqueBandFacts.mkEnds {a b p : Point} (h : p=(mkEdge a b).1 ∨ p=(mkEdge a b).2) :
    p=a ∨ p=b := by rcases mk_cases a b with e|e <;> rw [e] at h <;> tauto

private theorem ObliqueBandFacts.vertexEndpoints {A : Finset Edge} {p : Point} (h : p∈vertices A) :
    ∃ e∈A, p=e.1 ∨ p=e.2 := by simpa [vertices] using h

theorem staticRoof {H : ℕ} {p : Point} (h : p∈vertices (obRoofs H)) : frontSite H p := by
  obtain ⟨e,edge,on⟩:=vertexEndpoints h
  obtain ⟨i,_,em⟩:=Finset.mem_biUnion.mp edge
  simp only [Finset.mem_insert,Finset.mem_singleton] at em
  rcases em with rfl|rfl <;> rcases mkEnds on with rfl|rfl <;> simp [frontSite,obLip]

theorem staticRear {H : ℕ} {p : Point} (h : p∈vertices (obRear H)) : backSite H p := by
  obtain ⟨e,edge,on⟩:=vertexEndpoints h
  obtain ⟨i,_,em⟩:=Finset.mem_biUnion.mp edge
  simp only [Finset.mem_insert,Finset.mem_singleton] at em
  rcases em with rfl|rfl <;> rcases mkEnds on with rfl|rfl <;> dsimp [backSite] <;> omega
theorem wallFree {H : ℕ} {rear : Finset Edge}
    (old : ∀ p∈vertices rear, backSite H p) {p : Point} (zone : band H p) :
    p∉vertices (rear∪obRoofs H) := by
  intro h
  obtain ⟨e,ed,either⟩:=vertexEndpoints h
  have inc (S : Finset Edge) (hit : e∈S) : p∈vertices S :=
    Finset.mem_biUnion.mpr ⟨e,hit,by simpa using either⟩
  unfold band at zone
  rcases Finset.mem_union.mp ed with a|b
  · have no:=old p (inc rear a); unfold backSite at no; omega
  · have no:=staticRoof (inc (obRoofs H) b); unfold frontSite at no; omega

theorem waveRange {s : ℕ} {w : ℤ} (on : ToothpickGrowth.Room.Oblique.axialWave s w≠0) :
    1-(s:ℤ)≤w ∧ w≤(s:ℤ)-1 := by
  induction s generalizing w with
  | zero => exact (on rfl).elim
  | succ s ih =>
    by_contra! outside
    have a : ToothpickGrowth.Room.Oblique.axialWave s (w-1)=0 := by
      by_contra nz; have := ih nz; omega
    have b : ToothpickGrowth.Room.Oblique.axialWave s (w+1)=0 := by
      by_contra nz; have := ih nz; omega
    have c : w≠(s:ℤ) := by omega
    exact on (by simp [ToothpickGrowth.Room.Oblique.axialWave,a,b,c])

/-- On an odd front arrival, the only scripted candidate from (t,z)
to (t+1,y) is the upper jet with z=y+1 at the upper wave extremity. -/
def limited (H : ℕ) (rear : Finset Edge) (A : ℤ → Bool) : Script :=
  withCuts (rear ∪ obRoofs H) (obJets H) fun p=>A (p.1+p.2)

theorem limitedFamily (H : ℕ) (rear : Finset Edge) (A : ℤ → Bool) : ObFamily H (limited H rear A) := by
  refine ⟨rfl,Finset.subset_union_right,?_⟩
  intro t e hit
  obtain ⟨q,a,eq⟩:=Finset.mem_image.mp hit
  exact Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp a).1,eq⟩
theorem jetIff {H t : ℕ} {y z : ℤ} (high : (t:ℤ)+1<y)
    (late : 2≤t) (endT : t+1≤2*H) (even : t%2=0) (A : ℤ → Bool) (rear : Finset Edge) :
    mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈(limited H rear A).jetsAt (t+1) ↔
      y=(H:ℤ)+(t:ℤ)/2-1 ∧ z=y+1 ∧ A ((t:ℤ)+1+y)=true := by
  have stage : 3≤t+1 ∧ t+1≤2*H ∧ (t+1)%2=1 := by omega
  let u:=obLip H t
  let v : Point := (u.1+1,u.2-1)
  have ux : u.1=(t:ℤ) := rfl
  have uy : u.2=(H:ℤ)+(t:ℤ)/2 := by dsimp [u,obLip]; omega
  change _∈unoriented ((obJets H (t+1)).filter _) ↔ _
  rw [obJets,if_pos stage,Nat.add_sub_cancel]
  constructor
  · intro h
    obtain ⟨q,ok,edge⟩:=Finset.mem_image.mp h
    obtain ⟨who,allowed⟩:=Finset.mem_filter.mp ok
    change q∈({(u,v),(u.swap,v.swap)} : Finset (Point×Point)) at who
    rcases Finset.mem_insert.mp who with eq|eq
    · subst q
      change A (u.1+u.2)=true at allowed
      rcases in_mk_edge edge with ⟨a,b⟩|⟨a,b⟩ <;>
        have a1:=congrArg Prod.fst a <;> have a2:=congrArg Prod.snd a <;>
        have b1:=congrArg Prod.fst b <;> have b2:=congrArg Prod.snd b <;>
        dsimp [v] at a1 a2 b1 b2
      · exact ⟨by omega,by omega,(show u.1+u.2=(t:ℤ)+1+y by omega) ▸ allowed⟩
      · omega
    · have hq:=Finset.mem_singleton.mp eq; subst q
      rcases in_mk_edge edge with ⟨a,b⟩|⟨a,b⟩ <;>
        have a1:=congrArg Prod.fst a <;> have a2:=congrArg Prod.snd a <;>
        have b1:=congrArg Prod.fst b <;> have b2:=congrArg Prod.snd b <;>
        dsimp [v] at a1 a2 b1 b2 allowed <;> omega
  · rintro ⟨Y,Z,capOk⟩
    apply Finset.mem_image.mpr
    refine ⟨(u,v),Finset.mem_filter.mpr ⟨by simp [u,v],?_⟩,?_⟩
    · change A (u.1+u.2)=true; rw [show u.1+u.2=(t:ℤ)+1+y by omega]; exact capOk
    · change mkEdge u v=_
      congr 1
      · exact Prod.ext ux (by omega)
      · exact Prod.ext (by dsimp [v];omega) (by dsimp [v]; omega)

end ToothpickGrowth.Room.Frozen.Oblique
end

section


namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueFaceFacts
end ObliqueFaceFacts
open ObliqueFaceFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (axialWave)

set_option maxHeartbeats 2100000 in
private theorem ObliqueFaceFacts.xorBit (a b : ZMod 2) :
    a+b≠0 ↔ (a≠0 ∧ b=0) ∨ (a=0 ∧ b≠0) := by
  exact (by decide : ∀ a b : ZMod 2, a+b≠0 ↔ (a≠0 ∧ b=0) ∨ (a=0 ∧ b≠0)) a b

set_option maxHeartbeats 2100000 in
private theorem ObliqueFaceFacts.nextWave (s : ℕ) (w : ℤ) :
    let left := axialWave s (w-1)≠0
    let right := axialWave s (w+1)≠0 ∨ w=(s:ℤ)
    axialWave (s+1) w≠0 ↔ (left ∧ ¬right) ∨ (¬left ∧ right) := by
  change axialWave s (w-1)+axialWave s (w+1)+(if w=(s:ℤ) then 1 else 0)≠0 ↔ _
  by_cases top : w=(s:ℤ)
  · have stop : axialWave s (w+1)=0 := by by_contra nz; have := waveRange nz; omega
    rw [if_pos top,stop,add_zero,xorBit]; simp [top]
  · rw [if_neg top,add_zero,xorBit]; simp [top]

set_option maxHeartbeats 2100000 in
/-- The complete physical upper x=t front of an oblique room, before its
final input. Downward monotonicity of the cutoff is the only property of
the far wall used. Both canonical rear variants satisfy the rear premise. -/
theorem physicalFace (H : ℕ) (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) {t : ℕ} (positive : 1≤t) (stop : t≤2*H)
    (y : ℤ) (high : (t:ℤ)<y) :
    Hot (limited H rear A) t ((t:ℤ),y) ↔
      A ((t:ℤ)+y)=true ∧ axialWave ((t-1)/2) (y-H)≠0 := by
  let sc:=limited H rear A
  have fam:=limitedFamily H rear A
  change Hot sc t ((t:ℤ),y) ↔ _
  induction t,positive using Nat.le_induction generalizing y with
  | base =>
    have none : (run sc 1).live=∅ := by
      simp [sc,limited,withCuts,run,initial,advance,accepted,free,offers,obJets,unoriented,arrivals,vertices]
    simp [Hot,none,axialWave]
  | succ t pos ih =>
    let s:=(t-1)/2
    let w:=y-(H:ℤ)
    have prev (z : ℤ) (up : (t:ℤ)<z) :
        Hot sc t ((t:ℤ),z) ↔ A ((t:ℤ)+z)=true ∧ axialWave s (z-H)≠0 := by
      apply ih (by omega) z up
    have time : t+1≤2*H := stop
    have tall : (t:ℤ)+1<y := by exact_mod_cast high
    change Hot sc (t+1) ((t:ℤ)+1,y) ↔ A ((t:ℤ)+1+y)=true ∧ _
    by_cases capped : A ((t:ℤ)+1+y)=true
    · have previous (z : ℤ) (near : z≤y+1) : A ((t:ℤ)+z)=true := down (by omega) capped
      by_cases odd : t%2=1
      · have clock : (t+1-1)/2=s := by dsimp [s]; omega
        have tick := cardinalTick fam tall odd
        dsimp only at tick
        rw [clock,tick]
        change (_,_)∉vertices (rear∪obRoofs H) ∧ A ((t:ℤ)+1+y)=true ∧ true=true ∧ Hot sc t ((t:ℤ),y) ↔ _
        rw [prev y (by omega)]
        constructor
        · exact fun h=>⟨h.2.1,h.2.2.2.2⟩
        · rintro ⟨_,active⟩
          have span:=waveRange active
          have zone : band H ((t:ℤ)+1,y) := by
            dsimp [band]; dsimp [s] at span; omega
          exact ⟨wallFree back zone,capped,rfl,previous y (by omega),active⟩
      · have even : t%2=0 := by omega
        have late : 2≤t := by omega
        have clk : (t+1-1)/2=s+1 := by dsimp [s]; omega
        have t2 : (t:ℤ)=2*(s:ℤ)+2 := by dsimp [s]; omega
        have next : axialWave (s+1) w≠0 ↔
            ((axialWave s (w-1)≠0) ∧ ¬(axialWave s (w+1)≠0 ∨ w=(s:ℤ))) ∨
            (¬(axialWave s (w-1)≠0) ∧ (axialWave s (w+1)≠0 ∨ w=(s:ℤ))) := nextWave s w
        let l:=axialWave s (w-1)≠0
        let r:=axialWave s (w+1)≠0 ∨ w=(s:ℤ)
        have raw (z : ℤ) (side : z=y-1 ∨ z=y+1) :
            (Hot sc t ((t:ℤ),z) ∨ mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈sc.jetsAt (t+1)) ↔
              axialWave s (z-H)≠0 ∨ w=(s:ℤ) ∧ z=y+1 := by
          rw [prev z (by omega),jetIff tall late time even A rear]
          have zero : y=(H:ℤ)+(t:ℤ)/2-1 ↔ w=(s:ℤ) := by dsimp [w]; omega
          rw [zero]
          have prec:=previous z (by omega)
          simp only [prec,capped,true_and,and_true]
        have left : (Hot sc t ((t:ℤ),y-1) ∨ mkEdge ((t:ℤ),y-1) ((t:ℤ)+1,y)∈sc.jetsAt (t+1)) ↔ l := by
          rw [raw _ (Or.inl rfl)]
          change _ ↔ axialWave s (w-1)≠0
          rw [show y-1-(H:ℤ)=w-1 by dsimp [w]; ring]
          have no : y-1≠y+1 := by omega
          simp only [no,and_false,or_false]
        have right : (Hot sc t ((t:ℤ),y+1) ∨ mkEdge ((t:ℤ),y+1) ((t:ℤ)+1,y)∈sc.jetsAt (t+1)) ↔ r := by
          rw [raw _ (Or.inr rfl)]
          change _ ↔ axialWave s (w+1)≠0 ∨ _
          rw [show y+1-(H:ℤ)=w+1 by dsimp [w]; ring]; simp only [and_true]
        have tick := diagonalTick fam y tall even
        dsimp only at tick
        rw [clk,tick]
        change ((t:ℤ)+1,y)∉vertices (rear∪obRoofs H) ∧ A ((t:ℤ)+1+y)=true ∧ _ ↔
          A ((t:ℤ)+1+y)=true ∧ axialWave (s+1) w≠0
        rw [next]
        change _ ↔ A ((t:ℤ)+1+y)=true ∧ ((l ∧ ¬r) ∨ (¬l ∧ r))
        by_cases anyLive : l ∨ r
        · have bounds : -(s:ℤ) ≤ w ∧ w ≤ (s:ℤ) := by
            rcases anyLive with l|r
            · have := waveRange l; omega
            · rcases r with r|r
              · have := waveRange r; omega
              · omega
          have now : band H ((t:ℤ)+1,y) := by dsimp [band]; dsimp [w] at bounds; omega
          have before : band H ((t:ℤ),y) := by dsimp [band]; dsimp [w] at bounds; omega
          have openCell (z : ℤ) : oppDiag (mkEdge ((t:ℤ),z) ((t:ℤ)+1,y))∉sc.walls := by
            rw [opp_mk]; intro bad; apply wallFree back before
            apply Finset.mem_biUnion.mpr; refine ⟨_,bad,?_⟩
            rcases mk_cases ((t:ℤ),y) ((t:ℤ)+1,z) with e|e <;> rw [e] <;> simp
          have clean (z : ℤ) : reaches sc t y z ↔
               (Hot sc t ((t:ℤ),z) ∨ mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈sc.jetsAt (t+1)) := by
            change (_ ∧ true=true ∧ _) ↔ _
            simp [openCell]
          have L : reaches sc t y (y-1) ↔ l := (clean _).trans left
          have R : reaches sc t y (y+1) ↔ r := (clean _).trans right
          constructor
          · rintro ⟨_,_,h⟩
            exact ⟨capped,h.elim (fun a=>Or.inl ⟨L.mp a.1,fun v=>a.2 (R.mpr v)⟩)
              (fun a=>Or.inr ⟨fun v=>a.1 (L.mpr v),R.mp a.2⟩)⟩
          · rintro ⟨_,h⟩
            exact ⟨wallFree back now,capped,h.elim (fun a=>Or.inl ⟨L.mpr a.1,fun v=>a.2 (R.mp v)⟩)
              (fun a=>Or.inr ⟨fun v=>a.1 (L.mp v),R.mpr a.2⟩)⟩
        · have emptyL : ¬reaches sc t y (y-1) := fun h=>anyLive (Or.inl (left.mp h.1))
          have emptyR : ¬reaches sc t y (y+1) := fun h=>anyLive (Or.inr (right.mp h.1))
          constructor
          · rintro ⟨_,_,h⟩
            exact (h.elim (fun e=>emptyL e.1) (fun e=>emptyR e.2)).elim
          · rintro ⟨_,h⟩
            exact (anyLive (h.elim (fun e=>Or.inl e.1) (fun e=>Or.inr e.2))).elim
    · constructor
      · rintro ⟨u,live⟩; exact (capped (memArrivals.mp live).2.1).elim
      · rintro ⟨ok,_⟩; exact (capped ok).elim

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliquePortraitFacts
end ObliquePortraitFacts
open ObliquePortraitFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (axialWave forcedPascal)

private theorem ObliquePortraitFacts.restored (s : ℕ) (w : ℤ) (on : axialWave s w≠0) :
    pascal s (w-1)≠0 := by
  have b:=waveRange on
  rwa [forcedPascal,if_neg (show w≠(s:ℤ)+1 by omega),add_zero] at on

private theorem ObliquePortraitFacts.outer (s : ℕ) : pascal s (s:ℤ)≠0 := by
  have zero : axialWave s ((s:ℤ)+1)=0 := by
    by_contra nz; have := waveRange nz; omega
  rw [forcedPascal,if_pos rfl,add_sub_cancel_right] at zero
  intro z; rw [z,zero_add] at zero; exact one_ne_zero zero

private theorem ObliquePortraitFacts.conflict (s : ℕ) (w : ℤ) (a : pascal s (w-1)≠0)
    (b : pascal s (w+1)≠0) : pascal (s+1) w=0 :=
  (by decide : ∀ x y : ZMod 2, x≠0 → y≠0 → x+y=0) _ _ a b

private theorem ObliquePortraitFacts.predOffers {H : ℕ} {s : Script} (fam : ObFamily H s) {t : ℕ}
    {y z : ℤ} (hot : (((t:ℤ)+1,y),((t:ℤ),z))∈(run s (t+1)).live) :
    mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈offers s (t+1) (run s t) := by
  have who := (memArrivals.mp hot).2.2.2
  have canon : ∀ e∈accepted s (t+1) (run s t), mkEdge e.1 e.2=e := by
    intro e add; obtain ⟨p,q,rfl,_⟩:=acceptedSource fam (runInvariant fam t) add
    exact canon_mk p q
  rw [neighbor_mk canon,mk_swap] at who
  exact (acceptance fam).mp who |>.1

/-- The two consecutive Pascal coefficients of every actual diagonal
receipt on the front. The physical roof jet restores precisely the
extreme coefficient missing from the hot-only recurrence. -/
theorem coefficientsOfRecord {H r : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (pos : 1≤r) (stop : 2*r+1≤2*H)
    (y z : ℤ) (high : 2*(r:ℤ)+1<y)
    (live : (((((2*r:ℕ):ℤ)+1,y),(((2*r:ℕ):ℤ),z)):Point×Point)∈(run (limited H rear A) (2*r+1)).live) :
    pascal r (y-H-1)≠0 ∧ pascal (r-1) (z-H-1)≠0 := by
  let t:=2*r
  let s:=limited H rear A
  have fam:=limitedFamily H rear A
  have high' : (t:ℤ)+1<y := by dsimp [t]; push_cast; omega
  have st : t+1≤2*H := stop
  change ((((t:ℤ)+1,y),((t:ℤ),z)):Point×Point)∈(run s (t+1)).live at live
  have add := (memArrivals.mp live).2.2.2
  have event := onlyFrontParents fam (q:=((t:ℤ)+1,y)) rfl high' add
  have odd : (t+1)%2=1 := by dsimp [t]; omega
  have side : z=y-1 ∨ z=y+1 := event.2.1 odd
  have front := physicalFace H rear A down back (t:=t+1) (by omega) st y (by push_cast; omega)
  have now : Hot s (t+1) ((t:ℤ)+1,y) := ⟨_,live⟩
  rw [Nat.cast_succ] at front
  have current := (front.mp now).2
  rw [show (t+1-1)/2=r by dsimp [t];omega] at current
  refine ⟨restored _ _ current,?_⟩
  have even : t%2=0 := by dsimp [t];omega
  have prior := (rayOffer fam (by omega : (t:ℤ)<z) high'
    (Or.inr ⟨even,by omega⟩)).mp (predOffers fam live)
  rcases prior with jet|p
  · obtain ⟨e,h,_⟩:=(jetIff high' (by dsimp [t];omega) st even A rear).mp jet
    rw [show z-(H:ℤ)-1=((r-1:ℕ):ℤ) by dsimp [t] at e;push_cast at e;omega]
    exact outer _
  · have f:=physicalFace H rear A down back (t:=t) (by dsimp [t];omega) (by omega) z (by omega)
    have b:=(f.mp p).2
    rw [show (t-1)/2=r-1 by dsimp [t];omega] at b
    exact restored _ _ b

/-- Exact physical orientation on every root or clipped upper oblique
front. The omitted static top vertex is removed by the explicit bound
on v. Both outcomes for the other previous coefficient have already
been accounted for, including simultaneous arrivals. -/
theorem physicalRecord {H r : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (pos : 1≤r) (stop : 2*r+1≤2*H)
    (y z : ℤ) (high : 2*(r:ℤ)+1<y) (side : z=y-1 ∨ z=y+1) :
    (((((2*r:ℕ):ℤ)+1,y),(((2*r:ℕ):ℤ),z)):Point×Point)∈(run (limited H rear A) (2*r+1)).live ↔
      A (2*(r:ℤ)+1+y)=true ∧ y-(H:ℤ)-1≠(r:ℤ) ∧ pascal r (y-H-1)≠0 ∧
        pascal (r-1) (z-H-1)≠0 := by
  let t:=2*r
  let s:=limited H rear A
  have high' : (t:ℤ)+1<y := by dsimp [t]; push_cast; omega
  have front:=physicalFace H rear A down back (t:=t+1) (by omega) stop y (by push_cast;omega)
  have clock : (t+1-1)/2=r := by dsimp [t];omega
  rw [clock,Nat.cast_succ] at front
  have castT : (t:ℤ)=2*(r:ℤ) := by simp [t]
  constructor
  · intro live
    obtain ⟨cap,wave⟩:=front.mp ⟨_,live⟩
    have range:=waveRange wave
    have cs:=coefficientsOfRecord rear A down back pos stop y z high live
    exact ⟨castT ▸ cap,by omega,cs⟩
  · rintro ⟨cap,nonroof,lit,prev⟩
    have wave : axialWave r (y-H)≠0 := by
      rw [forcedPascal,if_neg (show y-(H:ℤ)≠(r:ℤ)+1 by omega),add_zero]
      exact lit
    obtain ⟨u,live⟩:=front.mpr ⟨castT ▸ cap,wave⟩
    have hit:=(memArrivals.mp live).2.2.2
    have wh:=onlyFrontParents (limitedFamily H rear A) (q:=((t:ℤ)+1,y)) rfl high' hit
    have sp:=wh.2.1 (by dsimp [t];omega)
    have need : u=((t:ℤ),z) := by
      apply Prod.ext wh.1
      by_contra diff
      have normal : u=((t:ℤ),u.2) := Prod.ext wh.1 rfl
      have recorded := normal ▸ live
      have cs:=coefficientsOfRecord rear A down back pos stop y u.2 high recorded
      let v:=y-(H:ℤ)-1
      have opposite : (z-H-1=v-1 ∧ u.2-H-1=v+1) ∨ (z-H-1=v+1 ∧ u.2-H-1=v-1) := by
        change u.2≠z at diff; dsimp [v]; omega
      have row : r-1+1=r := by omega
      apply lit; rw [←row]; change pascal (r-1+1) v=0
      rcases opposite with ⟨a,b⟩|⟨a,b⟩
      · exact conflict _ _ (a ▸ prev) (b ▸ cs.2)
      · exact conflict _ _ (b ▸ cs.2) (a ▸ prev)
    exact need ▸ live

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueFlightFacts
end ObliqueFlightFacts
open ObliqueFlightFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (axialWave forcedPascal)

private theorem ObliqueFlightFacts.interval (n : ℕ) (v : ℤ) (lit : pascal n v≠0) :
    -(n:ℤ)≤v ∧ v≤(n:ℤ) := by
  induction n generalizing v with
  | zero => change (if v=0 then (1:ZMod 2) else 0)≠0 at lit; split at lit <;> first | contradiction | omega
  | succ n ih =>
    change pascal n (v-1)+pascal n (v+1)≠0 at lit
    by_cases b : pascal n (v-1)=0
    · rw [b,zero_add] at lit; have:=ih _ lit;omega
    · have:=ih _ b;omega

private theorem ObliqueFlightFacts.cleanCorner {H t : ℕ} {rear : Finset Edge}
    (back : ∀ p∈vertices rear, backSite H p) {z : ℤ} (lo : 1≤t) (high : (t:ℤ)<z)
    (backClear : (H:ℤ)<t+1+z) (below : 2*(z-(H:ℤ))<(t:ℤ)+1) :
    ((t:ℤ)+1,z)∉vertices (rear∪obRoofs H) := by
  intro edge
  obtain ⟨e,hit,ends⟩:=Finset.mem_biUnion.mp edge
  have site (E : Finset Edge) (h : e∈E) : ((t:ℤ)+1,z)∈vertices E := Finset.mem_biUnion.mpr ⟨e,h,ends⟩
  rcases Finset.mem_union.mp hit with old|roof
  · have h:=back _ (site rear old); dsimp [backSite] at h;omega
  · have h:=staticRoof (site (obRoofs H) roof); dsimp [frontSite] at h;omega

private theorem ObliqueFlightFacts.travel {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool) {y z : ℤ}
    (high : (t:ℤ)<z) (offer : mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈offers (limited H rear A) (t+1) (run (limited H rear A) t))
    (corner : ((t:ℤ)+1,z)∉vertices (rear∪obRoofs H)) :
    mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)∈(run (limited H rear A) (t+1)).edges := by
  let s:=limited H rear A
  let e:=mkEdge ((t:ℤ),z) ((t:ℤ)+1,y)
  change e∈(run s t).edges∪accepted s (t+1) (run s t)
  by_cases old : e∈(run s t).edges
  · exact Finset.mem_union_left _ old
  apply Finset.mem_union_right _
  apply (acceptance (limitedFamily H rear A)).mpr
  refine ⟨offer,rfl,old,?_⟩
  rintro ⟨_,cross⟩
  have wall:=(oldCrossing (limitedFamily H rear A) (y:=y) high).mp cross
  rw [opp_mk] at wall
  apply corner
  apply Finset.mem_biUnion.mpr; refine ⟨_,wall,?_⟩
  rcases mk_cases ((t:ℤ),y) ((t:ℤ)+1,z) with f|f <;> rw [f] <;> simp

/-- Every visible extremal Pascal parent installs both diagonals on
time, even if the destination is on/beyond the mirror or the far cap,
and even when two incoming edges cancel the new tip. For the static
top parent the roof supplies one branch and the scripted jet the other. -/
theorem bothDiagonals {H r : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (pos : 1≤r) (stop : 2*r+1≤2*H)
    (z y : ℤ) (high : 2*(r:ℤ)<z) (side : y=z-1 ∨ y=z+1)
    (withinRegion : A (2*(r:ℤ)+z)=true) (lit : pascal (r-1) (z-H-1)≠0) :
    mkEdge (((2*r:ℕ):ℤ),z) ((((2*r:ℕ):ℤ)+1),y)∈(run (limited H rear A) (2*r+1)).edges := by
  let t:=2*r
  let s:=limited H rear A
  let p:Point:=(t,z)
  let q:Point:=((t:ℤ)+1,y)
  have castT : (t:ℤ)=2*(r:ℤ) := by simp [t]
  have hi : (t:ℤ)<z := by omega
  have time : t+1≤2*H := stop
  have even : t%2=0 := by dsimp [t];omega
  have posT : 2≤t := by dsimp [t];omega
  have cap : A ((t:ℤ)+z)=true := castT ▸ withinRegion
  have span:=interval _ _ lit
  have corner:=cleanCorner back (t:=t) (by omega) hi (by omega) (by omega)
  by_cases crest : z=(H:ℤ)+r
  · have lip : obLip H t=p := Prod.ext rfl (by dsimp [obLip,p];omega)
    have roof : obLip H (t+1)=((t:ℤ)+1,z+1) := by apply Prod.ext <;> dsimp [obLip] <;> omega
    rcases side with lower|upper
    · apply travel rear A hi _ corner
      apply Finset.mem_union_right _
      change _∈unoriented ((obJets H (t+1)).filter _)
      have when : 3≤t+1 ∧ t+1≤2*H ∧ (t+1)%2=1 := by omega
      rw [obJets,if_pos when,Nat.add_sub_cancel,lip]
      apply Finset.mem_image.mpr
      refine ⟨(p,(p.1+1,p.2-1)),Finset.mem_filter.mpr ⟨by simp,cap⟩,?_⟩
      dsimp [p]; rw [lower]
    · apply (runInvariant (limitedFamily H rear A) (t+1)).walls
      apply Finset.mem_union_right _; apply Finset.mem_biUnion.mpr
      refine ⟨t,Finset.mem_range.mpr (by omega),?_⟩
      rw [lip,roof,upper]; simp [p,castT]
  · have wave : axialWave (r-1) (z-H)≠0 := by
      rw [forcedPascal,if_neg (show z-(H:ℤ)≠((r-1:ℕ):ℤ)+1 by omega),add_zero]
      exact lit
    have hot := (physicalFace H rear A down back (t:=t) (by omega) (by omega) z hi).mpr
      ⟨cap,(show (t-1)/2=r-1 by dsimp [t];omega) ▸ wave⟩
    obtain ⟨u,h⟩:=hot
    have dir:=headed (limitedFamily H rear A) h rfl hi
    have xx : p.1-u.1=1 := dir.1
    have yy : p.2-u.2=0 := dir.2.1 even
    have step : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) := by
      rw [xx,yy]; simp [branchDirs,p,q];omega
    apply travel rear A hi _ corner
    apply Finset.mem_union_left _; apply Finset.mem_biUnion.mpr
    refine ⟨(p,u),h,Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr step,?_⟩⟩
    change mkEdge p (p.1+(q.1-p.1),p.2+(q.2-p.2))=mkEdge p q
    congr 1; apply Prod.ext <;> dsimp <;> omega

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueFenceFacts
end ObliqueFenceFacts
open ObliqueFenceFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

def Visible (A : ℤ → Bool) (p : Point) : Prop := p.1<p.2 ∧ A (p.1+p.2)=true
private theorem ObliqueFenceFacts.histories (s : Script) {n t : ℕ} (le : n≤t) : (run s n).edges⊆(run s t).edges := by
  induction t,le using Nat.le_induction with
  | base => exact fun _ h=>h
  | succ t _ ih => exact ih.trans Finset.subset_union_left

/-- A newly accepted diagonal can never be crossed by any past or future
installed diagonal. This only requires the input walls to avoid the
specific original edge when the opposing diagonal was initially present. -/
theorem noFuture {s : Script} {n k : ℕ} {p q : Point}
    (add : mkEdge p q∈accepted s (n+1) (run s n)) (diag : isDiag (mkEdge p q)=true) :
    oppDiag (mkEdge p q)∉(run s k).edges := by
  let e:=mkEdge p q
  have freeE:=Finset.mem_filter.mp add
  have reject:=Finset.mem_filter.mp freeE.1
  have prior : oppDiag e∉(run s n).edges := fun h=>reject.2.2.2 ⟨diag,h⟩
  have other : oppDiag e∉accepted s (n+1) (run s n) := by
    intro h;exact freeE.2 ⟨diag,(Finset.mem_filter.mp h).1⟩
  have invert : oppDiag (oppDiag e)=e := by dsimp [e];rw [opp_mk,opp_mk]
  have dg:=opposite_is_diagonal diag
  by_cases smaller : k≤n
  · exact fun h=>prior (histories s smaller h)
  have after : n+1≤k := by omega
  induction k,after using Nat.le_induction with
  | base => exact fun h=>(Finset.mem_union.mp h).elim prior other
  | succ t ge ih =>
    intro h
    rcases Finset.mem_union.mp h with old|fresh
    · exact ih (by omega) old
    · have stop:=(Finset.mem_filter.mp (Finset.mem_filter.mp fresh).1).2.2.2
      have p0 : e∈(run s (n+1)).edges := Finset.mem_union_right _ add
      exact stop ⟨dg,invert ▸ histories s ge p0⟩
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem liveInsideCap {h t : ℕ} {c : ℤ} {p u : Point}
    (live : (p,u)∈(run (oneSide h c) t).live) : p.1+p.2<c := by
  cases t with
  | zero => simp [run,initial,oneSide] at live
  | succ t => simpa only [oneSide,insideCap,decide_eq_true_eq] using (memArrivals.mp live).2.1
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalFacts
end HorizontalFacts
open HorizontalFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def point (H : ℤ) (p : Point) : Point := (p.1,2*H-p.2)

/-- Reflection preserves lexicographic order off vertical lines and
reverses it on a vertical line. This map is involutive on all edge pairs. -/
def refl (H : ℤ) (e : Edge) : Edge :=
  if e.1.1=e.2.1 then (point H e.2,point H e.1) else (point H e.1,point H e.2)

@[simp] theorem point2 (H : ℤ) (p : Point) : point H (point H p)=p := by
  apply Prod.ext <;> dsimp [point] <;> omega
@[simp] theorem pointInj {H : ℤ} {p q : Point} : point H p=point H q ↔ p=q :=
  ⟨fun h => by simpa using congrArg (point H) h,congrArg _⟩

@[simp] theorem refl2 (H : ℤ) (e : Edge) : refl H (refl H e)=e := by
  obtain ⟨p,q⟩ := e
  by_cases h : p.1=q.1
  · rw [show refl H (p,q)=(point H q,point H p) from if_pos h]
    rw [show refl H (point H q,point H p)=(point H (point H p),point H (point H q)) from if_pos h.symm]
    rw [point2,point2]
  · rw [show refl H (p,q)=(point H p,point H q) from if_neg h]
    rw [show refl H (point H p,point H q)=(point H (point H p),point H (point H q)) from if_neg h]
    rw [point2,point2]
@[simp] theorem reflMk (H : ℤ) (p q : Point) : refl H (mkEdge p q)=mkEdge (point H p) (point H q) := by
  obtain ⟨x,y⟩ := p; obtain ⟨X,Y⟩ := q
  by_cases same : x=X
  · subst X
    by_cases ord : y≤Y <;> by_cases equal : y=Y <;>
      simp [mkEdge,ptLe,refl,point,ord,equal] <;> omega
  · by_cases ord : x<X <;> simp [mkEdge,ptLe,refl,point,same,Ne.symm same,ord]

@[simp] theorem reflDiag (H : ℤ) (e : Edge) : isDiag (refl H e)=isDiag e := by
  rcases e with ⟨⟨x,y⟩,⟨X,Y⟩⟩
  by_cases h : x=X <;> apply Bool.eq_iff_iff.mpr <;> simp [isDiag,refl,point,h]

@[simp] theorem reflOpp (H : ℤ) (e : Edge) : refl H (oppDiag e)=oppDiag (refl H e) := by
  change refl H (mkEdge _ _)=_
  rw [reflMk]
  rcases e with ⟨⟨x,y⟩,⟨X,Y⟩⟩
  by_cases h : x=X
  · simp only [refl,if_pos h,oppDiag,point]; exact mk_swap _ _
  · simp only [refl,if_neg h,oppDiag,point]

def Edges (H : ℤ) (S : Finset Edge) : Prop := ∀ e, refl H e∈S ↔ e∈S
def Records (H : ℤ) (L : Finset (Point×Point)) : Prop := ∀ p u, (point H p,point H u)∈L ↔ (p,u)∈L

theorem incident {H : ℤ} {e : Edge} {p q : Point} :
    ((refl H e).1=point H p ∧ (refl H e).2=point H q ∨
    (refl H e).1=point H q ∧ (refl H e).2=point H p) ↔
    (e.1=p ∧ e.2=q ∨ e.1=q ∧ e.2=p) := by
  unfold refl
  split <;> simp only [pointInj] <;> tauto

theorem star {H : ℤ} {S : Finset Edge} (es : Edges H S) (p q : Point) :
    point H q∈neighbors S (point H p) ↔ q∈neighbors S p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨f,member,ends⟩
    exact ⟨refl H f,(es f).mpr member,(incident (H:=H)).mp (by simpa using ends)⟩
  · rintro ⟨e,member,ends⟩
    exact ⟨refl H e,(es e).mpr member,incident.mpr ends⟩

theorem degree {H : ℤ} {S : Finset Edge} (es : Edges H S) (p : Point) :
    (neighbors S (point H p)).card=(neighbors S p).card := by
  have image : neighbors S (point H p)=(neighbors S p).image (point H) := by
    ext u
    obtain ⟨u,rfl⟩ : ∃q,point H q=u := ⟨point H u,point2 _ _⟩
    simp [star es,Finset.mem_image]
  rw [image,Finset.card_image_of_injective]; exact fun _ _ h => pointInj.mp h

theorem vertex {H : ℤ} {S : Finset Edge} (es : Edges H S) (p : Point) :
    point H p∈vertices S ↔ p∈vertices S := by
  rw [vertex_iff,vertex_iff]
  exact ⟨fun ⟨u,mem⟩ => ⟨point H u,(star es p _).mp (by simpa using mem)⟩,
    fun ⟨u,mem⟩ => ⟨point H u,(star es p u).mpr mem⟩⟩

private theorem HorizontalFacts.direction {x y : ℤ} {b : Point} (h : b∈branchDirs (x,y)) :
    (b.1,-b.2)∈branchDirs (x,-y) := by
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [branchDirs,hx,hy] at h ⊢ <;>
    rcases h with rfl|rfl <;> simp

theorem branchForward (H : ℤ) {p u : Point} {e : Edge} (h : e∈branches p u) :
    refl H e∈branches (point H p) (point H u) := by
  obtain ⟨b,turn,rfl⟩ := Finset.mem_image.mp h
  rw [reflMk]
  apply Finset.mem_image.mpr
  refine ⟨(b.1,-b.2),List.mem_toFinset.mpr ?_,?_⟩
  · have dy : (point H p).2-(point H u).2= -(p.2-u.2) := by dsimp [point]; omega
    rw [dy]; exact direction (List.mem_toFinset.mp turn)
  · congr 1; apply Prod.ext <;> dsimp [point] <;> omega

structure Symmetric (H : ℤ) (s : Script) : Prop where
  walls : Edges H s.walls
  jets (t) : Edges H (s.jetsAt t)
  seeds : Records H s.seeds
  allowed (p) : s.allowed (point H p)=s.allowed p
  allowsEdge (e) : s.allowsEdge (refl H e)=s.allowsEdge e

theorem rawSym {H : ℤ} {s : Script} (g : Symmetric H s) (t : ℕ) {z : State}
    (live : Records H z.live) : Edges H (offers s t z) := by
  have keep {e : Edge} (h : e∈offers s t z) : refl H e∈offers s t z := by
    rcases Finset.mem_union.mp h with dyn|jet
    · obtain ⟨⟨p,u⟩,pair,branch⟩ := Finset.mem_biUnion.mp dyn
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(point H p,point H u),(live p u).mpr pair,branchForward H branch⟩)
    · exact Finset.mem_union_right _ ((g.jets t e).mpr jet)
  exact fun e => ⟨fun h => by simpa using keep h,keep⟩

theorem addSym {H : ℤ} {s : Script} (g : Symmetric H s) (t : ℕ) {z : State}
    (history : Edges H z.edges) (live : Records H z.live) : Edges H (accepted s t z) := by
  have raw := rawSym g t live
  have same : Edges H (free s t z) := by
    intro e; unfold free
    rw [Finset.mem_filter,Finset.mem_filter,raw,g.allowsEdge,history,reflDiag,←reflOpp,history]
  intro e; unfold accepted; rw [Finset.mem_filter,Finset.mem_filter,same,reflDiag,←reflOpp,same]

theorem runSym {H : ℤ} {s : Script} (g : Symmetric H s) (t : ℕ) :
    Edges H (run s t).edges ∧ Records H (run s t).live := by
  induction t with
  | zero => exact ⟨g.walls,g.seeds⟩
  | succ t ih =>
    let z := run s t
    let a := accepted s (t+1) z
    have added : Edges H a := addSym g (t+1) ih.1 ih.2
    constructor
    · intro e; change refl H e∈z.edges∪a ↔ e∈z.edges∪a
      rw [Finset.mem_union,Finset.mem_union,ih.1,added]
    · intro p u
      change (point H p,point H u)∈arrivals s z.edges a ↔ (p,u)∈arrivals s z.edges a
      rw [memArrivals,memArrivals,vertex ih.1,g.allowed,degree added,star added]

end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.Mirror
namespace MirrorCoreFacts
end MirrorCoreFacts
open MirrorCoreFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def flip (e : Edge) := mkEdge e.1.swap e.2.swap

theorem flipMk (p q : Point) : flip (mkEdge p q)=mkEdge p.swap q.swap := by
  rcases mk_cases p q with h|h
  · rw [h]; rfl
  · rw [h]; exact mk_swap _ _

theorem flipTwice (e : Edge) : flip (flip e)=mkEdge e.1 e.2 := by
  unfold flip
  rcases mk_cases e.1.swap e.2.swap with h|h
  · rw [h]; rfl
  · rw [h]; exact mk_swap _ _

theorem flipDiag (e : Edge) : isDiag (flip e)=isDiag e := by
  rw [flip,diag_mk]
  exact Bool.and_comm _ _

theorem flipOpp (e : Edge) : flip (oppDiag e)=oppDiag (flip e) := by
  change flip (mkEdge _ _)=oppDiag (mkEdge _ _)
  rw [flipMk,opp_mk]
  exact mk_swap _ _

structure Edges (S : Finset Edge) : Prop where
  canon : ∀ e∈S, mkEdge e.1 e.2=e
  other : ∀ e∈S, flip e∈S

theorem Edges.mem {S : Finset Edge} (h : Edges S) {e : Edge}
    (can : mkEdge e.1 e.2=e) : flip e∈S ↔ e∈S := by
  refine ⟨fun m => ?_,h.other e⟩
  have n:=h.other _ m
  rwa [flipTwice,can] at n

theorem Edges.union {S T : Finset Edge} (h : Edges S) (k : Edges T) : Edges (S∪T) := by
  constructor <;> intro e m <;> rcases Finset.mem_union.mp m with v|v
  · exact h.canon _ v
  · exact k.canon _ v
  · exact Finset.mem_union_left _ (h.other _ v)
  · exact Finset.mem_union_right _ (k.other _ v)

theorem Edges.filter {S : Finset Edge} (h : Edges S) (P : Edge → Prop) [DecidablePred P]
    (inv : ∀ e∈S, P e → P (flip e)) : Edges (S.filter P) := by
  constructor <;> intro e m
  · exact h.canon _ (Finset.mem_filter.mp m).1
  · obtain ⟨old,keep⟩:=Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨h.other _ old,inv e old keep⟩

theorem Edges.neighbor {S : Finset Edge} (h : Edges S) (p u : Point) :
    u.swap∈neighbors S p.swap ↔ u∈neighbors S p := by
  rw [neighbor_mk h.canon,neighbor_mk h.canon,←flipMk]
  exact h.mem (canon_mk _ _)

theorem Edges.vertex {S : Finset Edge} (h : Edges S) (p : Point) :
    p.swap∈vertices S ↔ p∈vertices S := by
  rw [vertex_iff,vertex_iff]
  constructor
  · rintro ⟨u,m⟩
    exact ⟨u.swap,(h.neighbor p u.swap).mp (by simpa using m)⟩
  · rintro ⟨u,m⟩
    exact ⟨u.swap,(h.neighbor p u).mpr m⟩

theorem Edges.degree {S : Finset Edge} (h : Edges S) (p : Point) :
    (neighbors S p.swap).card=(neighbors S p).card := by
  have eq : neighbors S p.swap=(neighbors S p).image Prod.swap := by
    ext u
    rw [Finset.mem_image]
    constructor
    · intro m
      exact ⟨u.swap,(h.neighbor p u.swap).mp (by simpa using m),by simp⟩
    · rintro ⟨w,m,rfl⟩
      exact (h.neighbor p w).mpr m
  rw [eq,Finset.card_image_of_injective _ Prod.swap_injective]

def Records (L : Finset (Point × Point)) : Prop :=
  ∀ p u, (p,u)∈L → (p.swap,u.swap)∈L

private theorem MirrorCoreFacts.swapDirections {d b : Point} (nonzero : d≠(0,0))
    (hb : b∈branchDirs d) : b.swap∈branchDirs d.swap := by
  obtain ⟨x,y⟩:=d
  obtain ⟨u,v⟩:=b
  by_cases hx : x=0 <;> by_cases hy : y=0 <;>
    simp [branchDirs,hx,hy] at hb ⊢ <;> simp_all <;> tauto

theorem branchMirror {p u : Point} (diff : p≠u) {e : Edge} (he : e∈branches p u) :
    flip e∈branches p.swap u.swap := by
  obtain ⟨b,mem,be⟩:=Finset.mem_image.mp he
  rw [←be,flipMk]
  apply Finset.mem_image.mpr
  refine ⟨b.swap,List.mem_toFinset.mpr ?_,rfl⟩
  apply swapDirections _ (List.mem_toFinset.mp mem)
  intro h
  apply diff
  obtain ⟨_,_⟩:=Prod.mk.inj h
  exact Prod.ext (by omega) (by omega)

def Proper (L : Finset (Point × Point)) : Prop :=
  ∀ p u, (p,u)∈L → p≠u

theorem rawMirror {L : Finset (Point × Point)} (paired : Records L) (clean : Proper L) :
    Edges (L.biUnion fun pair => branches pair.1 pair.2) := by
  constructor <;> intro e m <;> obtain ⟨⟨p,u⟩,tip,edge⟩:=Finset.mem_biUnion.mp m
  · obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp edge
    exact canon_mk _ _
  · exact Finset.mem_biUnion.mpr ⟨(p.swap,u.swap),paired p u tip,
      branchMirror (clean _ _ tip) edge⟩

structure Symmetric (s : Script) : Prop where
  walls : Edges s.walls
  jets : ∀ t, Edges (s.jetsAt t)
  seeds : Records s.seeds
  allowed : ∀ p, s.allowed p.swap=s.allowed p
  allowedEdge : ∀ e, s.allowsEdge (flip e)=s.allowsEdge e

theorem closedOffers {s : Script} (h : Symmetric s) (t : ℕ) {z : State}
    (paired : Records z.live) (clean : Proper z.live) : Edges (offers s t z) :=
  (rawMirror paired clean).union (h.jets t)

theorem closedFree {s : Script} (h : Symmetric s) (t : ℕ) {z : State}
    (old : Edges z.edges) (paired : Records z.live) (clean : Proper z.live) :
    Edges (free s t z) := by
  have src:=closedOffers h t paired clean
  apply src.filter
  intro e em pf
  rw [h.allowedEdge,old.mem (src.canon _ em),flipDiag,←flipOpp,
    old.mem (e:=oppDiag e) (canon_mk _ _)]
  exact pf

theorem closedAccepted {s : Script} (h : Symmetric s) (t : ℕ) {z : State}
    (old : Edges z.edges) (paired : Records z.live) (clean : Proper z.live) :
    Edges (accepted s t z) := by
  have src:=closedFree h t old paired clean
  apply src.filter
  intro e _ pf
  rw [flipDiag,←flipOpp,src.mem (e:=oppDiag e) (canon_mk _ _)]
  exact pf

theorem closedArrivals {s : Script} (h : Symmetric s) {earlier add : Finset Edge}
    (old : Edges earlier) (new : Edges add) : Records (arrivals s earlier add) := by
  intro p u m
  rw [memArrivals] at m ⊢
  rwa [old.vertex,h.allowed,new.degree,new.neighbor]

def NoLoops (A : Finset Edge) : Prop := ∀ e∈A, e.1≠e.2

private theorem MirrorCoreFacts.rawProper {L : Finset (Point × Point)} (clean : Proper L) :
    NoLoops (L.biUnion fun pair => branches pair.1 pair.2) := by
  intro e m
  obtain ⟨⟨p,u⟩,tip,edge⟩:=Finset.mem_biUnion.mp m
  obtain ⟨b,walk,eq⟩:=Finset.mem_image.mp edge
  have diff:=clean p u tip
  have db : b≠(0,0) := by
    intro zero
    subst b
    obtain ⟨x,y⟩:=p
    obtain ⟨a,c⟩:=u
    have z:=List.mem_toFinset.mp walk
    by_cases hx : x-a=0 <;> by_cases hy : y-c=0 <;>
      simp [branchDirs,hx,hy] at z <;> simp_all <;> omega
  rw [←eq]
  rcases mk_cases p (p.1+b.1,p.2+b.2) with e|e <;> rw [e] <;> intro same
  all_goals
    obtain ⟨x,y⟩:=p
    obtain ⟨a,c⟩:=b
    apply db
    simp only [Prod.mk.injEq] at same ⊢
    omega

theorem acceptedOffer {s : Script} {t : ℕ} {z : State} {e : Edge} (m : e∈accepted s t z) :
    e∈offers s t z := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1

def NoAxis (L : Finset (Point × Point)) : Prop :=
  ∀ p u, (p,u)∈L → p.1≠p.2

def NoLineEdge (A : Finset Edge) : Prop :=
  ∀ p q : Point, p.1=p.2 → q.1=q.2 → mkEdge p q∉A

private theorem MirrorCoreFacts.noLineOffers {s : Script} {z : State} {t : ℕ}
    (live : NoAxis z.live) (jet : NoLineEdge (s.jetsAt t)) : NoLineEdge (offers s t z) := by
  intro p q pa qa m
  rcases Finset.mem_union.mp m with raw|j
  · obtain ⟨⟨v,u⟩,tip,e⟩:=Finset.mem_biUnion.mp raw
    obtain ⟨_,_,eq⟩:=Finset.mem_image.mp e
    rcases in_mk_edge eq with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact live _ _ tip pa
    · exact live _ _ tip qa
  · exact jet _ _ pa qa j

structure CleanScript (s : Script) : Prop where
  initial : Proper s.seeds
  jets : ∀ t, NoLoops (s.jetsAt t)

structure CleanState (z : State) : Prop where
  edges : Edges z.edges
  paired : Records z.live
  proper : Proper z.live

theorem cleanRun {s : Script} (h : Symmetric s) (c : CleanScript s) (t : ℕ) :
    CleanState (run s t) := by
  induction t with
  | zero => exact ⟨h.walls,h.seeds,c.initial⟩
  | succ t ih =>
    let z:=run s t
    let add:=accepted s (t+1) z
    have paired : Edges add := closedAccepted h _ ih.edges ih.paired ih.proper
    refine ⟨ih.edges.union paired,closedArrivals h ih.edges paired,?_⟩
    intro p u tip
    have mem := (memArrivals.mp tip).2.2.2
    have hit : mkEdge p u∈add := (neighbor_mk paired.canon _ _).mp mem
    have nl : (mkEdge p u).1≠(mkEdge p u).2 := by
      rcases Finset.mem_union.mp (acceptedOffer hit) with raw|jet
      · exact rawProper ih.proper _ raw
      · exact c.jets _ _ jet
    intro eq
    subst u
    rcases mk_cases p p with eq|eq <;> rw [eq] at nl <;> contradiction

/-- Symmetric arrivals on the diagonal have a symmetric unique predecessor.
If no emission can lie along the diagonal, each point there is sterile. -/
theorem axisSterile {s : Script} (h : Symmetric s) (c : CleanScript s)
    (start : NoAxis s.seeds) (noAxisJets : ∀ t, NoLineEdge (s.jetsAt t)) (t : ℕ) :
    NoAxis (run s t).live := by
  induction t with
  | zero => exact start
  | succ t ih =>
    let z:=run s t
    let add:=accepted s (t+1) z
    have old:=cleanRun h c t
    have paired : Edges add:=closedAccepted h _ old.edges old.paired old.proper
    intro p u tip equal
    have cross : p.swap=p := Prod.ext equal.symm equal
    obtain ⟨_,_,one,mem⟩:=memArrivals.mp tip
    change (neighbors add p).card=1 at one
    change u∈neighbors add p at mem
    have other := (paired.neighbor p u).mpr mem
    rw [cross] at other
    obtain ⟨w,ww⟩:=Finset.card_eq_one.mp one
    rw [ww,Finset.mem_singleton] at mem other
    have same : u.swap=u := other.trans mem.symm
    have hit : mkEdge p u∈add := (neighbor_mk paired.canon _ _).mp (ww ▸ Finset.mem_singleton.mpr mem)
    exact noLineOffers ih (noAxisJets _) _ _ equal (congrArg Prod.snd same) (acceptedOffer hit)

end ToothpickGrowth.Room.Frozen.Mirror
end

section

namespace ToothpickGrowth.Room.Frozen.Mirror
namespace MirrorHalfFacts
end MirrorHalfFacts
open MirrorHalfFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Some corner of the edge's axis-aligned rectangle lies in x>y. This
region of relevant edges is closed under taking the opposite diagonal. -/
def Visible (e : Edge) : Prop :=
  e.1.2<e.1.1 ∨ e.2.2<e.1.1 ∨ e.1.2<e.2.1 ∨ e.2.2<e.2.1

instance (e : Edge) : Decidable (Visible e) := by unfold Visible; infer_instance

theorem visibleMk (p q : Point) : Visible (mkEdge p q) ↔
    p.2<p.1 ∨ q.2<p.1 ∨ p.2<q.1 ∨ q.2<q.1 := by
  rcases mk_cases p q with h|h <;> rw [h] <;> simp only [Visible] <;> tauto

theorem visibleOpp (e : Edge) : Visible (oppDiag e) ↔ Visible e := by
  change Visible (mkEdge _ _) ↔ _
  rw [visibleMk]
  simp only [Visible]
  tauto

/-- An emission from the negative open half-plane can touch the positive
half-plane only by the edge joining the source to its diagonal reflection. -/
theorem crossesByReflection {p q : Point} (adj : Adjacent p q)
    (below : p.1<p.2) (visible : Visible (mkEdge p q)) : q=p.swap := by
  rw [visibleMk] at visible
  obtain ⟨a,b,c,d⟩:=adj
  apply Prod.ext <;> dsimp <;> omega

def half (s : Script) : Script where
  walls:=s.walls
  jetsAt t:=(s.jetsAt t).filter Visible
  seeds:=s.seeds.filter fun z => z.1.2<z.1.1
  allowed p:=s.allowed p && decide (p.2<p.1)
  allowsEdge:=s.allowsEdge

def Short (A : Finset Edge) : Prop := ∀ e∈A, Adjacent e.1 e.2

def ShortLive (R : Finset (Point × Point)) : Prop :=
  ∀ p u, (p,u)∈R → Adjacent p u

private theorem MirrorHalfFacts.adjSym {p q : Point} (h : Adjacent p q) : Adjacent q p := by
  unfold Adjacent at *; omega

private theorem MirrorHalfFacts.shortBranch {p u : Point} (adj : Adjacent p u) {e : Edge} (m : e∈branches p u) :
    Adjacent e.1 e.2 := by
  obtain ⟨b,mem,eq⟩:=Finset.mem_image.mp m
  have walk:=List.mem_toFinset.mp mem
  have drop : Adjacent p (p.1+b.1,p.2+b.2) := by
    obtain ⟨x,y⟩:=p
    obtain ⟨a,c⟩:=u
    obtain ⟨v,w⟩:=b
    by_cases hx : x-a=0 <;> by_cases hy : y-c=0 <;>
      simp [branchDirs,hx,hy] at walk <;> unfold Adjacent at * <;> dsimp at * <;> omega
  rw [←eq]
  rcases mk_cases p (p.1+b.1,p.2+b.2) with h|h <;> rw [h]
  · exact drop
  · exact adjSym drop

theorem shortRun {s : Script} (init : ShortLive s.seeds) (jets : ∀ t, Short (s.jetsAt t)) (t : ℕ) :
    ShortLive (run s t).live := by
  induction t with
  | zero => exact init
  | succ t ih =>
    intro p u tip
    let z:=run s t
    let add:=accepted s (t+1) z
    have mem : u∈neighbors add p := (memArrivals.mp tip).2.2.2
    obtain ⟨e,hit,ends⟩:=(neighbor_iff _ _ _).mp mem
    have short : Adjacent e.1 e.2 := by
      rcases Finset.mem_union.mp (acceptedOffer hit) with raw|jet
      · obtain ⟨⟨p,u⟩,tip,br⟩:=Finset.mem_biUnion.mp raw
        exact shortBranch (ih _ _ tip) br
      · exact jets _ _ jet
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short
    · exact adjSym short

structure HalfFits (full single : State) : Prop where
  edges : ∀ e, Visible e → (e∈single.edges ↔ e∈full.edges)
  live : ∀ p u, (p,u)∈single.live ↔ p.2<p.1 ∧ (p,u)∈full.live

private theorem MirrorHalfFacts.coverRaw {g l : State} (fit : HalfFits g l) (symm : Records g.live)
    (proper : Proper g.live) (short : ShortLive g.live) (off : NoAxis g.live)
    {e : Edge} (vis : Visible e) :
    e∈l.live.biUnion (fun z => branches z.1 z.2) ↔
    e∈g.live.biUnion (fun z => branches z.1 z.2) := by
  constructor <;> intro hit <;> obtain ⟨⟨p,u⟩,tip,edge⟩:=Finset.mem_biUnion.mp hit
  · exact Finset.mem_biUnion.mpr ⟨(p,u),((fit.live _ _).mp tip).2,edge⟩
  · by_cases pos : p.2<p.1
    · exact Finset.mem_biUnion.mpr ⟨(p,u),(fit.live _ _).mpr ⟨pos,tip⟩,edge⟩
    have neg : p.1<p.2 := lt_of_le_of_ne (by omega) (off p u tip)
    obtain ⟨b,_,eq⟩:=Finset.mem_image.mp edge
    let q : Point:=(p.1+b.1,p.2+b.2)
    change mkEdge p q=e at eq
    have close:=shortBranch (short p u tip) edge
    have localAdj : Adjacent p q := by
      rw [←eq] at close
      rcases mk_cases p q with h|h <;> rw [h] at close
      · exact close
      · exact adjSym close
    have other:=crossesByReflection localAdj neg (eq ▸ vis)
    have fixed : flip e=e := by
      rw [←eq,flipMk,other]
      exact mk_swap _ _
    exact Finset.mem_biUnion.mpr ⟨(p.swap,u.swap),
      (fit.live _ _).mpr ⟨neg,symm p u tip⟩,fixed ▸ branchMirror (proper _ _ tip) edge⟩

private theorem MirrorHalfFacts.coverOffers {s : Script} (t : ℕ) {g l : State} (fit : HalfFits g l)
    (symm : Records g.live) (proper : Proper g.live) (short : ShortLive g.live)
    (off : NoAxis g.live) {e : Edge} (vis : Visible e) :
    e∈offers (half s) t l ↔ e∈offers s t g := by
  simp only [offers,Finset.mem_union,half,Finset.mem_filter,vis,and_true,
    coverRaw fit symm proper short off vis]

private theorem MirrorHalfFacts.coverFree {s : Script} (t : ℕ) {g l : State} (fit : HalfFits g l)
    (symm : Records g.live) (proper : Proper g.live) (short : ShortLive g.live)
    (off : NoAxis g.live) {e : Edge} (vis : Visible e) :
    e∈free (half s) t l ↔ e∈free s t g := by
  simp only [free,Finset.mem_filter,coverOffers t fit symm proper short off vis,
    fit.edges e vis,fit.edges _ ((visibleOpp e).mpr vis)]
  rfl

private theorem MirrorHalfFacts.coverAdds {s : Script} (t : ℕ) {g l : State} (fit : HalfFits g l)
    (symm : Records g.live) (proper : Proper g.live) (short : ShortLive g.live)
    (off : NoAxis g.live) {e : Edge} (vis : Visible e) :
    e∈accepted (half s) t l ↔ e∈accepted s t g := by
  simp only [accepted,Finset.mem_filter,coverFree t fit symm proper short off vis,
    coverFree t fit symm proper short off ((visibleOpp e).mpr vis)]

private theorem MirrorHalfFacts.coverNeighbors {A B : Finset Edge}
    (agree : ∀ e, Visible e → (e∈A ↔ e∈B)) {p : Point} (pos : p.2<p.1) :
    neighbors A p=neighbors B p := by
  have follows {S T : Finset Edge} (move : ∀ e, Visible e → e∈S → e∈T) {u : Point}
      (m : u∈neighbors S p) : u∈neighbors T p := by
    obtain ⟨e,hit,ends⟩:=(neighbor_iff _ _ _).mp m
    have seen : Visible e := by
      rcases ends with ⟨ep,_⟩|⟨_,ep⟩ <;> unfold Visible <;> rw [ep] <;> tauto
    exact (neighbor_iff _ _ _).mpr ⟨e,move _ seen hit,ends⟩
  ext u
  exact ⟨follows fun e v => (agree e v).mp,follows fun e v => (agree e v).mpr⟩

/-- Exact projection onto the strict x>y half-plane. This permits the
shared reflected edge that jumps from x−y=1 directly to −1. -/
theorem exactHalf {s : Script} (h : Symmetric s) (c : CleanScript s)
    (start : NoAxis s.seeds) (noJet : ∀ t, NoLineEdge (s.jetsAt t))
    (s0 : ShortLive s.seeds) (sj : ∀ t, Short (s.jetsAt t)) (t : ℕ) :
    HalfFits (run s t) (run (half s) t) := by
  induction t with
  | zero =>
    constructor
    · intro e _; rfl
    · intro p u; simp [run,initial,half,and_comm]
  | succ t ih =>
    let g:=run s t
    let l:=run (half s) t
    have cl:=cleanRun h c t
    have sh:=shortRun s0 sj t
    have ax:=axisSterile h c start noJet t
    have add : ∀ e, Visible e → (e∈accepted (half s) (t+1) l ↔ e∈accepted s (t+1) g) :=
      fun _ v => coverAdds _ ih cl.paired cl.proper sh ax v
    constructor
    · intro e v
      change e∈l.edges∪accepted (half s) (t+1) l ↔ e∈g.edges∪accepted s (t+1) g
      rw [Finset.mem_union,Finset.mem_union,ih.edges e v,add e v]
    · intro p u
      change (p,u)∈arrivals (half s) l.edges _ ↔ _ ∧ (p,u)∈arrivals s g.edges _
      rw [memArrivals,memArrivals]
      by_cases pos : p.2<p.1
      · have oldN:=coverNeighbors ih.edges pos
        have newN:=coverNeighbors add pos
        rw [vertex_iff,vertex_iff,oldN,newN]
        simp [half,pos,g]
      · simp [half,pos]

end ToothpickGrowth.Room.Frozen.Mirror
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalOrdinaryFacts
end HorizontalOrdinaryFacts
open HorizontalOrdinaryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem HorizontalOrdinaryFacts.closed {H : ℤ} {S : Finset Edge} (f : ∀ e∈S, refl H e∈S) : Edges H S :=
  fun _ => ⟨fun h => by simpa using f _ h,f _⟩

theorem rearSym (H : ℕ) : Edges H (axialRear H) := by
  apply closed
  intro e m
  obtain ⟨i,idx,mem⟩ := Finset.mem_biUnion.mp m
  have lt := Finset.mem_range.mp idx
  let j := H-1-i
  have back : (j:ℤ)=(H:ℤ)-1-i := by dsimp [j]; omega
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
  rcases mem with rfl|rfl
  · right; rw [reflMk,back]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega
  · left; rw [reflMk,back]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega
@[simp] theorem lipLo (H i : ℕ) : point H (sideLip H false i)=sideLip H true i := rfl
@[simp] theorem lipHi (H i : ℕ) : point H (sideLip H true i)=sideLip H false i := by
  rw [←lipLo,point2]

theorem roofsSym (H : ℕ) : Edges H (axialRoofs H) := by
  apply closed
  intro e m
  obtain ⟨i,idx,mem⟩ := Finset.mem_biUnion.mp m
  apply Finset.mem_biUnion.mpr
  refine ⟨i,idx,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
  rcases mem with rfl|rfl <;> simp

def lowEdge (t : ℕ) : Edge :=
  mkEdge ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2)

theorem jetsPair (H t : ℕ) :
    unoriented (axialJets H t) = if 4≤t ∧ t≤2*H ∧ t%2=0 then
      {lowEdge t,refl H (lowEdge t)} else ∅ := by
  unfold axialJets
  split
  · have hi : 2*(H:ℤ)-((t:ℤ)/2-1)-1=2*(H:ℤ)-(t:ℤ)/2 := by omega
    simp [unoriented,lowEdge,point,hi]
  · simp [unoriented, *]
def standard (H : ℕ) (rear : Finset Edge) : Script where
  walls := rear∪axialRoofs H
  jetsAt t := unoriented (axialJets H t)

theorem standardSym (H : ℕ) {rear : Finset Edge} (back : Edges H rear) :
    Symmetric H (standard H rear) where
  walls := by intro e; simp only [standard,Finset.mem_union,back e,roofsSym H e]
  jets t := by
    change Edges H (unoriented (axialJets H t))
    rw [jetsPair]; split
    · apply closed; intro e m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
      rcases m with rfl|rfl <;> simp
    · simp [Edges]
  seeds := by simp [Records,standard]
  allowed _ := rfl
  allowsEdge _ := rfl
end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
namespace AcceptedReplayFacts
end AcceptedReplayFacts
open AcceptedReplayFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- The old status of a watched vertex is stored independently. A branch
from an old internal tip into a forbidden exterior site can therefore be
ignored when it has no bearing on a later inside arrival. -/
structure Fits (I : Point → Prop) (T : Edge → Prop) (g l : State) : Prop where
  history {e : Edge} : T e → (e∈g.edges ↔ e∈l.edges)
  seen {p : Point} : I p → (p∈vertices g.edges ↔ p∈vertices l.edges)
  tips {p u : Point} : I p → ((p,u)∈g.live ↔ (p,u)∈l.live)

def fromInside (I : Point → Prop) (z : State) (e : Edge) : Prop :=
  ∃ p u, I p ∧ (p,u)∈z.live ∧ e∈branches p u

def touches (e : Edge) (p : Point) : Prop := e.1=p ∨ e.2=p

/-- Sufficient geometric facts at one pair of clocks, with a = outer
and b = local script. A physical accepted edge is required for entry.
Historical diagonals omitted under the physical caps need only be
considered when a watched edge can actually use their cell. -/
structure Evidence (I : Point → Prop) (T : Edge → Prop) (a b : Script)
    (ta tb : ℕ) (g l : State) : Prop where
  allow {p} : I p → a.allowed p=b.allowed p
  allowEdge {e} : T e → a.allowsEdge e=b.allowsEdge e
  shadow {e} : T e → isDiag e=true → T (oppDiag e) ∨ oppDiag e∈b.walls
  barriers : b.walls⊆l.edges
  noWallCross {e} : T e → e∈accepted a ta g → isDiag e=true → oppDiag e∉b.walls
  parentAccepts {e} : T e → e∈free a ta g → e∈accepted a ta g
  emit {e} : T e → e∈b.jetsAt tb → e∈offers a ta g
  enter {e} : T e → e∈accepted a ta g → e∈b.jetsAt tb ∨ fromInside I g e
  localize {e} : T e → e∈offers b tb l → e∈b.jetsAt tb ∨ fromInside I l e
  watchedOuter {e p} : I p → p∉vertices g.edges → e∈accepted a ta g → touches e p → T e
  watchedLocal {e p} : I p → p∉vertices l.edges → e∈accepted b tb l → touches e p → T e

private theorem AcceptedReplayFacts.emitted {I s t z e} (h : fromInside I z e) : e∈offers s t z := by
  obtain ⟨p,u,_,pair,branch⟩:=h
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),pair,branch⟩)

private theorem AcceptedReplayFacts.flipInside {I T g l} (fit : Fits I T g l) (e : Edge) :
    fromInside I g e ↔ fromInside I l e := by
  constructor <;> rintro ⟨p,u,h,m,branch⟩
  · exact ⟨p,u,h,(fit.tips h).mp m,branch⟩
  · exact ⟨p,u,h,(fit.tips h).mpr m,branch⟩

theorem outerIffFree {I T a b ta tb g l} (fit : Fits I T g l)
    (d : Evidence I T a b ta tb g l) {e : Edge} (watched : T e) :
    e∈accepted a ta g ↔ e∈free b tb l := by
  constructor
  · intro add
    have dat:=Finset.mem_filter.mp (Finset.mem_filter.mp add).1
    apply Finset.mem_filter.mpr
    refine ⟨?_,(d.allowEdge watched) ▸ dat.2.1,fun old=>dat.2.2.1 ((fit.history watched).mpr old),?_⟩
    · rcases d.enter watched add with jet|inside
      · exact Finset.mem_union_right _ jet
      · exact emitted ((flipInside fit e).mp inside)
    · rintro ⟨dg,cross⟩
      rcases d.shadow watched dg with track|wall
      · exact dat.2.2.2 ⟨dg,(fit.history track).mpr cross⟩
      · exact d.noWallCross watched add dg wall
  · intro freeB
    obtain ⟨raw,allowed,absent,openCell⟩:=Finset.mem_filter.mp freeB
    apply d.parentAccepts watched
    apply Finset.mem_filter.mpr
    refine ⟨?_,(d.allowEdge watched) ▸ allowed,fun old=>absent ((fit.history watched).mp old),?_⟩
    · rcases d.localize watched raw with jet|inside
      · exact d.emit watched jet
      · exact emitted ((flipInside fit e).mpr inside)
    · rintro ⟨dg,cross⟩
      rcases d.shadow watched dg with tr|wall
      · exact openCell ⟨dg,(fit.history tr).mp cross⟩
      · exact openCell ⟨dg,d.barriers wall⟩

/-- Local no-crossing follows on watched edges. No separate same-tick
crossing invariant of the child needs to be established. -/
theorem sameAdds {I T a b ta tb g l} (fit : Fits I T g l)
    (d : Evidence I T a b ta tb g l) {e : Edge} (watched : T e) :
    e∈accepted a ta g ↔ e∈accepted b tb l := by
  have real:=outerIffFree fit d watched
  constructor
  · intro add
    apply Finset.mem_filter.mpr
    refine ⟨real.mp add,?_⟩
    rintro ⟨dg,opp⟩
    rcases d.shadow watched dg with track|wall
    · have both := (outerIffFree fit d track).mpr opp
      exact (Finset.mem_filter.mp add).2 ⟨dg,(Finset.mem_filter.mp both).1⟩
    · exact (Finset.mem_filter.mp opp).2.2.1 (d.barriers wall)
  · intro add; exact real.mpr (Finset.mem_filter.mp add).1

private theorem AcceptedReplayFacts.vacantStar {I T a b ta tb g l} (fit : Fits I T g l)
    (d : Evidence I T a b ta tb g l) {p} (withinRegion : I p) (empty : p∉vertices g.edges) :
    neighbors (accepted a ta g) p=neighbors (accepted b tb l) p := by
  have absent : p∉vertices l.edges := fun h=>empty ((fit.seen withinRegion).mpr h)
  ext u
  constructor <;> intro h <;> obtain ⟨e,added,ends⟩:=(neighbor_iff _ _ _).mp h
  · have tracked := d.watchedOuter withinRegion empty added (ends.elim (fun l=>Or.inl l.1) (fun r=>Or.inr r.2))
    exact (neighbor_iff _ _ _).mpr ⟨e,(sameAdds fit d tracked).mp added,ends⟩
  · have tracked := d.watchedLocal withinRegion absent added (ends.elim (fun l=>Or.inl l.1) (fun r=>Or.inr r.2))
    exact (neighbor_iff _ _ _).mpr ⟨e,(sameAdds fit d tracked).mpr added,ends⟩

private theorem AcceptedReplayFacts.vertexUnion (A B : Finset Edge) (p : Point) :
    p∈vertices (A∪B) ↔ p∈vertices A ∨ p∈vertices B := by simp [vertices,Finset.union_biUnion]

theorem step {I T a b ta tb g l} (fit : Fits I T g l) (d : Evidence I T a b ta tb g l) :
    Fits I T (advance a ta g) (advance b tb l) := by
  constructor
  · intro e track
    change e∈g.edges∪accepted a ta g ↔ e∈l.edges∪accepted b tb l
    simp only [Finset.mem_union,fit.history track,sameAdds fit d track]
  · intro p inside
    change p∈vertices (g.edges∪accepted a ta g) ↔ p∈vertices (l.edges∪accepted b tb l)
    rw [vertexUnion,vertexUnion]
    by_cases old : p∈vertices g.edges
    · exact ⟨fun _=>Or.inl ((fit.seen inside).mp old),fun _=>Or.inl old⟩
    · have fresh : p∉vertices l.edges := fun h=>old ((fit.seen inside).mpr h)
      simp only [old,fresh,false_or,vertex_iff,vacantStar fit d inside old]
  · intro p u inside
    change (p,u)∈arrivals a g.edges _ ↔ (p,u)∈arrivals b l.edges _
    rw [memArrivals,memArrivals]
    by_cases old : p∈vertices g.edges
    · simp only [old,(fit.seen inside).mp old,not_true_eq_false,false_and]
    · rw [fit.seen inside,d.allow inside,vacantStar fit d inside old]

theorem runFits {I T} (a b : Script) (start : ℕ)
    (initial : Fits I T (run a start) (run b 0))
    (data : ∀ t, Evidence I T a b (start+t+1) (t+1) (run a (start+t)) (run b t)) :
    ∀ t, Fits I T (run a (start+t)) (run b t) := by
  intro t
  induction t with
  | zero => simpa using initial
  | succ t ih => exact step ih (data t)

end ToothpickGrowth.Room.Frozen.AcceptedReplay
end

section

namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
namespace MatchedReplayFacts
end MatchedReplayFacts
open MatchedReplayFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Two physical subsystems may each have a moving rim. A watched
accepted edge must either come from the common interior, or be offered
by the other system at the same relative clock. -/
structure Coupled (I : Point→Prop) (T : Edge→Prop) (a b : Script) (ta tb : ℕ) (g l : State) : Prop where
  allowed {p} : I p → a.allowed p=b.allowed p
  allowedEdge {e} : T e → a.allowsEdge e=b.allowsEdge e
  acceptsA {e} : T e → e∈free a ta g → e∈accepted a ta g
  acceptsB {e} : T e → e∈free b tb l → e∈accepted b tb l
  entryA {e} : T e → e∈accepted a ta g → e∈offers b tb l ∨ fromInside I g e
  entryB {e} : T e → e∈accepted b tb l → e∈offers a ta g ∨ fromInside I l e
  shadowA {e} : T e → e∈accepted a ta g → isDiag e=true → T (oppDiag e) ∨ oppDiag e∉l.edges
  shadowB {e} : T e → e∈accepted b tb l → isDiag e=true → T (oppDiag e) ∨ oppDiag e∉g.edges
  arrivalsA {p e} : I p → p∉vertices g.edges → e∈accepted a ta g → touches e p → T e
  arrivalsB {p e} : I p → p∉vertices l.edges → e∈accepted b tb l → touches e p → T e

private theorem MatchedReplayFacts.coupleOffers {I T g l} (fit : Fits I T g l) {a b : Script} {ta tb : ℕ}
    (d : Coupled I T a b ta tb g l) {e} (w : T e) :
    e∈accepted a ta g ↔ e∈accepted b tb l := by
  have add {s s' : Script} {n n' : ℕ} {z z' : State}
      (inside : ∀ p u,I p → (p,u)∈z.live → (p,u)∈z'.live)
      (input : e∈offers s' n' z' ∨ fromInside I z e)
      (edge : s.allowsEdge e=s'.allowsEdge e) (unseen : e∈z'.edges → e∈z.edges)
      (clearCell : isDiag e=true → oppDiag e∈z'.edges → oppDiag e∈z.edges)
      (ready : e∈free s' n' z' → e∈accepted s' n' z') (real : e∈accepted s n z) : e∈accepted s' n' z' := by
    obtain ⟨_,on,new,clear⟩:=Finset.mem_filter.mp (Finset.mem_filter.mp real).1
    apply ready;apply Finset.mem_filter.mpr
    refine ⟨?_,edge ▸ on,fun h=>new (unseen h),fun ⟨dia,block⟩=>clear ⟨dia,clearCell dia block⟩⟩
    rcases input with o|⟨p,u,ip,live,fan⟩
    · exact o
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),inside p u ip live,fan⟩)
  constructor
  · intro real
    apply add (fun _ _ ip h=>(fit.tips ip).mp h) (d.entryA w real) (d.allowedEdge w)
      (fit.history w).mpr _ (d.acceptsB w) real
    intro dia block
    rcases d.shadowA w real dia with track|clear
    · exact (fit.history track).mpr block
    · exact (clear block).elim
  · intro real
    apply add (fun _ _ ip h=>(fit.tips ip).mpr h) (d.entryB w real) (d.allowedEdge w).symm
      (fit.history w).mp _ (d.acceptsA w) real
    intro dia block
    rcases d.shadowB w real dia with track|clear
    · exact (fit.history track).mp block
    · exact (clear block).elim
private theorem MatchedReplayFacts.coupledStar {I T a b ta tb g l} (fit : Fits I T g l)
    (d : Coupled I T a b ta tb g l) {p} (withinRegion : I p) (empty : p∉vertices g.edges) :
    neighbors (accepted a ta g) p=neighbors (accepted b tb l) p := by
  have absent : p∉vertices l.edges := fun h=>empty ((fit.seen withinRegion).mpr h)
  ext u
  constructor <;> intro h <;> obtain ⟨e,added,ends⟩:=(neighbor_iff _ _ _).mp h
  · have tracked := d.arrivalsA withinRegion empty added (ends.elim (fun l=>Or.inl l.1) (fun r=>Or.inr r.2))
    exact (neighbor_iff _ _ _).mpr ⟨e,(coupleOffers fit d tracked).mp added,ends⟩
  · have tracked := d.arrivalsB withinRegion absent added (ends.elim (fun l=>Or.inl l.1) (fun r=>Or.inr r.2))
    exact (neighbor_iff _ _ _).mpr ⟨e,(coupleOffers fit d tracked).mpr added,ends⟩

private theorem MatchedReplayFacts.unionAt (A B : Finset Edge) (p : Point) :
    p∈vertices (A∪B) ↔ p∈vertices A ∨ p∈vertices B := by simp [vertices,Finset.union_biUnion]

theorem coupledStep {I T a b ta tb g l} (fit : Fits I T g l) (d : Coupled I T a b ta tb g l) :
    Fits I T (advance a ta g) (advance b tb l) := by
  constructor
  · intro e track
    change e∈g.edges∪accepted a ta g ↔ e∈l.edges∪accepted b tb l
    simp only [Finset.mem_union,fit.history track,coupleOffers fit d track]
  · intro p inside
    change p∈vertices (g.edges∪accepted a ta g) ↔ p∈vertices (l.edges∪accepted b tb l)
    rw [unionAt,unionAt]
    by_cases old : p∈vertices g.edges
    · exact ⟨fun _=>Or.inl ((fit.seen inside).mp old),fun _=>Or.inl old⟩
    · have fresh : p∉vertices l.edges := fun h=>old ((fit.seen inside).mpr h)
      simp only [old,fresh,false_or,vertex_iff,coupledStar fit d inside old]
  · intro p u inside
    change (p,u)∈arrivals a g.edges _ ↔ (p,u)∈arrivals b l.edges _
    rw [memArrivals,memArrivals]
    by_cases old : p∈vertices g.edges
    · simp only [old,(fit.seen inside).mp old,not_true_eq_false,false_and]
    · rw [fit.seen inside,d.allowed inside,coupledStar fit d inside old]

end ToothpickGrowth.Room.Frozen.AcceptedReplay
end

section
namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Frozen
/-- Whenever the shape of a chamber possible blocker is a frozen diagonal,
the corresponding edge really occurs in the canonical initial history. -/
theorem sideWallDiag {H : ℕ} {p q : Point} (h : sideDiagonal (2*H) p q) :
    mkEdge p q∈(Frozen.axial H).walls := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  rcases h with rear|roof
  · apply Finset.mem_union_left _
    rcases rear with ⟨xz,low,high,odd,Xz,ys⟩
    let i := (y/2).toNat
    have ic : (i:ℤ)=y/2 := Int.toNat_of_nonneg (by omega)
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases ys with l|r
    · left; congr 1 <;> apply Prod.ext <;> dsimp at * <;> omega
    · right; congr 1 <;> apply Prod.ext <;> dsimp at * <;> omega
  · apply Finset.mem_union_right _
    obtain ⟨lo,hi,step,even,l|u⟩ := roof
    all_goals
      let i := (x-1).toNat
      have ic : (i:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
    · left; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] at * <;> omega
    · right; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] at * <;> omega

theorem obWallDiag {H : ℕ} {p q : Point} (h : obDiagonal H p q) :
    mkEdge p q∈(oblique H).walls := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  apply Finset.mem_union_right _
  apply Finset.mem_biUnion.mpr
  rcases h with d|d
  · dsimp [roofDiagonal] at d
    exact ⟨x.toNat,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl (by
      congr 1 <;> apply Prod.ext <;> dsimp [obLip] <;> omega))⟩
  · dsimp [roofDiagonal,Prod.swap] at d
    exact ⟨y.toNat,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inr
      (Finset.mem_singleton.mpr (by congr 1 <;> apply Prod.ext <;> dsimp [obLip,Prod.swap] <;> omega)))⟩

end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace WallEvidenceFacts
end WallEvidenceFacts
open WallEvidenceFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Frozen
private theorem WallEvidenceFacts.eitherEndpoint {S : Finset Edge} {a b p : Point} (installed : mkEdge a b∈S)
    (endpt : p=a ∨ p=b) : p∈vertices S := by
  apply Finset.mem_biUnion.mpr
  refine ⟨_,installed,?_⟩
  rcases mk_cases a b with m|m <;> rw [m] <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem sideStaticSite {H : ℕ} (hp : 0<H) {p : Point} (on : sideVertex (2*H) p) :
    p∈vertices (Frozen.axial H).walls := by
  rcases p with ⟨x,y⟩
  rcases on with rear|roof
  · dsimp at rear
    let i := (min (y/2) ((H:ℤ)-1)).toNat
    have index : (i:ℤ)=min (y/2) ((H:ℤ)-1) := Int.toNat_of_nonneg (by omega)
    let j : ℤ := 2*(i:ℤ)+1
    have pair (b : ℤ) (h : b=j-1 ∨ b=j+1) : mkEdge (0,j) (1,b)∈(Frozen.axial H).walls := by
      apply Finset.mem_union_left _
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_range.mpr (by omega),by
        rcases h with rfl|rfl <;> simp [j]⟩
    by_cases odd : y%2=1
    · apply eitherEndpoint (pair (j-1) (Or.inl rfl)); left
      apply Prod.ext <;> dsimp [j] <;> omega
    · apply eitherEndpoint (pair y (by dsimp [j]; omega)); right
      apply Prod.ext <;> dsimp <;> omega
  · dsimp at roof
    let i := ((x-1).toNat)
    have ic : (i:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
    have hold (up : Bool) : sideLip H up i∈vertices (Frozen.axial H).walls := by
      let k := min i (2*H-1)
      have installed : mkEdge (sideLip H up k) (sideLip H up (k+1))∈(Frozen.axial H).walls := by
        apply Finset.mem_union_right _
        apply Finset.mem_biUnion.mpr
        refine ⟨k,Finset.mem_range.mpr (by dsimp [k]; omega),?_⟩
        cases up <;> simp
      apply eitherEndpoint installed
      by_cases top : i=2*H
      · right; congr 1; dsimp [k]; omega
      · left; congr 1; dsimp [k]; omega
    rcases roof.2.2 with low|hi
    · convert hold false using 1; apply Prod.ext <;> dsimp [sideLip] <;> omega
    · convert hold true using 1; apply Prod.ext <;> dsimp [sideLip] <;> omega

theorem obStaticSite {H : ℕ} (hp : 0<H) {p : Point} (on : obVertex H p) :
    p∈vertices (oblique H).walls := by
  rcases p with ⟨x,y⟩
  rcases on with rear|roof|roof
  · dsimp at rear
    let i := (min x ((H:ℤ)-1)).toNat
    have ic : (i:ℤ)=min x ((H:ℤ)-1) := Int.toNat_of_nonneg (by omega)
    let a : Point := (i,(H:ℤ)-1-i)
    have pair (b : Point) (h : b=(a.1+1,a.2) ∨ b=(a.1,a.2+1)) : mkEdge a b∈(oblique H).walls := by
      apply Finset.mem_union_left _
      apply Finset.mem_biUnion.mpr
      exact ⟨i,Finset.mem_range.mpr (by omega),by rcases h with rfl|rfl <;> simp [a]⟩
    by_cases last : x=H
    · apply eitherEndpoint (pair _ (Or.inl rfl)); right; apply Prod.ext <;> dsimp [a] <;> omega
    · apply eitherEndpoint (pair _ (Or.inr rfl))
      rcases rear.2.2 with old|new
      · left; apply Prod.ext <;> dsimp [a] <;> omega
      · right; apply Prod.ext <;> dsimp [a] <;> omega
  all_goals
    let i := (min x y).toNat
    have ic : (i:ℤ)=min x y := Int.toNat_of_nonneg (by dsimp [obRim,Prod.swap] at *; omega)
    let k := min i (2*H-1)
    have hold (swap : Bool) :
        (if swap then (obLip H i).swap else obLip H i)∈vertices (oblique H).walls := by
      let f : Point→Point := fun p => if swap then p.swap else p
      have installed : mkEdge (f (obLip H k)) (f (obLip H (k+1)))∈(oblique H).walls := by
        apply Finset.mem_union_right _
        apply Finset.mem_biUnion.mpr
        refine ⟨k,Finset.mem_range.mpr (by dsimp [k]; omega),?_⟩
        cases swap <;> simp [f]
      apply eitherEndpoint installed
      change f (obLip H i)=f (obLip H k) ∨ f (obLip H i)=f (obLip H (k+1))
      by_cases top : i=2*H
      · right; congr 2; dsimp [k]; omega
      · left; congr 2; dsimp [k,obRim,Prod.swap] at *; omega
    first
    | convert hold false using 1; apply Prod.ext <;> dsimp [obLip,obRim,Prod.swap] at * <;> omega
    | convert hold true using 1; apply Prod.ext <;> dsimp [obLip,obRim,Prod.swap] at * <;> omega

end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace AxialCageFacts
end AxialCageFacts
open AxialCageFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- Raw proposals from a fresh site have an arbitrary unit branch of
its true incoming direction. -/
private theorem AxialCageFacts.unitTurn {p u : Point} (adj : Adjacent p u) (neq : p≠u) {b}
    (turn : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    Adjacent p (p.1+b.1,p.2+b.2) ∧ p≠(p.1+b.1,p.2+b.2) := by
  have nz : p.1≠u.1 ∨ p.2≠u.2 := by
    by_contra! no;exact neq (Prod.ext no.1 no.2)
  rcases p with ⟨x,y⟩
  dsimp [Adjacent] at adj ⊢
  dsimp [branchDirs] at turn
  split at turn <;> (try split at turn)
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at turn
    rcases turn with rfl|rfl <;> simp only [Prod.mk.injEq] <;> dsimp at * <;> omega

private theorem AxialCageFacts.wallIncluded (s : Script) (n : ℕ) : s.walls⊆(run s n).edges := by
  induction n with
  | zero=>exact fun _ h=>h
  | succ n ih=>exact ih.trans Finset.subset_union_left

private theorem AxialCageFacts.oldPt {h : ℕ} {M : Point→Bool} {t : ℕ} {p u}
    (hot : (p,u)∈(run (withCuts (axial h).walls (axialJets h) M) t).live) :
    p∈vertices (run (withCuts (axial h).walls (axialJets h) M) t).edges := by
  cases t with
  | zero=>simp [run,initial,withCuts] at hot
  | succ _ =>
    obtain ⟨e,a,pair⟩:=(neighbor_iff _ _ _).mp (memArrivals.mp hot).2.2.2
    apply Finset.mem_biUnion.mpr;refine ⟨e,Finset.mem_union_right _ a,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton];tauto

private theorem AxialCageFacts.jetData {h t : ℕ} {p q : Point} (hit : (p,q)∈axialJets h t) :
    sideVertex (2*h) p ∧ sideInside (2*h) q ∧ Adjacent p q ∧ p≠q := by
  unfold axialJets at hit
  split at hit
  next cond =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideInside,sideVertex,Adjacent] <;> simp only [Prod.mk.injEq] <;> omega
  next=>simp at hit

/-- Every local fresh record of a canonical straight-backed axial room
lies strictly inside its fixed boundary, for arbitrary source/point
mask. This discharges the localization side of accepted-edge replay. -/
theorem capturedAxial (h : ℕ) (hp : 0<h) (M : Point→Bool) (t : ℕ) :
    ∀ p u, (p,u)∈(run (withCuts (axial h).walls (axialJets h) M) t).live →
      sideInside (2*h) p ∧ M p=true ∧ Adjacent p u ∧ p≠u := by
  let sc:=withCuts (axial h).walls (axialJets h) M
  induction t with
  | zero=>simp [run,initial,withCuts]
  | succ t ih=>
    intro p u hot
    obtain ⟨new,allowed,_,neigh⟩:=memArrivals.mp hot
    obtain ⟨e,added,ends⟩:=(neighbor_iff _ _ _).mp neigh
    have walls := wallIncluded sc t
    have old (p : Point) (rim : sideVertex (2*h) p) : p∈vertices (run sc t).edges := by
      obtain ⟨e,mem,site⟩:=Finset.mem_biUnion.mp (sideStaticSite hp rim)
      exact Finset.mem_biUnion.mpr ⟨e,walls mem,site⟩
    have endpoints {a b : Point} (eq : mkEdge a b=e) (older : a∈vertices (run sc t).edges) :
        a=u ∧ b=p := by
      rcases mk_cases a b with m|m <;> rw [m] at eq <;> subst e <;> dsimp at ends <;>
        rcases ends with ⟨f,g⟩|⟨f,g⟩ <;> first | exact ⟨f,g⟩ | exact ⟨g,f⟩ |
          subst p;exact (new older).elim
    have freeE:=Finset.mem_filter.mp (Finset.mem_filter.mp added).1
    rcases Finset.mem_union.mp freeE.1 with branch|nozzle
    · obtain ⟨⟨a,v⟩,lit,hit⟩:=Finset.mem_biUnion.mp branch
      obtain ⟨b,dir,eq⟩:=Finset.mem_image.mp hit
      obtain ⟨inner,_,same,nz⟩:=ih a v lit
      obtain ⟨step,moved⟩:=unitTurn same nz (List.mem_toFinset.mp dir)
      obtain ⟨rfl,whereAt⟩:=endpoints eq (oldPt lit)
      rw [whereAt] at step moved
      have adj : Adjacent p a := by dsimp [Adjacent] at step ⊢;omega
      refine ⟨?_,allowed,adj,moved.symm⟩
      by_contra out
      rcases sideBarrier (M:=2*(h:ℤ)) (by omega) inner out adj with rim|⟨xx,yy,cross⟩
      · exact new (old p rim)
      · have re : mkEdge a p=e := whereAt ▸ eq
        have dg : isDiag e=true := by rw [←re,diag_mk];simp [Ne.symm xx,Ne.symm yy]
        apply freeE.2.2.2
        refine ⟨dg,walls ?_⟩
        rw [←re,opp_mk]
        rcases cross with a|b
        · rw [mk_swap];exact sideWallDiag a
        · exact sideWallDiag b
    · obtain ⟨⟨a,b⟩,sel,eq⟩:=Finset.mem_image.mp nozzle
      obtain ⟨jet,_⟩:=Finset.mem_filter.mp sel
      obtain ⟨rim,inner,near,diff⟩:=jetData jet
      obtain ⟨rfl,rfl⟩:=endpoints eq (old a rim)
      exact ⟨inner,allowed,by dsimp [Adjacent] at near ⊢;omega,diff.symm⟩

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def Direct (I admitted : Point → Prop) (e : Edge) : Prop :=
  admitted e.1 ∧ admitted e.2 ∧ (I e.1 ∨ I e.2)

/-- Both ends of a potentially watched arrival are permitted. The only
additional edges are opposing diagonals of such arrivals. -/
def Watch (I admitted : Point → Prop) (walls : Finset Edge) (e : Edge) : Prop :=
  mkEdge e.1 e.2=e ∧ e∉walls ∧
    (Direct I admitted e ∨ isDiag e=true ∧ Direct I admitted (oppDiag e))

theorem watchShadow {I admitted W e} (h : Watch I admitted W e) (dg : isDiag e=true) :
    Watch I admitted W (oppDiag e) ∨ oppDiag e∈W := by
  by_cases fixed : oppDiag e∈W
  · exact Or.inr fixed
  left
  have canon : mkEdge (oppDiag e).1 (oppDiag e).2=oppDiag e := canon_mk _ _
  refine ⟨canon,fixed,?_⟩
  rcases h.2.2 with direct|mirror
  · right; refine ⟨opposite_is_diagonal dg,?_⟩
    have inv : oppDiag (oppDiag e)=e := by
      calc
        oppDiag (oppDiag e)=oppDiag (oppDiag (mkEdge e.1 e.2)) := congrArg (fun f=>oppDiag (oppDiag f)) h.1.symm
        _ = mkEdge e.1 e.2 := by rw [opp_mk,opp_mk]
        _ = e := h.1
    rwa [inv]
  · exact Or.inl mirror.2

theorem watchArrival {I admitted W e p} (inside : I p)
    (whereAt : touches e p) (canon : mkEdge e.1 e.2=e) (off : e∉W)
    (allowed : admitted e.1 ∧ admitted e.2) : Watch I admitted W e := by
  refine ⟨canon,off,Or.inl ⟨allowed.1,allowed.2,?_⟩⟩
  rcases whereAt with e|e
  · exact Or.inl (e ▸ inside)
  · exact Or.inr (e ▸ inside)
end ToothpickGrowth.Room.Frozen.AcceptedReplay
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace AxialEmitterFacts
end AxialEmitterFacts
open AxialEmitterFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

private theorem AxialEmitterFacts.oldSource {h t : ℕ} {M : Point→Bool} {a u}
    (hot : (a,u)∈(run (withCuts (axial h).walls (axialJets h) M) t).live) :
    a∈vertices (run (withCuts (axial h).walls (axialJets h) M) t).edges := by
  cases t with
  | zero => simp [run,initial,withCuts] at hot
  | succ t =>
    obtain ⟨e,hit,either⟩:=(neighbor_iff _ _ _).mp (memArrivals.mp hot).2.2.2
    apply Finset.mem_biUnion.mpr;refine ⟨_,Finset.mem_union_right _ hit,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton];tauto

theorem axialEmitter {h t : ℕ} (M : Point→Bool) (hp : 0<h) {e}
    (add : e∈accepted (withCuts (axial h).walls (axialJets h) M) (t+1) (run (withCuts (axial h).walls (axialJets h) M) t)) :
    ∃ p q, mkEdge p q=e ∧ p∈vertices (run (withCuts (axial h).walls (axialJets h) M) t).edges ∧ M p=true := by
  let sc:=withCuts (axial h).walls (axialJets h) M
  have walls (n : ℕ) : sc.walls⊆(run sc n).edges := by
    induction n with
    | zero=>exact fun _ h=>h
    | succ _ ih=>exact ih.trans Finset.subset_union_left
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with branch|jet
  · obtain ⟨⟨p,u⟩,live,u0⟩:=Finset.mem_biUnion.mp branch
    obtain ⟨b,dir,eq⟩:=Finset.mem_image.mp u0
    exact ⟨p,_,eq,oldSource live,(capturedAxial h hp M t p u live).2.1⟩
  · obtain ⟨⟨p,q⟩,valid,eq⟩:=Finset.mem_image.mp jet
    obtain ⟨atJ,allowed⟩:=Finset.mem_filter.mp valid
    have rim : sideVertex (2*h) p := by
      unfold axialJets at atJ
      split at atJ
      next clock =>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at atJ
        rcases atJ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideVertex] <;>omega
      next => simp at atJ
    obtain ⟨e,wall,site⟩:=Finset.mem_biUnion.mp (sideStaticSite hp rim)
    exact ⟨p,q,eq,Finset.mem_biUnion.mpr ⟨e,walls t wall,site⟩,allowed⟩

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def obTangent (H : ℤ) (a b : Point) : Prop :=
  b.1=a.1+1 ∧ b.2=a.2-1 ∧
    ((0≤a.1 ∧ 0<a.2 ∧ a.1+a.2=H) ∨
    ((a.1=2*H-2 ∨ a.1=2*H-1) ∧ a.2=a.1+1))

/-- Apart from actual roof diagonals, a crossing can hide from the
interior incident stars only on the two end caps of an oblique chamber. -/
theorem obOtherCorners {H : ℤ} {p q : Point} (size : 2≤H) (inside : obInside H q)
    (adj : Adjacent p q) (xx : p.1≠q.1) (yy : p.2≠q.2) :
    let a : Point := (p.1,q.2)
    let b : Point := (q.1,p.2)
    obInside H a ∨ obInside H b ∨ obDiagonal H a b ∨ obDiagonal H b a ∨
      obTangent H a b ∨ obTangent H b a := by
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  dsimp only
  by_cases first : obInside H (x,Y)
  · exact Or.inl first
  right
  by_cases second : obInside H (X,y)
  · exact Or.inl second
  right
  dsimp [obInside,Adjacent] at inside first second adj
  change x≠X at xx; change y≠Y at yy
  rcases lt_or_gt_of_ne xx with dx|dx <;> rcases lt_or_gt_of_ne yy with dy|dy
  · right; right; left; dsimp [obTangent]; omega
  · left; dsimp [obDiagonal,roofDiagonal,Prod.swap]; omega
  · right; left; dsimp [obDiagonal,roofDiagonal,Prod.swap]; omega
  · right; right; right; dsimp [obTangent]; omega
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueVerticesNowFacts
end ObliqueVerticesNowFacts
open ObliqueVerticesNowFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (axialWave forcedPascal)
open ToothpickGrowth.Room.Primary

private theorem ObliqueVerticesNowFacts.endpoint {E : Finset Edge} {p q : Point} (edge : mkEdge p q∈E) : q∈vertices E := by
  apply Finset.mem_biUnion.mpr;refine ⟨_,edge,?_⟩
  rcases mk_cases p q with e|e <;> rw [e] <;> simp

/-- A visible, lit Pascal column entry is physically occupied on time.
At the deleted extremity the original frozen roof itself is the witness. -/
theorem occupiedBit {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (pos : 1≤t) (stop : t≤2*H)
    (y : ℤ) (high : (t:ℤ)<y) (cap : A ((t:ℤ)+y)=true) (lit : pascal ((t-1)/2) (y-H-1)≠0) :
    ((t:ℤ),y)∈vertices (run (limited H rear A) t).edges := by
  let s:=(t-1)/2
  by_cases top : y-H=(s:ℤ)+1
  · have which : obLip H t=((t:ℤ),y) := Prod.ext rfl (by dsimp [obLip,s] at *;omega)
    have prior : t-1+1=t := by omega
    have wall : mkEdge (obLip H (t-1)) (obLip H t)∈obRoofs H := by
      apply Finset.mem_biUnion.mpr;refine ⟨t-1,Finset.mem_range.mpr (by omega),?_⟩
      rw [prior];simp
    have use := (runInvariant (limitedFamily H rear A) t).walls (Finset.mem_union_right rear wall)
    rw [←which];exact endpoint use
  · have wave : axialWave s (y-H)≠0 := by rw [forcedPascal,if_neg top,add_zero];exact lit
    obtain ⟨u,pair⟩:=(physicalFace H rear A down back pos stop y high).mpr ⟨cap,wave⟩
    exact ((runInvariant (limitedFamily H rear A) t).active _ _ pair).reached
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- Every physical scheduled oblique nozzle is an old roof vertex,
including the last jet between mirror-related sites. -/
theorem nozzleOld {H t : ℕ} {p q : Point} (jet : (p,q)∈obJets H (t+1)) :
    p∈vertices (obRoofs H) := by
  by_cases clock : 3≤t+1 ∧ t+1≤2*H ∧ (t+1)%2=1
  · rw [obJets,if_pos clock,Nat.add_sub_cancel] at jet
    let a:=obLip H t
    let b:=obLip H (t+1)
    have first : mkEdge a b∈obRoofs H := Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (by omega),by simp [a,b]⟩
    have other : mkEdge a.swap b.swap∈obRoofs H := Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (by omega),by simp [a,b]⟩
    have endpt {v w : Point} (edge : mkEdge v w∈obRoofs H) : v∈vertices (obRoofs H) := by
      apply Finset.mem_biUnion.mpr;refine ⟨_,edge,?_⟩
      rcases mk_cases v w with h|h <;> rw [h] <;> simp
    rcases Finset.mem_insert.mp jet with j|j
    · have h : p=a := congrArg Prod.fst j
      rw [h];exact endpt first
    · have h : p=a.swap := congrArg Prod.fst (Finset.mem_singleton.mp j)
      rw [h];exact endpt other
  · rw [obJets,if_neg clock] at jet;exact (Finset.notMem_empty _ jet).elim

/-- Mark the actual oriented emitter of an accepted edge. Even when
the undirected edge has an inadmissible far endpoint the emitting
endpoint passes the original sum rule and was previously occupied. -/
theorem actualOrigin {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool) {e}
    (add : e∈accepted (limited H rear A) (t+1) (run (limited H rear A) t)) :
    ∃ p q, mkEdge p q=e ∧ p∈vertices (run (limited H rear A) t).edges ∧ A (p.1+p.2)=true ∧
      ((p,q)∈obJets H (t+1) ∨ ∃ u, (p,u)∈(run (limited H rear A) t).live ∧
        (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) := by
  let sc:=limited H rear A
  have fam:=limitedFamily H rear A
  have inv:=runInvariant fam t
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with local'|noz
  · obtain ⟨⟨p,u⟩,mem,hit⟩:=Finset.mem_biUnion.mp local'
    obtain ⟨b,bran,eq⟩:=Finset.mem_image.mp hit
    let q:Point:=(p.1+b.1,p.2+b.2)
    have can : A (p.1+p.2)=true := by
      cases t with
      | zero => simp [run,initial,fam.blank] at mem
      | succ _ => exact (memArrivals.mp mem).2.1
    refine ⟨p,q,eq,(inv.active _ _ mem).reached,can,Or.inr ⟨u,mem,?_⟩⟩
    simpa [q] using List.mem_toFinset.mp bran
  · obtain ⟨⟨p,q⟩,filtered,eq⟩:=Finset.mem_image.mp noz
    obtain ⟨jet,ok⟩:=Finset.mem_filter.mp filtered
    obtain ⟨e,wall,site⟩:=Finset.mem_biUnion.mp (nozzleOld jet)
    exact ⟨p,q,eq,Finset.mem_biUnion.mpr ⟨e,inv.walls (Finset.mem_union_right rear wall),site⟩,ok,Or.inl jet⟩

theorem sourceOfFresh {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool) {p u}
    (live : (p,u)∈(run (limited H rear A) (t+1)).live) :
    A (u.1+u.2)=true ∧
      ((u,p)∈obJets H (t+1) ∨ ∃ v, (u,v)∈(run (limited H rear A) t).live ∧
        (p.1-u.1,p.2-u.2)∈branchDirs (u.1-v.1,u.2-v.2)) := by
  obtain ⟨new,_,_,neigh⟩:=memArrivals.mp live
  obtain ⟨e,add,ends⟩:=(neighbor_iff _ _ _).mp neigh
  obtain ⟨a,b,mk,old,withinRegion,source⟩:=actualOrigin rear A add
  have id : a=u ∧ b=p ∨ a=p ∧ b=u := by
    rcases mk_cases a b with eq|eq <;> rw [eq] at mk <;> subst e <;> dsimp at ends <;> tauto
  rcases id with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨withinRegion,source⟩
  · exact (new old).elim

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueExteriorFacts
end ObliqueExteriorFacts
open ObliqueExteriorFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (fromRoom)

private theorem ObliqueExteriorFacts.extremal (s : ℕ) : pascal s (-(s:ℤ))≠0 := by
  induction s with
  | zero => decide
  | succ s ih =>
    change pascal s (-((s+1:ℕ):ℤ)-1)+pascal s (-((s+1:ℕ):ℤ)+1)≠0
    push_cast
    rw [show -((s:ℤ)+1)+1= -(s:ℤ) by ring]
    have range : ∀ n : ℕ, ∀ z : ℤ, z < -(n:ℤ) → pascal n z=0 := by
      intro n;induction n with
      | zero => intro z h;change (if z=0 then (1:ZMod 2) else 0)=0;exact if_neg (by omega)
      | succ n hn => intro z h;change pascal n (z-1)+pascal n (z+1)=0;rw [hn _ (by omega),hn _ (by omega),add_zero]
    rw [range _ _ (by omega),zero_add]
    exact ih

/-- Every prescribed axial exterior source (2r+1,r) in the oblique
chart really is a downward-facing front receipt. The mirror cuts the
source exactly at 3r=H and the physical sum mask applies separately. -/
theorem exteriorRecord {H r : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (pos : 1≤r) (time : 2*r+1≤2*H)
    (ramp : 3*r<H) (cap : A ((H:ℤ)+r+2)=true) :
    let y:=(H:ℤ)+1-r
    (((((2*r:ℕ):ℤ)+1,y),(((2*r:ℕ):ℤ),y+1)):Point×Point)∈
      (run (limited H rear A) (2*r+1)).live := by
  let y:=(H:ℤ)+1-r
  have high : 2*(r:ℤ)+1<y := by dsimp [y];omega
  apply (physicalRecord rear A down back pos time y (y+1) high (Or.inr rfl)).mpr
  rw [show 2*(r:ℤ)+1+y=(H:ℤ)+r+2 by dsimp [y];ring,
    show y-(H:ℤ)-1= -(r:ℤ) by dsimp [y];ring,
    show y+1-H-1= -((r-1:ℕ):ℤ) by dsimp [y];omega]
  exact ⟨cap,by omega,extremal _,extremal _⟩
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (fromRoom)

def inWing (p : Point) : Prop := p.1≤2*p.2
def onLip (p : Point) : Prop := p.2=(p.1-1)/2
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWingRimFacts
end ObliqueWingRimFacts
open ObliqueWingRimFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (fromRoom)
private theorem ObliqueWingRimFacts.westBit (s : ℕ) : pascal s (-(s:ℤ))≠0 := by
  have outside : ∀ n : ℕ, ∀ i : ℤ, i< -(n:ℤ) → pascal n i=0 := by
    intro n;induction n with
    | zero => intro i h;change (if i=0 then (1:ZMod 2) else 0)=0;exact if_neg (by omega)
    | succ n ih=>intro i h;change pascal n (i-1)+pascal n (i+1)=0;rw [ih _ (by omega),ih _ (by omega),add_zero]
  induction s with
  | zero=>decide
  | succ s ih=>
    change pascal s (-((s+1:ℕ):ℤ)-1)+pascal s (-((s+1:ℕ):ℤ)+1)≠0
    rw [outside _ _ (by omega),zero_add,show -((s+1:ℕ):ℤ)+1= -(s:ℤ) by omega];exact ih

theorem lipMarked {H : ℕ} (rear : Finset Edge) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (p : Point) (lip : onLip p)
    (pos : 1≤p.1) (endT : p.1≤2*(H:ℤ)) (allowed : Visible A (fromRoom H p)) :
    fromRoom H p∈vertices (run (limited H rear A) p.1.toNat).edges := by
  let t:=p.1.toNat
  have tm : (t:ℤ)=p.1 := Int.toNat_of_nonneg (by omega)
  have w : (fromRoom H p).2-H-1= -(((t-1)/2:ℕ):ℤ) := by dsimp [fromRoom,onLip] at *;omega
  have got:=occupiedBit rear A down back (t:=t) (by omega) (by omega) (fromRoom H p).2 (tm ▸ allowed.1)
    (tm ▸ allowed.2) (w ▸ westBit _)
  rwa [tm] at got
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.Room.Oblique (fromRoom)

/-- A static cage for a prescribed family of oblique jets. Its wall
condition only concerns raw unit steps which cross out of the cage. -/
theorem capturedCage {H : ℕ} (rear : Finset Edge) (A : ℤ→Bool) (I : Point→Prop)
    (jetEnd : ∀ {t u p}, (u,p)∈obJets H t → I p ∨ p∈vertices (rear∪obRoofs H))
    (fence : ∀ {u p}, I u → ¬I p → Adjacent p u → p∈vertices (rear∪obRoofs H) ∨
        (isDiag (mkEdge p u)=true ∧ oppDiag (mkEdge p u)∈rear∪obRoofs H))
    (t : ℕ) : ∀ p u, (p,u)∈(run (limited H rear A) t).live → I p := by
  let fam:=limitedFamily H rear A
  induction t with
  | zero=>simp [run,initial,limited,withCuts]
  | succ t ih=>
    intro p u l
    by_contra outside
    have prev:=runInvariant fam t
    obtain ⟨fresh,_,_,nb⟩:=memArrivals.mp l
    have unmarked (s : p∈vertices (rear∪obRoofs H)) : False := by
      obtain ⟨e,w,h⟩:=Finset.mem_biUnion.mp s
      exact fresh (Finset.mem_biUnion.mpr ⟨e,prev.walls w,h⟩)
    rcases (sourceOfFresh rear A l).2 with j|⟨v,lit,_⟩
    · exact unmarked ((jetEnd j).resolve_left outside)
    · obtain rim|⟨dg,shadow⟩:=fence (ih _ _ lit) outside (((runInvariant fam (t+1)).active _ _ l).timed.1)
      · exact unmarked rim
      · have canonical : ∀ e∈accepted (limited H rear A) (t+1) (run (limited H rear A) t), mkEdge e.1 e.2=e := by
          intro e ad;obtain ⟨a,b,rfl,_⟩:=acceptedSource fam prev ad;exact canon_mk a b
        have ad:=(neighbor_mk canonical _ _).mp nb
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ad).1).2.2.2 ⟨dg,prev.walls shadow⟩

/-- The ordinary oblique room contains every living directed record,
for all clocks and all longitudinal clipping functions. -/
theorem nativeEnclosure {H : ℕ} (hp : 0<H) (A : ℤ→Bool) (t : ℕ) :
    ∀ p u, (p,u)∈(run (limited H (obRear H) A) t).live → obInside H p := by
  apply capturedCage
  · intro n u p j
    unfold obJets at j
    split at j
    next cond =>
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at j
      have dest : obInside H p ∨ obVertex H p := by
        rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,obInside,obVertex,obRim,Prod.swap] <;> omega
      exact dest.imp_right (obStaticSite hp)
    next => simp at j
  · intro u p inn out adj
    rcases obBarrier (by omega) inn out adj with side|⟨xx,yy,cross⟩
    · exact Or.inl (obStaticSite hp side)
    · right;constructor
      · simp [diag_mk,xx,yy]
      · rw [opp_mk];rcases cross with l|r
        · exact obWallDiag l
        · rw [mk_swap];exact obWallDiag r
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace HiddenRoofFacts
end HiddenRoofFacts
open HiddenRoofFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def upperRoof (H : ℕ) : Finset Edge :=
  (Finset.range (2*H)).image (fun i=>mkEdge (sideLip H true i) (sideLip H true (i+1)))

theorem roofUnion (h : ℕ) : (axial h).walls=(oneSide h 0).walls∪upperRoof h := by
  ext e
  change e∈axialRear h∪axialRoofs h ↔ e∈(axialRear h∪oneRoof h)∪upperRoof h
  simp only [axialRoofs,oneRoof,upperRoof,Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_image]
  constructor
  · rintro (b|⟨i,r,eq|eq⟩)
    · exact Or.inl (Or.inl b)
    · exact Or.inl (Or.inr ⟨i,r,eq.symm⟩)
    · exact Or.inr ⟨i,r,eq.symm⟩
  · rintro ((b|⟨i,r,eq⟩)|⟨i,r,eq⟩)
    · exact Or.inl b
    · exact Or.inr ⟨i,r,Or.inl eq.symm⟩
    · exact Or.inr ⟨i,r,Or.inr eq.symm⟩

private theorem HiddenRoofFacts.high {h : ℕ} {e : Edge} (w : e∈upperRoof h) :
    2*(h:ℤ)<e.1.1+e.1.2 ∧ 2*(h:ℤ)<e.2.1+e.2.2 := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp w
  rcases mk_cases (sideLip h true i) (sideLip h true (i+1)) with eq|eq <;> rw [eq] <;> dsimp [sideLip] <;> omega

private theorem HiddenRoofFacts.smallOffer {h t : ℕ} {c : ℤ} {e : Edge}
    (raw : e∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    e.1.1+e.1.2≤c+1 ∧ e.2.1+e.2.2≤c+1 ∧
       e.1.1+e.2.2≤c ∧ e.2.1+e.1.2≤c := by
  rcases Finset.mem_union.mp raw with src|jet
  · obtain ⟨⟨p,u⟩,lit,branch⟩:=Finset.mem_biUnion.mp src
    obtain ⟨b,dir,rfl⟩:=Finset.mem_image.mp branch
    have base:=liveInsideCap lit
    have hd:=nextDirection (allTips _ _ _ _ _ lit).2 (List.mem_toFinset.mp dir)
    dsimp only at *
    rcases mk_cases p (p.1+b.1,p.2+b.2) with ord|ord <;> rw [ord] <;> dsimp
    all_goals unfold heading at hd;split at hd <;> omega
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet;split at jet
    · obtain rfl:=Finset.mem_singleton.mp jet
      rcases mk_cases (((t+1:ℕ):ℤ)-1,((t+1:ℕ):ℤ)/2-1) (((t+1:ℕ):ℤ)-1,((t+1:ℕ):ℤ)/2) with ord|ord <;> rw [ord] <;> dsimp <;> omega
    · simp at jet

theorem oneSideWithRoof (h : ℕ) (c : ℤ) (trim : c≤2*(h:ℤ)-1) (t : ℕ) :
    let a:=oneSide h c
    let b:=withCuts (axial h).walls (axialJets h) (insideCap c)
    (run b t).edges=(run a t).edges∪upperRoof h ∧ (run b t).live=(run a t).live := by
  let a:=oneSide h c;let b:=withCuts (axial h).walls (axialJets h) (insideCap c)
  have jets (n : ℕ) : b.jetsAt n=a.jetsAt n := by
    change unoriented ((axialJets h n).filter _)=oneJet h n c
    unfold axialJets oneJet; by_cases time : 4≤n ∧ n≤2*h ∧ n%2=0
    · rw [if_pos time]
      have far : ¬((n:ℤ)-1+(2*(h:ℤ)-((n:ℤ)/2-1))<c) := by omega
      by_cases near : (n:ℤ)-1+((n:ℤ)/2-1)<c
      all_goals simp [unoriented,insideCap,Finset.filter_insert,Finset.filter_singleton,near,far,time.1,time.2.1,time.2.2]
    · rw [if_neg time,if_neg (by omega)];simp [unoriented]
  change (run b t).edges=(run a t).edges∪upperRoof h ∧ (run b t).live=(run a t).live
  induction t with
  | zero=>exact ⟨roofUnion h,rfl⟩
  | succ t ih=>
    have raw : offers b (t+1) (run b t)=offers a (t+1) (run a t) := by unfold offers;rw [ih.2,jets]
    have fr : free b (t+1) (run b t)=free a (t+1) (run a t) := by
      ext e;unfold free;rw [Finset.mem_filter,Finset.mem_filter,raw,ih.1]
      by_cases offer : e∈offers a (t+1) (run a t)
      · have shape:=smallOffer offer
        have off : e∉upperRoof h := by intro atW;have hi:=high atW;omega
        have opp : oppDiag e∉upperRoof h := by
          intro atW;have hi:=high atW
          unfold oppDiag at hi
          rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with eq|eq <;> rw [eq] at hi <;> dsimp at hi <;> omega
        simp [off,opp,a,b,oneSide,withCuts]
      · simp [offer]
    have adds : accepted b (t+1) (run b t)=accepted a (t+1) (run a t) := by unfold accepted;rw [fr]
    constructor
    · change (run b t).edges∪_=((run a t).edges∪_)∪_
      rw [adds,ih.1,Finset.union_right_comm]
    · ext r;obtain ⟨p,u⟩:=r
      change (_,_)∈arrivals b (run b t).edges _ ↔ (p,u)∈arrivals a (run a t).edges _
      rw [memArrivals,memArrivals,adds,ih.1]
      have va : b.allowed p=a.allowed p := rfl
      rw [va]
      by_cases gate : a.allowed p=true
      · have keep : p.1+p.2<c := of_decide_eq_true gate
        have below : p∉vertices (upperRoof h) := by
          intro present;obtain ⟨e,atW,ep⟩:=Finset.mem_biUnion.mp present
          have hi:=high atW
          simp only [Finset.mem_insert,Finset.mem_singleton] at ep;rcases ep with rfl|rfl <;>omega
        simp [vertices,Finset.union_biUnion] at below ⊢;tauto
      · simp [gate]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace UpperHalfFacts
end UpperHalfFacts
open UpperHalfFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def RelEdges (H : ℤ) (A B : Finset Edge) : Prop := ∀e,refl H e∈A ↔ e∈B
def RelLive (H : ℤ) (A B : Finset (Point×Point)) : Prop :=
  ∀p u,(point H p,point H u)∈A ↔ (p,u)∈B

private theorem UpperHalfFacts.crossStar {H : ℤ} {A B : Finset Edge} (edges : RelEdges H A B) {p q : Point} :
    point H q∈neighbors A (point H p) ↔ q∈neighbors B p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨f,hit,ends⟩;exact ⟨refl H f,(edges _).mp (by simpa using hit),(incident (H:=H)).mp (by simpa using ends)⟩
  · rintro ⟨e,hit,ends⟩;exact ⟨refl H e,(edges _).mpr hit,incident.mpr ends⟩

private theorem UpperHalfFacts.crossSites {H : ℤ} {A B : Finset Edge} (edges : RelEdges H A B) {p : Point} :
    point H p∈vertices A ↔ p∈vertices B := by
  rw [vertex_iff,vertex_iff]
  exact ⟨fun ⟨u,m⟩=>⟨point H u,(crossStar edges).mp (by simpa using m)⟩,
    fun ⟨u,m⟩=>⟨point H u,(crossStar edges).mpr m⟩⟩

private theorem UpperHalfFacts.crossDegree {H : ℤ} {A B : Finset Edge} (edges : RelEdges H A B) (p : Point) :
    (neighbors A (point H p)).card=(neighbors B p).card := by
  have eq : neighbors A (point H p)=(neighbors B p).image (point H) := by
    ext u
    obtain ⟨v,rfl⟩ : ∃v,point H v=u := ⟨point H u,point2 _ _⟩
    simpa [Finset.mem_image] using (crossStar (p:=p) (q:=v) edges)
  rw [eq,Finset.card_image_of_injective];exact fun _ _ h=>pointInj.mp h

private theorem UpperHalfFacts.crossRaw {H : ℤ} {a b : Script} {z w : State} {t : ℕ}
    (jets : RelEdges H (a.jetsAt t) (b.jetsAt t)) (records : RelLive H z.live w.live) :
    RelEdges H (offers a t z) (offers b t w) := by
  intro e
  constructor
  · intro raw
    rcases Finset.mem_union.mp raw with parent|jet
    · obtain ⟨⟨p,u⟩,m,br⟩:=Finset.mem_biUnion.mp parent
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(point H p,point H u),(records _ _).mp (by simpa using m),by simpa using branchForward H br⟩)
    · exact Finset.mem_union_right _ ((jets _).mp jet)
  · intro raw
    rcases Finset.mem_union.mp raw with parent|jet
    · obtain ⟨⟨p,u⟩,m,br⟩:=Finset.mem_biUnion.mp parent
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(point H p,point H u),(records _ _).mpr m,branchForward H br⟩)
    · exact Finset.mem_union_right _ ((jets _).mpr jet)

theorem crossRun (H : ℤ) (a b : Script) (walls : RelEdges H a.walls b.walls)
    (jets : ∀t,RelEdges H (a.jetsAt t) (b.jetsAt t)) (seeds : RelLive H a.seeds b.seeds)
    (allow : ∀p,a.allowed (point H p)=b.allowed p) (can : ∀e,a.allowsEdge (refl H e)=b.allowsEdge e)
    (t : ℕ) : RelEdges H (run a t).edges (run b t).edges ∧ RelLive H (run a t).live (run b t).live := by
  induction t with
  | zero=>exact ⟨walls,seeds⟩
  | succ t ih=>
    have raw:=crossRaw (jets (t+1)) ih.2
    have fr : RelEdges H (free a (t+1) (run a t)) (free b (t+1) (run b t)) := by
      intro e;unfold free
      rw [Finset.mem_filter,Finset.mem_filter,raw,can,ih.1,reflDiag,←reflOpp,ih.1]
    have ad : RelEdges H (accepted a (t+1) (run a t)) (accepted b (t+1) (run b t)) := by
      intro e;unfold accepted;rw [Finset.mem_filter,Finset.mem_filter,fr,reflDiag,←reflOpp,fr]
    constructor
    · intro e;change _∈(run a t).edges∪_ ↔ _∈(run b t).edges∪_
      rw [Finset.mem_union,Finset.mem_union,ih.1,ad]
    · intro p u;change (_,_)∈arrivals a (run a t).edges _ ↔ (p,u)∈arrivals b (run b t).edges _
      rw [memArrivals,memArrivals,crossSites ih.1,allow,crossDegree ad,crossStar ad]
end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.AxialMidpoint

/-- On the grid of coarse Pascal blocks, an origin strictly before a
dyadic row leaves a full local half-width before that row. -/
theorem dyadicGap {j k U V : ℕ} (gridU : 2*2^j∣U) (gridV : 2*2^j∣V)
    (sooner : U+V+2^j<2^k) : U+V+2*2^j≤2^k := by
  have less : j<k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show (2:ℕ)^j<2^k by omega)
  have top : 2*2^j∣2^k := by rw [←pow_succ']; exact pow_dvd_pow _ (by omega)
  have sum := dvd_add gridU gridV
  have hpos : 0<(2:ℕ)^j := by positivity
  have mulpos : 0<2*2^j := by omega
  obtain ⟨a,ha⟩ := sum
  obtain ⟨b,hb⟩ := top
  have ab : a<b := by
    apply (Nat.mul_lt_mul_left mulpos).mp
    omega
  have w := Nat.mul_le_mul_left (2*2^j) (show a+1≤b by omega)
  rw [Nat.mul_add,Nat.mul_one] at w
  omega
/-- For the northwest signed Pascal front of the V-room the physical
clock is four later than the diamond clock. The long width is 4h−4. -/
theorem signedCloses {j k U V : ℕ} (g : 2*2^j∣U) (f : 2*2^j∣V)
    (openBefore : 4*(U+V+2^j)+2<2*2^k+2) :
    4*(U+V+2^j)+2+(4*2^j-4)≤2*2^k-2 ∧ 2*2^j<2^k := by
  have gu : 2*2^(j+1)∣2*U := by
    obtain ⟨z,rfl⟩ := g
    refine ⟨z,?_⟩; rw [pow_succ]; ring
  have gv : 2*2^(j+1)∣2*V := by
    obtain ⟨z,rfl⟩ := f
    refine ⟨z,?_⟩; rw [pow_succ]; ring
  have before : 2*U+2*V+2^(j+1)<2^k := by rw [pow_succ]; omega
  have cap := dyadicGap gu gv before
  rw [pow_succ] at cap before
  have pp : 0<(2:ℕ)^j := by positivity
  omega

end ToothpickGrowth.Room.Frozen.AxialMidpoint
end

section

namespace ToothpickGrowth.Room.Primary.Shift
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Frozen

def put (o p : Point) : Point := (o.1+p.1,o.2+p.2)
def pull (o p : Point) : Point := (p.1-o.1,p.2-o.2)
def edge (o : Point) (e : Edge) : Edge := (put o e.1,put o e.2)
def down (o : Point) (e : Edge) : Edge := (pull o e.1,pull o e.2)
def edges (o : Point) (S : Finset Edge) := S.image (edge o)

@[simp] theorem pullPut (o p : Point) : pull o (put o p)=p := by ext <;> simp [pull,put]
@[simp] theorem putPull (o p : Point) : put o (pull o p)=p := by ext <;> simp [put,pull]
@[simp] theorem putInj {o p q : Point} : put o p=put o q ↔ p=q :=
  ⟨fun h => by simpa using congrArg (pull o) h,congrArg _⟩
@[simp] theorem downEdge (o : Point) (e : Edge) : down o (edge o e)=e := by simp [down,edge]
@[simp] theorem edgeDown (o : Point) (e : Edge) : edge o (down o e)=e := by simp [down,edge]
@[simp] theorem edgeInj {o : Point} {e f : Edge} : edge o e=edge o f ↔ e=f :=
  ⟨fun h => by simpa using congrArg (down o) h,congrArg _⟩
@[simp] theorem memEdges (o : Point) (e : Edge) (S : Finset Edge) : edge o e∈edges o S ↔ e∈S := by
  simp [edges]

@[simp] theorem edgeMk (o p q : Point) : edge o (mkEdge p q)=mkEdge (put o p) (put o q) := by
  have ord : ptLe (put o p) (put o q)=ptLe p q := by
    apply Bool.eq_iff_iff.mpr; simp [ptLe,put]
  unfold mkEdge; rw [ord]; split <;> rfl

@[simp] theorem opposite (o : Point) (e : Edge) : oppDiag (edge o e)=edge o (oppDiag e) :=
  (edgeMk o (e.1.1,e.2.2) (e.2.1,e.1.2)).symm
@[simp] theorem diag (o : Point) (e : Edge) : isDiag (edge o e)=isDiag e := by
  apply Bool.eq_iff_iff.mpr; simp [isDiag,edge,put]

theorem star (o : Point) (A : Finset Edge) (p u : Point) :
    put o u∈neighbors (edges o A) (put o p) ↔ u∈neighbors A p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨e,hit,inc⟩
    obtain ⟨f,real,rfl⟩ := Finset.mem_image.mp hit
    exact ⟨f,real,by simpa only [edge,putInj] using inc⟩
  · rintro ⟨e,hit,inc⟩
    exact ⟨edge o e,(memEdges o e A).mpr hit,by simpa only [edge,putInj] using inc⟩

theorem mappedStar (o : Point) (A : Finset Edge) (p : Point) :
    neighbors (edges o A) (put o p)=(neighbors A p).image (put o) := by
  ext u
  obtain ⟨u,rfl⟩ : ∃q,put o q=u := ⟨pull o u,putPull o u⟩
  simp [star,Finset.mem_image]

theorem occupied (o : Point) (A : Finset Edge) (p : Point) :
    put o p∈vertices (edges o A) ↔ p∈vertices A := by
  rw [vertex_iff,vertex_iff,mappedStar]
  constructor
  · rintro ⟨v,h⟩; obtain ⟨u,hu,_⟩ := Finset.mem_image.mp h; exact ⟨u,hu⟩
  · rintro ⟨u,h⟩; exact ⟨put o u,Finset.mem_image_of_mem _ h⟩

theorem degree (o : Point) (A : Finset Edge) (p : Point) :
    (neighbors (edges o A) (put o p)).card=(neighbors A p).card := by
  rw [mappedStar,Finset.card_image_of_injective]; exact fun _ _ h => putInj.mp h

theorem branch (o p u : Point) (e : Edge) :
    edge o e∈branches (put o p) (put o u) ↔ e∈branches p u := by
  have dx : (put o p).1-(put o u).1=p.1-u.1 := by dsimp [put]; omega
  have dy : (put o p).2-(put o u).2=p.2-u.2 := by dsimp [put]; omega
  have dst (b : Point) : ((put o p).1+b.1,(put o p).2+b.2)=put o (p.1+b.1,p.2+b.2) := by
    dsimp [put]; apply Prod.ext <;> dsimp <;> omega
  simp only [branches,dx,dy,Finset.mem_image,dst,←edgeMk,edgeInj]

def script (o : Point) (P : Script) : Script where
  walls := edges o P.walls
  jetsAt t := edges o (P.jetsAt t)
  seeds := edges o P.seeds
  allowed p := P.allowed (pull o p)
  allowsEdge e := P.allowsEdge (down o e)

def state (o : Point) (z : State) : State := ⟨edges o z.edges,edges o z.live⟩

theorem offersIff (o : Point) (P : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈offers (script o P) t (state o z) ↔ e∈offers P t z := by
  simp only [offers,Finset.mem_union,Finset.mem_biUnion,script,state,memEdges]
  apply or_congr_left
  constructor
  · rintro ⟨v,hv,branchAt⟩
    obtain ⟨f,old,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨f,old,(branch _ _ _ _).mp branchAt⟩
  · rintro ⟨v,hv,branchAt⟩
    exact ⟨edge o v,(memEdges o v _).mpr hv,(branch _ _ _ _).mpr branchAt⟩

theorem freeIff (o : Point) (P : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈free (script o P) t (state o z) ↔ e∈free P t z := by
  unfold free
  rw [Finset.mem_filter,Finset.mem_filter,offersIff]
  change (_ ∧ P.allowsEdge (down o (edge o e))=true ∧ edge o e∉edges o z.edges ∧
    ¬(isDiag (edge o e)=true ∧ oppDiag (edge o e)∈edges o z.edges)) ↔ _
  simp only [downEdge,diag,opposite,memEdges]

theorem acceptedIff (o : Point) (P : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈accepted (script o P) t (state o z) ↔ e∈accepted P t z := by
  simp only [accepted,Finset.mem_filter,freeIff,opposite,diag]

theorem acceptedImage (o : Point) (P : Script) (t : ℕ) (z : State) :
    accepted (script o P) t (state o z)=edges o (accepted P t z) := by
  ext e
  obtain ⟨e,rfl⟩ : ∃f,edge o f=e := ⟨down o e,edgeDown o e⟩
  rw [acceptedIff,memEdges]

theorem runImage (o : Point) (P : Script) (t : ℕ) : run (script o P) t=state o (run P t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    let z := run P t
    let A := accepted P (t+1) z
    change State.mk ((edges o z.edges)∪accepted (script o P) (t+1) (state o z))
        (arrivals (script o P) (edges o z.edges) (accepted (script o P) (t+1) (state o z))) =
      State.mk (edges o (z.edges∪A)) (edges o (arrivals P z.edges A))
    rw [acceptedImage,State.mk.injEq]
    constructor
    · simp [edges,A,Finset.image_union]
    · ext e
      obtain ⟨⟨p,u⟩,rfl⟩ : ∃f,edge o f=e := ⟨down o e,edgeDown o e⟩
      rw [memEdges]
      change (put o p,put o u)∈arrivals (script o P) (edges o z.edges) (edges o A) ↔ _
      rw [memArrivals,memArrivals,occupied,degree,star]
      simp [script]

end ToothpickGrowth.Room.Primary.Shift
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
namespace ObliqueWingWatchFacts
end ObliqueWingWatchFacts
open ObliqueWingWatchFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.Room.Oblique (fromRoom)

/-- With physical coordinates the outermost lower ray has staircase
rank −2 at even columns and −1 at odd columns. Every other side of
the ray is decided by the sign of this affine rank. -/
def rank (H : ℕ) (p : Point) : ℤ := 2*((H:ℤ)+1-p.2)-p.1
def openGate (H : ℕ) (p : Point) : Prop := (H:ℤ)<p.1+p.2 ∧ p.1<p.2
def domain (H : ℕ) (p : Point) : Prop := openGate H p ∧ 1≤p.1 ∧ 0≤rank H p
def rimLink (H : ℕ) (e : Edge) : Prop := ∃ a b : Point, e=mkEdge a b ∧ rank H a= -2 ∧ b=(a.1+1,a.2-1)
def tracked (H : ℕ) (e : Edge) : Prop := mkEdge e.1 e.2=e ∧ ¬rimLink H e ∧
    (Direct (domain H) (openGate H) e ∨ isDiag e=true ∧ Direct (domain H) (openGate H) (oppDiag e))

theorem rimOff {H e p} (r : rimLink H e) (ep : touches e p) : rank H p<0 := by
  obtain ⟨a,b,rfl,v,rfl⟩:=r
  rcases mk_cases a (a.1+1,a.2-1) with s|s <;> rw [s] at ep <;> rcases ep with rfl|rfl <;> dsimp [rank] at * <;> omega

theorem trackArrival {H e p} (i : domain H p) (t : touches e p) (can : mkEdge e.1 e.2=e)
    (gate : openGate H e.1 ∧ openGate H e.2) : tracked H e := by
  refine ⟨can,fun r=>not_lt_of_ge i.2.2 (rimOff r t),Or.inl ⟨gate.1,gate.2,?_⟩⟩
  rcases t with eq|eq
  · exact Or.inl (eq ▸ i)
  · exact Or.inr (eq ▸ i)

theorem trackShadow {H e} (w : tracked H e) (dg : isDiag e=true) : tracked H (oppDiag e) ∨ rimLink H (oppDiag e) := by
  by_cases fixed : rimLink H (oppDiag e)
  · exact Or.inr fixed
  left
  have other : oppDiag (oppDiag e)=e := by calc
    _ = oppDiag (mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)) := by rw [←opp_mk,w.1]
    _ = mkEdge e.1 e.2 := by rw [opp_mk]
    _ = e := w.1
  have can : mkEdge (oppDiag e).1 (oppDiag e).2=oppDiag e := by
    change (fun z : Edge=>mkEdge z.1 z.2=z) (mkEdge _ _);exact canon_mk _ _
  refine ⟨can,fixed,?_⟩
  rcases w.2.2 with d|⟨_,d⟩
  · right;exact ⟨opposite_is_diagonal dg,by rwa [other]⟩
  · exact Or.inl d

private theorem ObliqueWingWatchFacts.anyEnd {I : Point→Prop} (a b : Point) (d : I (mkEdge a b).1 ∨ I (mkEdge a b).2) : I a ∨ I b := by
  rcases mk_cases a b with e|e <;> rw [e] at d
  · exact d
  · exact d.symm

theorem trackTouches {H : ℕ} {p q : Point} (unit : Adjacent p q) (w : tracked H (mkEdge p q)) :
    0≤rank H p ∨ 0≤rank H q := by
  rcases w.2.2 with d|⟨dg,s⟩
  · exact (anyEnd p q d.2.2).imp (fun x=>x.2.2) (fun x=>x.2.2)
  · rw [opp_mk] at s
    have corner := (anyEnd _ _ s.2.2).imp (fun x=>x.2.2) (fun x=>x.2.2)
    rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at dg
    by_contra! fail
    have fixed : rimLink H (mkEdge p q) := by
      rcases lt_or_gt_of_ne dg.1 with toRight|toLeft
      · refine ⟨p,q,rfl,?_,Prod.ext ?_ ?_⟩ <;> dsimp [Adjacent,rank] at * <;> omega
      · refine ⟨q,p,mk_swap _ _,?_,Prod.ext ?_ ?_⟩ <;> dsimp [Adjacent,rank] at * <;> omega
    exact w.2.1 fixed

/-- Only one kind of two-column diagonal can leap from outside the wing
without using a staircase vertex. Its shadow is the common lower ray. -/
theorem cutShape {H : ℕ} {p q : Point} (out : rank H p<0) (inn : 0≤rank H q) (adj : Adjacent p q) :
    onLip (fromRoom H p) ∨ (rank H p= -3 ∧ q=(p.1-1,p.2-1) ∧ rimLink H (oppDiag (mkEdge p q))) := by
  by_cases on : onLip (fromRoom H p)
  · exact Or.inl on
  right
  have step : rank H p= -3 ∧ q.1=p.1-1 ∧ q.2=p.2-1 := by dsimp [rank,Adjacent,onLip,fromRoom] at *;omega
  refine ⟨step.1,Prod.ext step.2.1 step.2.2, (q.1,p.2),(p.1,q.2),?_,?_,?_⟩
  · rw [opp_mk,mk_swap]
  · dsimp [rank] at *;omega
  · apply Prod.ext <;> dsimp <;> omega

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.DiamondPortal
namespace SlantMotifFacts
end SlantMotifFacts
open SlantMotifFacts
open ToothpickGrowth.Room ToothpickGrowth.Room.Diamond

/-- The ordinary Pascal array at row n and signed column i. Values outside
the ordinary triangle vanish automatically. -/
def bin (n : ℕ) (i : ℤ) := pascal n (2*i-n)

theorem binStep (n : ℕ) (i : ℤ) : bin (n+1) i=bin n i+bin n (i-1) := by
  unfold bin
  change pascal n (2*i-((n+1:ℕ):ℤ)-1)+pascal n (2*i-((n+1:ℕ):ℤ)+1)=_
  have a : 2*i-((n+1:ℕ):ℤ)-1=2*(i-1)-n := by omega
  have b : 2*i-((n+1:ℕ):ℤ)+1=2*i-n := by omega
  rw [a,b,add_comm]

private theorem SlantMotifFacts.outsideParity (n : ℕ) (y : ℤ) (off : (y-(n:ℤ))%2≠0) : pascal n y=0 := by
  induction n generalizing y with
  | zero =>
    change (if y=0 then (1:ZMod 2) else 0)=0
    exact if_neg (by omega)
  | succ n ih =>
    change pascal n (y-1)+pascal n (y+1)=0
    rw [ih (y-1) (by omega),ih (y+1) (by omega),zero_add]

private theorem SlantMotifFacts.evenBin (s : ℕ) (p : ℤ) : bin (2*s) (2*p)=bin s p := by
  unfold bin
  have h:=scaledAt 1 s (2*p-(s:ℤ))
  simp only [pow_one] at h
  rw [Nat.mul_comm] at h
  convert h using 2 <;> push_cast <;> ring

private theorem SlantMotifFacts.evenSkipped (s : ℕ) (p : ℤ) : bin (2*s) (2*p+1)=0 := by
  unfold bin
  have h:=scaledAt 1 s (2*p+1-(s:ℤ))
  simp only [pow_one] at h
  rw [Nat.mul_comm] at h
  rw [outsideParity s _ (by omega)] at h
  convert h using 2 <;> push_cast <;> ring

private theorem SlantMotifFacts.oddEvenBin (s : ℕ) (p : ℤ) : bin (2*s+1) (2*p)=bin s p := by
  rw [binStep,evenBin,show 2*p-1=2*(p-1)+1 by ring,evenSkipped,add_zero]

private theorem SlantMotifFacts.oddOddBin (s : ℕ) (p : ℤ) : bin (2*s+1) (2*p+1)=bin s p := by
  rw [binStep,evenSkipped,show 2*p+1-1=2*p by ring,evenBin,zero_add]

/-- The two image seeds, three Pascal columns apart. -/
def signed (n : ℕ) (p : ℤ) : ZMod 2 := bin n p+bin n (p+3)

theorem signedIsReflected (n : ℕ) (p : ℤ) : signed n p=reflected n (2*p-n-1) := by
  unfold signed bin reflected
  rw [show 2*p-(n:ℤ)-1+1=2*p-n by ring,show 2*p-(n:ℤ)-1+7=2*(p+3)-n by ring]

theorem motif (s : ℕ) (p : ℤ) :
    signed (2*s) (2*p)=bin s p ∧
    signed (2*s) (2*p+1)=bin s (p+2) ∧
    signed (2*s+1) (2*p)=bin (s+1) (p+1) ∧
    signed (2*s+1) (2*p+1)=bin (s+2) (p+2) := by
  have e : 2*p+3=2*(p+1)+1 := by ring
  have f : 2*p+1+3=2*(p+2) := by ring
  unfold signed
  rw [e,f,evenBin,evenSkipped,evenSkipped,evenBin,oddEvenBin,oddOddBin,oddOddBin,oddEvenBin,
    add_zero,zero_add]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [binStep,show p+1-1=p by ring,add_comm]
  · rw [show s+2=s+1+1 by omega,binStep (s+1),binStep s,binStep s]
    rw [show p+2-1=p+1 by ring,show p+1-1=p by ring]
    ring_nf
    rw [show (2:ZMod 2)=0 by decide,mul_zero,add_zero]

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal

/-- A maximal contiguous run in a binary Pascal solution forces the whole
triangular gap, its full rear staircase, and the opposite lip. Backward
slices in the transverse coordinate are the finite differences of a row. -/
theorem runTriangle (f : ℕ→ℤ→ZMod 2) (a : ℤ) (w : ℕ)
    (first : f 0 (a-1)=0) (last : f 0 (a+w)=0)
    (run : ∀ i, a ≤ i → i < a+w → f 0 i=1)
    (step : ∀ k < w, ∀ i, a ≤ i → i ≤ a+w → f (k+1) i=f k i+f k (i-1))
    (k : ℕ) (kp : 0<k) (kw : k≤w) :
    f k (a+k-1)=1 ∧ f k (a+w)=1 ∧ ∀ i, a+k ≤ i → i < a+w → f k i=0 := by
  obtain _|k:=k
  · omega
  induction k with
  | zero =>
    have wl : 0<w := by omega
    constructor
    · change f (0+1) (a+(1:ℤ)-1)=1
      rw [show a+1-1=a by ring,step 0 wl _ (by omega) (by omega),run a (by omega) (by omega),first,add_zero]
    constructor
    · rw [step 0 wl _ (by omega) (by omega),last,run _ (by omega) (by omega),zero_add]
    · intro i li hi
      rw [step 0 wl _ (by omega) (by omega),run _ (by omega) (by omega),run _ (by omega) (by omega)]
      decide
  | succ k ih =>
    obtain ⟨rear,lip,empty⟩:=ih (by omega) (by omega)
    have room : k+1<w := by omega
    have re : a+((k+1+1:ℕ):ℤ)-1=a+(k+1:ℕ) := by omega
    rw [re]
    constructor
    · rw [step (k+1) room _ (by omega) (by omega),empty _ (by omega) (by omega),rear,zero_add]
    constructor
    · rw [step (k+1) room _ (by omega) (by omega),lip,empty _ (by omega) (by omega),add_zero]
    · intro i lo hi
      rw [step (k+1) room _ (by omega) (by omega),empty _ (by omega) (by omega),
        empty _ (by omega) (by omega),zero_add]

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Room ToothpickGrowth.Room.Diamond

theorem signedStep (n : ℕ) (p : ℤ) :
    signed (n+1) p=signed n p+signed n (p-1) := by
  unfold signed
  rw [binStep,binStep,show p+3-1=p-1+3 by ring]
  abel

/-- Outside the initial row the signed oblique face satisfies a backwards
difference along transverse Pascal coordinates. -/
def planar (i j : ℤ) : ZMod 2 := if i+j < 0 then 0 else signed (i+j).toNat i

theorem planarBack (i j : ℤ) (time : 1 ≤ i+j) :
    planar i (j-1)=planar i j+planar (i-1) j := by
  unfold planar
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have t : (i+j).toNat=(i+(j-1)).toNat+1 := by omega
  have s : (i-1+j).toNat=(i+(j-1)).toNat := by omega
  rw [t,s,signedStep]
  have pair (u v : ZMod 2) : u=u+v+v := by
    calc u=u+v*0 := by ring
         _=u+v+v := by rw [←show (2:ZMod 2)=0 by decide]; ring
  exact pair _ _

/-- Universal room in the actual signed oblique face, for a maximal run of
length w whose rear lies on or beyond the initial clock. -/
theorem planarTriangle (a q : ℤ) (w : ℕ) (after : (w:ℤ)≤a+q)
    (first : planar (a-1) q=0) (last : planar (a+w) q=0)
    (run : ∀ i, a ≤ i → i < a+w → planar i q=1)
    (k : ℕ) (kp : 0<k) (kw : k≤w) :
    planar (a+k-1) (q-k)=1 ∧ planar (a+w) (q-k)=1 ∧
      ∀ i, a+k ≤ i → i < a+w → planar i (q-k)=0 := by
  apply runTriangle (fun t i => planar i (q-t)) a w (by simpa using first)
    (by simpa using last) (by simpa using run) _ k kp kw
  intro j jbound i lo hi
  change planar i (q-((j+1:ℕ):ℤ))=planar i (q-j)+planar (i-1) (q-j)
  rw [show q-((j+1:ℕ):ℤ)=q-j-1 by omega]
  exact planarBack i (q-j) (by omega)

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433
open ToothpickGrowth.Room.Frozen

/-- The six occupied sites at the rear-diamond reset. Previously occupied
sites are forbidden as new tips, including the sites of the two initial
oriented records. -/
def oldSites : Finset Point :=
  {(-2,0),(-1,-1),(-1,0),(-1,1),(0,-1),(0,1)}

/-- The six historical diagonals able to meet an edge from the open diamond. -/
def oldCross : Finset Edge :=
  ({(-1:ℤ),1} : Finset ℤ).biUnion fun s =>
    {mkEdge (-3,s) (-2,2*s),mkEdge (-3,s) (-2,0),mkEdge (-2,2*s) (-1,s)}

def diamondSeeds : Finset (Point × Point) := {((0,-1),(-1,-1)),((0,1),(-1,1))}

def allowedDiamond (d : ℤ) (p : Point) : Bool :=
  decide (-4 < p.1+p.2 ∧ p.1+p.2 < d-2 ∧
    -4 < p.1-p.2 ∧ p.1-p.2 < d-2 ∧ p∉oldSites)

def diamond (d : ℤ) : Script where
  walls:=oldCross
  seeds:=diamondSeeds
  jetsAt _:=∅
  allowed:=allowedDiamond d

theorem diamondRecords {d : ℤ} {t : ℕ} {p u : Point}
    (mem : (p,u)∈(run (diamond d) (t+1)).live) :
    -4 < p.1+p.2 ∧ p.1+p.2 < d-2 ∧ -4 < p.1-p.2 ∧ p.1-p.2 < d-2 ∧ p∉oldSites := by
  let earlier:=(run (diamond d) t).edges
  let add:=accepted (diamond d) (t+1) (run (diamond d) t)
  change (p,u)∈arrivals (diamond d) earlier add at mem
  simpa [diamond,allowedDiamond] using (memArrivals.mp mem).2.1
end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.AxialChamber

theorem tipOld (d : ℤ) (t : ℕ) {p u : Point} (tip : (p,u)∈(run (diamond d) t).live) :
    p∈vertices (run (diamond d) t).edges ∨ p∈oldSites := by
  cases t with
  | zero =>
    right
    change (p,u)∈diamondSeeds at tip
    simp [diamondSeeds] at tip
    rcases tip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t =>
    left
    let z:=run (diamond d) t
    let add:=accepted (diamond d) (t+1) z
    have mem : u∈neighbors add p := (memArrivals.mp tip).2.2.2
    obtain ⟨e,em,ends⟩:=(neighbor_iff _ _ _).mp mem
    change p∈vertices (z.edges∪add)
    apply (vertex_iff _ _).mpr
    exact ⟨u,(neighbor_iff _ _ _).mpr ⟨e,Finset.mem_union_right _ em,ends⟩⟩

/-- Every new tip in the isolated diamond was reached from a predecessor
that was genuinely active at the preceding clock. As in the original reset,
the two time-zero sources were old sites even though their arrival edges
need not be stored in the crossing-wall set. -/
theorem diamondParent (d : ℤ) (t : ℕ) {p u : Point} (tip : (p,u)∈(run (diamond d) (t+1)).live) :
    ∃ v, (u,v)∈(run (diamond d) t).live ∧
      (p.1-u.1,p.2-u.2)∈branchDirs (u.1-v.1,u.2-v.2) := by
  let z:=run (diamond d) t
  let add:=accepted (diamond d) (t+1) z
  have nbr : u∈neighbors add p := (memArrivals.mp tip).2.2.2
  have fresh : p∉vertices z.edges := (memArrivals.mp tip).1
  have outside:= (diamondRecords tip).2.2.2.2
  obtain ⟨e,hit,ends⟩:=(neighbor_iff _ _ _).mp nbr
  obtain ⟨f,_⟩:=Finset.mem_filter.mp hit
  obtain ⟨offered,_⟩:=Finset.mem_filter.mp f
  rcases Finset.mem_union.mp offered with raw|jet
  · obtain ⟨⟨s,v⟩,active,edge⟩:=Finset.mem_biUnion.mp raw
    obtain ⟨b,move,eq⟩:=Finset.mem_image.mp edge
    let w : Point:=(s.1+b.1,s.2+b.2)
    change mkEdge s w=e at eq
    have sm : s≠p := by
      rintro rfl
      exact (tipOld _ _ active).elim fresh outside
    have mk : mkEdge p u=e := by
      have can : mkEdge e.1 e.2=e:=eq ▸ canon_mk s w
      rcases ends with ⟨h,k⟩|⟨h,k⟩
      · simpa only [h,k] using can
      · simpa only [h,k,mk_swap u p] using can
    rcases in_mk_edge (eq.trans mk.symm) with ⟨h,_⟩|⟨rfl,rfl⟩
    · exact False.elim (sm h)
    · refine ⟨v,active,?_⟩
      change (s.1+b.1-s.1,s.2+b.2-s.2)∈_
      simpa using List.mem_toFinset.mp move
  · exact False.elim (Finset.notMem_empty _ jet)

def eastBound (t : ℕ) (p : Point) : Prop :=
  p.1≤(t:ℤ) ∧ p.1+p.2≤1+(t:ℤ)+((t:ℤ)+1)/2 ∧ p.1-p.2≤1+(t:ℤ)+((t:ℤ)+1)/2

def diamondBound (t : ℕ) (p u : Point) : Prop :=
  eastBound t p ∧ heading t (p.1-u.1) (p.2-u.2) ∧ (p.1+p.2-1-(t:ℤ)/2)%2=0

theorem allDiamondTips (d : ℤ) (t : ℕ) {p u : Point} (tip : (p,u)∈(run (diamond d) t).live) :
    diamondBound t p u := by
  induction t generalizing p u with
  | zero =>
    change (p,u)∈diamondSeeds at tip
    simp [diamondSeeds] at tip
    rcases tip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold diamondBound eastBound heading <;> decide
  | succ t ih =>
    obtain ⟨v,prior,move⟩:=diamondParent d t tip
    obtain ⟨box,hd,checker⟩:=ih prior
    have next:=nextDirection hd move
    refine ⟨?_,next,?_⟩
    · unfold eastBound at *
      unfold heading at next
      dsimp at next
      split at next <;> push_cast <;> omega
    · unfold heading at next
      dsimp at next
      split at next <;> push_cast <;> omega

/-- At a positive extremal east site, even arrivals are horizontally east
and odd arrivals are one of the two eastward diagonals. -/
theorem eastArrival (d : ℤ) (t : ℕ) {p u : Point} (tip : (p,u)∈(run (diamond d) (t+1)).live)
    (east : p.1=(t:ℤ)+1) : u.1=t ∧
    (if (t+1)%2=0 then p.2=u.2 else p.2=u.2-1 ∨ p.2=u.2+1) := by
  obtain ⟨v,prior,_⟩:=diamondParent d t tip
  have earlier:=(allDiamondTips d t prior).1.1
  have head:=(allDiamondTips d (t+1) tip).2.1
  unfold heading at head
  split at head <;> rename_i ck <;> simp only [ck,if_true,if_false] <;> omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondAcceptFacts
end DiamondAcceptFacts
open DiamondAcceptFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.AxialChamber

theorem offersDiamond {d : ℤ} {t : ℕ} {e : Edge} :
    e∈offers (diamond d) (t+1) (run (diamond d) t) ↔
      ∃ p u q : Point, (p,u)∈(run (diamond d) t).live ∧
      (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q=e := by
  constructor
  · intro m
    rcases Finset.mem_union.mp m with raw|jet
    · obtain ⟨⟨p,u⟩,tip,out⟩:=Finset.mem_biUnion.mp raw
      obtain ⟨b,walk,eq⟩:=Finset.mem_image.mp out
      refine ⟨p,u,(p.1+b.1,p.2+b.2),tip,?_,eq⟩
      simpa using List.mem_toFinset.mp walk
    · exact False.elim (Finset.notMem_empty _ jet)
  · rintro ⟨p,u,q,tip,walk,eq⟩
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨(p,u),tip,Finset.mem_image.mpr ⟨(q.1-p.1,q.2-p.2),List.mem_toFinset.mpr walk,?_⟩⟩
    simpa using eq

private theorem DiamondAcceptFacts.boundNext {t : ℕ} {p q : Point} (base : eastBound t p)
    (dir : heading (t+1) (q.1-p.1) (q.2-p.2)) : eastBound (t+1) p ∧ eastBound (t+1) q := by
  unfold eastBound at *
  unfold heading at dir
  split at dir <;> push_cast <;> omega

theorem fullEnvelope (d : ℤ) (t : ℕ) {e : Edge} (mem : e∈(run (diamond d) t).edges) :
    eastBound t e.1 ∧ eastBound t e.2 := by
  induction t with
  | zero =>
    have old : ∀ e∈oldCross, eastBound 0 e.1 ∧ eastBound 0 e.2 := by
      unfold eastBound
      decide +kernel
    exact old e mem
  | succ t ih =>
    rcases Finset.mem_union.mp mem with earlier|add
    · have past:=ih earlier
      unfold eastBound at *; push_cast; omega
    · have raw := (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
      obtain ⟨p,u,q,live,walk,eq⟩:=offersDiamond.mp raw
      obtain ⟨base,dir,_⟩:=allDiamondTips d t live
      have here:=boundNext base (nextDirection dir walk)
      rw [←eq]
      rcases mk_cases p q with h|h <;> rw [h] <;> first | exact here | exact here.symm

theorem seenEnvelope (d : ℤ) (t : ℕ) {p : Point} (m : p∈vertices (run (diamond d) t).edges) :
    eastBound t p := by
  obtain ⟨e,hit,ends⟩:=Finset.mem_biUnion.mp m
  rcases Finset.mem_insert.mp ends with eq|eq
  · exact eq ▸ (fullEnvelope d t hit).1
  · exact (Finset.mem_singleton.mp eq) ▸ (fullEnvelope d t hit).2

/-- Every emitting source has the same coordinate-sum parity. The other
diagonal of a simultaneously offered unit diagonal would have to start at
the opposite parity, so the candidate pair cannot occur. -/
theorem neverSimultaneous {d : ℤ} {t : ℕ} {e : Edge}
    (em : e∈offers (diamond d) (t+1) (run (diamond d) t)) (diag : isDiag e=true) :
    oppDiag e∉offers (diamond d) (t+1) (run (diamond d) t) := by
  intro cross
  obtain ⟨p,u,q,live,b,eq⟩:=offersDiamond.mp em
  obtain ⟨v,w,z,live',_,eq'⟩:=offersDiamond.mp cross
  obtain ⟨_,init,checker⟩:=allDiamondTips d t live
  have checker':=(allDiamondTips d t live').2.2
  have dir:=nextDirection init b
  rw [←eq,diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at diag
  rw [←eq,opp_mk] at eq'
  unfold heading at dir
  rcases in_mk_edge eq' with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at checker' <;> dsimp at checker' <;> omega

theorem freshEast (d : ℤ) (t : ℕ) (y : ℤ) :
    ((t:ℤ)+1,y)∉vertices (run (diamond d) t).edges := by
  intro mem
  have := (seenEnvelope d t mem).1
  dsimp at this
  omega

private theorem DiamondAcceptFacts.reachesColumn {p q : Point} {X : ℤ} (high : X≤p.1 ∨ X≤q.1) :
    X≤(mkEdge p q).1.1 ∨ X≤(mkEdge p q).2.1 := by
  rcases mk_cases p q with eq|eq <;> rw [eq] <;> dsimp <;> tauto

/-- Every offer meeting the new easternmost column is installed, including
the proposals to sites outside the allowed birth region. -/
theorem eastAccept {d : ℤ} {t : ℕ} {p : Point} {y : ℤ}
    (em : mkEdge p ((t:ℤ)+1,y)∈offers (diamond d) (t+1) (run (diamond d) t)) :
    mkEdge p ((t:ℤ)+1,y)∈accepted (diamond d) (t+1) (run (diamond d) t) := by
  let q : Point:=((t:ℤ)+1,y)
  have off {a b : Point} (large : (t:ℤ)+1 ≤ a.1 ∨ (t:ℤ)+1 ≤ b.1) :
      mkEdge a b∉(run (diamond d) t).edges := by
    intro m
    obtain ⟨l,r⟩:=fullEnvelope d t m
    have left:=l.1; have right:=r.1
    have hit:=reachesColumn large
    omega
  have new : mkEdge p q ∉ (run (diamond d) t).edges := off (Or.inr le_rfl)
  have clear : oppDiag (mkEdge p q)∉ (run (diamond d) t).edges := by
    rw [opp_mk]; exact off (Or.inr le_rfl)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨em,rfl,new,fun h => clear h.2⟩,?_⟩
  rintro ⟨dg,fc⟩
  exact neverSimultaneous em dg (Finset.mem_filter.mp fc).1

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondEastFacts
end DiamondEastFacts
open DiamondEastFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.AxialChamber

def eastTip (d : ℤ) (t : ℕ) (y : ℤ) : Prop :=
  ∃ u, (((t:ℤ),y),u)∈(run (diamond d) t).live

def nextHeight (t : ℕ) (z y : ℤ) : Prop :=
  if t%2=0 then y=z-1 ∨ y=z+1 else y=z

private theorem DiamondEastFacts.eastHeading {d : ℤ} {t : ℕ} {y : ℤ} {u : Point}
    (live : (((t:ℤ),y),u)∈(run (diamond d) t).live) :
    u.1=(t:ℤ)-1 ∧ (if t%2=0 then y=u.2 else y=u.2-1 ∨ y=u.2+1) := by
  cases t with
  | zero =>
    change (((0:ℤ),y),u)∈diamondSeeds at live
    simp [diamondSeeds] at live
    rcases live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t =>
    obtain ⟨x,h⟩:=eastArrival d t live (by simp)
    exact ⟨by push_cast; omega,h⟩

private theorem DiamondEastFacts.eastDirection {d : ℤ} {t : ℕ} {z y : ℤ} {u : Point}
    (live : (((t:ℤ),z),u)∈(run (diamond d) t).live) :
    (1,y-z)∈branchDirs ((t:ℤ)-u.1,z-u.2) ↔ nextHeight t z y := by
  obtain ⟨x,h⟩:=eastHeading live
  rw [show (t:ℤ)-u.1=1 by omega]
  by_cases ev : t%2=0
  · simp [ev] at h
    rw [show z-u.2=0 by omega]
    simp [branchDirs,nextHeight,ev]; omega
  · simp [ev] at h
    have nz : z-u.2≠0 := by omega
    simp [branchDirs,nextHeight,ev,nz]; omega

theorem acceptedCanon {d : ℤ} {t : ℕ} {e : Edge}
    (m : e∈accepted (diamond d) (t+1) (run (diamond d) t)) : mkEdge e.1 e.2=e := by
  obtain ⟨p,u,q,_,_,eq⟩:=offersDiamond.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  exact eq ▸ canon_mk p q

/-- Exact complete incoming-neighbor relation on the next east column. -/
theorem eastNeighbor (d : ℤ) (t : ℕ) (y : ℤ) (v : Point) :
    v∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) ((t:ℤ)+1,y) ↔
      v.1=t ∧ eastTip d t v.2 ∧ nextHeight t v.2 y := by
  rw [neighbor_mk (fun _ => acceptedCanon)]
  constructor
  · intro add
    obtain ⟨p,u,q,tip,turn,eq⟩:=offersDiamond.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
    obtain ⟨box,hd,_⟩:=allDiamondTips d t tip
    have near:=nextDirection hd turn
    have bx:=box.1
    rcases in_mk_edge eq with ⟨h,_⟩|⟨h,k⟩
    · rw [h] at bx; dsimp at bx; omega
    · subst p; subst q
      have vx : v.1=t := by
        unfold heading at near
        dsimp at near
        omega
      obtain ⟨x,z⟩:=v
      dsimp at vx
      subst x
      refine ⟨rfl,⟨u,tip⟩,(eastDirection tip).mp ?_⟩
      simpa using turn
  · rintro ⟨vx,⟨u,live⟩,alt⟩
    obtain ⟨x,z⟩:=v
    dsimp at vx
    subst x
    rw [mk_swap]
    apply eastAccept
    apply offersDiamond.mpr
    refine ⟨((t:ℤ),z),u,((t:ℤ)+1,y),live,?_,rfl⟩
    simpa using (eastDirection live).mpr alt

/-- If the leading site has any incident edge, the near-side inequalities
of the diamond and the earlier six occupied sites can no longer exclude it.
Only the forward longitudinal cap remains. -/
private theorem DiamondEastFacts.allowedWithNeighbor {d : ℤ} {t : ℕ} {y : ℤ}
    (has : (neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) ((t:ℤ)+1,y)).Nonempty) :
    (diamond d).allowed ((t:ℤ)+1,y)=true ↔ (t:ℤ)+1+|y|<d-2 := by
  obtain ⟨v,mem⟩:=has
  obtain ⟨vx,⟨u,tip⟩,alt⟩:=(eastNeighbor _ _ _ _).mp mem
  obtain ⟨_,sum,diff⟩:=(allDiamondTips d t tip).1
  dsimp at sum diff
  have fromRear : -4<(t:ℤ)+1+y ∧ -4<(t:ℤ)+1-y := by
    unfold nextHeight at alt
    split at alt <;> omega
  have newsite : (((t:ℤ)+1,y):Point)∉oldSites := by simp [oldSites]; omega
  simp [diamond,allowedDiamond,newsite,fromRear,abs_eq_max_neg]
  omega

private theorem DiamondEastFacts.oneNeighbor (d : ℤ) (t : ℕ) (y : ℤ) :
    eastTip d (t+1) y ↔ (t:ℤ)+1+|y|<d-2 ∧
      (neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) ((t:ℤ)+1,y)).card=1 := by
  let A:=accepted (diamond d) (t+1) (run (diamond d) t)
  let p:Point:=((t:ℤ)+1,y)
  have fresh:=freshEast d t y
  change (∃ u, ((↑(t+1),y),u)∈arrivals (diamond d) (run (diamond d) t).edges A) ↔ _
  push_cast
  constructor
  · rintro ⟨u,live⟩
    obtain ⟨_,ok,one,m⟩:=memArrivals.mp live
    exact ⟨(allowedWithNeighbor ⟨u,m⟩).mp ok,one⟩
  · rintro ⟨cap,one⟩
    change (neighbors A p).card=1 at one
    have some : (neighbors A p).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u,mem⟩:=some
    exact ⟨u,memArrivals.mpr ⟨fresh,(allowedWithNeighbor ⟨u,mem⟩).mpr cap,one,mem⟩⟩

private theorem DiamondEastFacts.evenNbr (d : ℤ) (t : ℕ) (y : ℤ) (v : Point) (ev : t%2=0) :
    v∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) ((t:ℤ)+1,y) ↔
      (v=((t:ℤ),y-1) ∧ eastTip d t (y-1)) ∨ (v=((t:ℤ),y+1) ∧ eastTip d t (y+1)) := by
  rw [eastNeighbor]
  obtain ⟨x,z⟩:=v
  simp only [nextHeight,if_pos ev,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,lit,alt⟩
    rcases alt with l|r
    · right
      have eq : y+1=z := by omega
      simpa [eq] using lit
    · left
      have eq : y-1=z := by omega
      simpa [eq] using lit
  · rintro (⟨⟨rfl,rfl⟩,lit⟩|⟨⟨rfl,rfl⟩,lit⟩) <;> simp [lit]

private theorem DiamondEastFacts.oddNbr (d : ℤ) (t : ℕ) (y : ℤ) (v : Point) (odd : t%2≠0) :
    v∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) ((t:ℤ)+1,y) ↔
      v=((t:ℤ),y) ∧ eastTip d t y := by
  rw [eastNeighbor]
  obtain ⟨x,z⟩:=v
  simp only [nextHeight,if_neg odd,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,lit,rfl⟩; simp [lit]
  · rintro ⟨⟨rfl,rfl⟩,lit⟩; simp [lit]

theorem cardOneTwo {α : Type} [DecidableEq α] {S : Finset α} (P Q : Prop)
    (p q : α) (diff : p≠q) (mem : ∀ v, v∈S ↔ (v=p ∧ P) ∨ (v=q ∧ Q)) :
    S.card=1 ↔ (P ∧ ¬Q) ∨ (¬P ∧ Q) := by
  by_cases a : P <;> by_cases b : Q
  · have eq : S={p,q} := Finset.ext fun v => by simpa [a,b] using mem v
    simp [eq,diff,a,b]
  · have eq : S={p} := Finset.ext fun v => by simpa [a,b] using mem v
    simp [eq,a,b]
  · have eq : S={q} := Finset.ext fun v => by simpa [a,b] using mem v
    simp [eq,a,b]
  · have eq : S=∅ := Finset.ext fun v => by simpa [a,b] using mem v
    simp [eq,a,b]

theorem cardOneOne {α : Type} [DecidableEq α] {S : Finset α} (P : Prop)
    (p : α) (mem : ∀ v, v∈S ↔ v=p ∧ P) : S.card=1 ↔ P := by
  by_cases a : P
  · have eq : S={p} := Finset.ext fun v => by simpa [a] using mem v
    simp [eq,a]
  · have eq : S=∅ := Finset.ext fun v => by simpa [a] using mem v
    simp [eq,a]

noncomputable def truth (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

theorem truthCongr {P Q : Prop} (h : P ↔ Q) : truth P=truth Q := congrArg truth (propext h)

theorem truthXor (P Q : Prop) :
    truth ((P ∧ ¬Q) ∨ (¬P ∧ Q))=truth P+truth Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [truth,p,q] <;> decide

/-- Exact scalar front for the actual two-seed Frozen diamond, at all
times, with the fixed six old sites and six interference diagonals. -/
theorem physicalEast (d : ℤ) (wide : 4≤d) (t : ℕ) (y : ℤ) :
    truth (eastTip d t y)=Diamond.front (d-2) t y := by
  induction t generalizing y with
  | zero =>
    have eq : eastTip d 0 y ↔ y= -1 ∨ y=1 := by
      simp [eastTip,run,initial,diamond,diamondSeeds]
      constructor
      · rintro ⟨a,b,⟨h,_⟩|⟨h,_⟩⟩ <;> tauto
      · rintro (rfl|rfl)
        · exact ⟨-1,-1,Or.inl ⟨rfl,rfl,rfl⟩⟩
        · exact ⟨-1,1,Or.inr ⟨rfl,rfl,rfl⟩⟩
    rw [truthCongr eq]
    change truth (y= -1 ∨ y=1)=(if |y|<d-2 ∧ (y= -1 ∨ y=1) then 1 else 0)
    by_cases source : y= -1 ∨ y=1
    · have cap : |y|<d-2 := by rw [abs_eq_max_neg]; omega
      simp [truth,source,cap]
    · simp [truth,source]
  | succ t ih =>
    rw [truthCongr (oneNeighbor d t y),Diamond.front]
    by_cases cap : (t:ℤ)+1+|y|<d-2
    · rw [if_pos cap]
      simp only [cap,true_and]
      by_cases ev : t%2=0
      · rw [if_pos ev,←ih,←ih]
        have diff : (((t:ℤ),y-1):Point)≠((t:ℤ),y+1) := by intro h; have:=congrArg Prod.snd h; dsimp at this; omega
        rw [truthCongr (cardOneTwo _ _ _ _ diff (fun v => evenNbr _ _ _ v ev)),truthXor]
      · rw [if_neg ev,←ih]
        apply truthCongr
        exact cardOneOne _ _ (fun v => oddNbr _ _ _ v ev)
    · simp [cap,truth]

theorem physicalEastClosed (d : ℤ) (wide : 4≤d) (t : ℕ) (y : ℤ) :
    truth (eastTip d t y) =
      if (t:ℤ)+|y|<d-2 then pascal ((t+1)/2+1) y else 0 :=
  (physicalEast d wide t y).trans (Diamond.frontClosed _ _ _)

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondSlantStepFacts
end DiamondSlantStepFacts
open DiamondSlantStepFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.AxialChamber
open Diamond (supportSum)

def onUpper (t : ℕ) (p : Point) := p.1+p.2=supportSum t

def stepUpper (t : ℕ) (p q : Point) : Prop :=
  if t%2=0 then q=(p.1+1,p.2+1) else q=(p.1+1,p.2) ∨ q=(p.1,p.2+1)

def litAt (d : ℤ) (t : ℕ) (p : Point) : Prop :=
  ∃ u, (p,u)∈(run (diamond d) t).live

theorem upperArrow {t : ℕ} {p q : Point} (bound : p.1+p.2 ≤ supportSum t)
    (dir : heading (t+1) (q.1-p.1) (q.2-p.2)) (far : onUpper (t+1) q) :
    onUpper t p ∧ stepUpper t p q := by
  unfold onUpper supportSum at *
  unfold heading at dir
  unfold stepUpper
  obtain ⟨x,y⟩:=p
  obtain ⟨a,b⟩:=q
  dsimp at *
  by_cases even : t%2=0
  · have odd : (t+1)%2≠0 := by omega
    simp only [if_neg odd] at dir
    simp only [if_pos even,Prod.mk.injEq]; omega
  · have ev : (t+1)%2=0 := by omega
    simp only [if_pos ev] at dir
    simp only [if_neg even,Prod.mk.injEq]; omega

theorem upperHeading {d : ℤ} {t : ℕ} {p u : Point} (tip : (p,u)∈(run (diamond d) t).live)
    (atMax : onUpper t p) :
    if t%2=0 then p=(u.1+1,u.2) ∨ p=(u.1,u.2+1) else p=(u.1+1,u.2+1) := by
  cases t with
  | zero =>
    change (p,u)∈diamondSeeds at tip
    simp [diamondSeeds] at tip
    rcases tip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t =>
    obtain ⟨v,prev,_⟩:=diamondParent d t tip
    have b := (allDiamondTips d t prev).1.2.1
    have hd := (allDiamondTips d (t+1) tip).2.1
    have upper : u.1+u.2 ≤ supportSum t := by unfold supportSum; omega
    have shape := (upperArrow upper hd atMax).2
    unfold stepUpper at shape
    by_cases even : t%2=0
    · have odd : (t+1)%2≠0 := by omega
      simpa [even,odd] using shape
    · have ev : (t+1)%2=0 := by omega
      simpa [even,ev] using shape

theorem upperDirection {d : ℤ} {t : ℕ} {p u q : Point} (tip : (p,u)∈(run (diamond d) t).live)
    (upper : onUpper t p) (forward : stepUpper t p q) :
    (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) := by
  have head:=upperHeading tip upper
  unfold stepUpper at forward
  by_cases ev : t%2=0
  · simp only [if_pos ev] at head forward
    rcases head with eq|eq <;> rw [forward,eq] <;> simp [branchDirs]
  · simp only [if_neg ev] at head forward
    rcases forward with eq|eq <;> rw [eq,head] <;> simp [branchDirs]

private theorem DiamondSlantStepFacts.oldLine {d : ℤ} {t : ℕ} {p q : Point} (hit : mkEdge p q∈(run (diamond d) t).edges) :
    p.1+p.2 ≤ supportSum t ∧ q.1+q.2 ≤ supportSum t := by
  have both:=fullEnvelope d t hit
  rcases mk_cases p q with eq|eq <;> rw [eq] at both <;>
    obtain ⟨⟨_,x,_⟩,⟨_,y,_⟩⟩:=both <;> unfold supportSum <;> dsimp at * <;> omega

/-- All emitted moves toward the next supporting line survive the physical
edge filters. For a NE unit link, both opposing endpoints are one layer
above the previous supporting sum. -/
theorem acceptUpper {d : ℤ} {t : ℕ} {p u q : Point} (tip : (p,u)∈(run (diamond d) t).live)
    (here : onUpper t p) (next : onUpper (t+1) q) (arrow : stepUpper t p q) :
    mkEdge p q∈accepted (diamond d) (t+1) (run (diamond d) t) := by
  have offered:=offersDiamond.mpr ⟨p,u,q,tip,upperDirection tip here arrow,rfl⟩
  have fresh : mkEdge p q∉(run (diamond d) t).edges := by
    intro old
    have past:=(oldLine old).2
    unfold onUpper supportSum at *; omega
  have clear : ¬(isDiag (mkEdge p q)=true ∧ oppDiag (mkEdge p q)∈(run (diamond d) t).edges) := by
    rintro ⟨dg,cross⟩
    rw [opp_mk] at cross
    have past:=oldLine cross
    rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at dg
    unfold stepUpper at arrow
    by_cases ev : t%2=0
    · rw [if_pos ev] at arrow
      rw [arrow] at past
      dsimp at past
      unfold onUpper at here
      omega
    · rw [if_neg ev] at arrow
      rcases arrow with eq|eq <;> rw [eq] at dg <;> simp at dg
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨offered,rfl,fresh,clear⟩,?_⟩
  rintro ⟨dg,opp⟩
  exact neverSimultaneous offered dg (Finset.mem_filter.mp opp).1

theorem upperNeighbor {d : ℤ} {t : ℕ} {q : Point} (top : onUpper (t+1) q) (v : Point) :
    v∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) q ↔
    litAt d t v ∧ onUpper t v ∧ stepUpper t v q := by
  rw [neighbor_mk (fun _ => acceptedCanon)]
  constructor
  · intro add
    obtain ⟨p,u,z,tip,turn,eq⟩:=offersDiamond.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
    obtain ⟨box,hd,_⟩:=allDiamondTips d t tip
    have prev:=box.2.1
    have hi : p.1+p.2 ≤ supportSum t := by unfold supportSum; omega
    rcases in_mk_edge eq with ⟨h,_⟩|⟨h,k⟩
    · rw [h] at hi; unfold onUpper supportSum at *; omega
    · subst p; subst z
      exact ⟨⟨u,tip⟩,upperArrow hi (nextDirection hd turn) top⟩
  · rintro ⟨⟨u,live⟩,here,shape⟩
    rw [mk_swap]
    exact acceptUpper live here top shape

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondSlantProfileFacts
end DiamondSlantProfileFacts
open DiamondSlantProfileFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open Diamond (supportSum)

private def DiamondSlantProfileFacts.southwest (p : Point) : Point := (p.1-1,p.2-1)
private def DiamondSlantProfileFacts.west (p : Point) : Point := (p.1-1,p.2)
private def DiamondSlantProfileFacts.south (p : Point) : Point := (p.1,p.2-1)

private theorem DiamondSlantProfileFacts.evenPrior {t : ℕ} {p : Point} (upper : onUpper (t+1) p) (ev : t%2=0) :
    onUpper t (southwest p) := by unfold onUpper supportSum at *; dsimp [southwest]; omega

private theorem DiamondSlantProfileFacts.oddPrior {t : ℕ} {p : Point} (upper : onUpper (t+1) p) (ev : t%2≠0) :
    onUpper t (west p) ∧ onUpper t (south p) := by
  unfold onUpper supportSum at *
  dsimp [west,south]; omega

private theorem DiamondSlantProfileFacts.loneParent {d : ℤ} {t : ℕ} {p : Point} (upper : onUpper (t+1) p) (ev : t%2=0) (v : Point) :
    v∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) p ↔
      v=southwest p ∧ litAt d t (southwest p) := by
  rw [upperNeighbor upper,stepUpper,if_pos ev]
  constructor
  · rintro ⟨lit,_,eq⟩
    have who : southwest p=v := by rw [eq]; simp [southwest]
    simpa [who] using lit
  · rintro ⟨rfl,lit⟩
    exact ⟨lit,evenPrior upper ev,by simp [southwest]⟩

private theorem DiamondSlantProfileFacts.forkParents {d : ℤ} {t : ℕ} {p : Point} (upper : onUpper (t+1) p) (ev : t%2≠0) (v : Point) :
    v∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) p ↔
      (v=west p ∧ litAt d t (west p)) ∨ (v=south p ∧ litAt d t (south p)) := by
  rw [upperNeighbor upper,stepUpper,if_neg ev]
  constructor
  · rintro ⟨lit,_,eq|eq⟩
    · have who : west p=v := by rw [eq]; simp [west]
      exact Or.inl (by simpa [who] using lit)
    · have who : south p=v := by rw [eq]; simp [south]
      exact Or.inr (by simpa [who] using lit)
  · rintro (⟨rfl,lit⟩|⟨rfl,lit⟩)
    · exact ⟨lit,(oddPrior upper ev).1,Or.inl (by simp [west])⟩
    · exact ⟨lit,(oddPrior upper ev).2,Or.inr (by simp [south])⟩

private theorem DiamondSlantProfileFacts.allowedUpper {d : ℤ} {t : ℕ} {p : Point} (top : onUpper (t+1) p)
    (seen : (neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) p).Nonempty) :
    (diamond d).allowed p=true ↔ supportSum (t+1)<d-2 ∧ -4<p.1-p.2 := by
  obtain ⟨v,mem⟩:=seen
  obtain ⟨⟨u,live⟩,_,arrow⟩:=(upperNeighbor top _).mp mem
  have x:=(allDiamondTips d t live).1.1
  have px : p.1 ≤ (t:ℤ)+1 := by
    unfold stepUpper at arrow
    split at arrow
    · rw [arrow]; dsimp; omega
    · rcases arrow with eq|eq <;> rw [eq] <;> dsimp <;> omega
  have far : 1 < p.1+p.2 := by unfold onUpper supportSum at top; omega
  have old : p∉oldSites := by
    obtain ⟨a,b⟩:=p
    dsimp at far
    simp [oldSites]; omega
  simp only [diamond,allowedDiamond,decide_eq_true_eq,old,not_false_eq_true,and_true]
  unfold onUpper supportSum at *
  omega

private theorem DiamondSlantProfileFacts.upperCount {d : ℤ} {t : ℕ} {p : Point} (top : onUpper (t+1) p) :
    litAt d (t+1) p ↔ (supportSum (t+1)<d-2 ∧ -4<p.1-p.2) ∧
        (neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) p).card=1 := by
  let A:=accepted (diamond d) (t+1) (run (diamond d) t)
  have fresh : p∉vertices (run (diamond d) t).edges := by
    intro old
    have bound:=(seenEnvelope d t old).2.1
    unfold onUpper supportSum at top; omega
  constructor
  · rintro ⟨u,tip⟩
    obtain ⟨_,can,one,mem⟩:=memArrivals.mp tip
    exact ⟨(allowedUpper top ⟨u,mem⟩).mp can,one⟩
  · rintro ⟨cap,one⟩
    change (neighbors A p).card=1 at one
    have pos : (neighbors A p).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u,mem⟩:=pos
    exact ⟨u,memArrivals.mpr ⟨fresh,(allowedUpper top ⟨u,mem⟩).mpr cap,one,mem⟩⟩

/-- Exact reflection-wave value at any physical point on the maximum upper
support line of the two-seed rear diamond. -/
theorem physicalSlant (d : ℤ) (wide : 4≤d) (t : ℕ) (p : Point) (top : onUpper t p) :
    truth (litAt d t p)=Diamond.slantFront (d-2) t (p.1-p.2) := by
  induction t generalizing p with
  | zero =>
    obtain ⟨a,b⟩:=p
    have pos : a+b=1 := by simpa [onUpper,supportSum] using top
    have light : litAt d 0 (a,b) ↔ a=0 ∧ b=1 := by
      simp [litAt,run,initial,diamond,diamondSeeds]
      constructor
      · rintro ⟨x,y,⟨l,r,_⟩|⟨l,r,_⟩⟩ <;> omega
      · rintro ⟨rfl,rfl⟩; exact ⟨-1,1,by simp⟩
    rw [truthCongr light]
    change truth (a=0 ∧ b=1)=(if 1<d-2 ∧ a-b= -1 then 1 else 0)
    by_cases p : a=0 ∧ b=1
    · have chk : 1<d-2 ∧ a-b= -1 := by omega
      simp [truth,p,chk]
    · have chk : ¬(1<d-2 ∧ a-b= -1) := by omega
      simp [truth,p,chk]
  | succ t ih =>
    rw [truthCongr (upperCount top),Diamond.slantFront]
    by_cases cap : supportSum (t+1)<d-2 ∧ -4<p.1-p.2
    · rw [if_pos cap]
      simp only [cap,true_and]
      by_cases ev : t%2=0
      · rw [if_pos ev,truthCongr (cardOneOne _ _ (loneParent top ev))]
        have lower:=ih (southwest p) (evenPrior top ev)
        have diff : (southwest p).1-(southwest p).2=p.1-p.2 := by dsimp [southwest]; omega
        rwa [diff] at lower
      · rw [if_neg ev]
        have distinct : west p≠south p := by intro eq; have:=congrArg Prod.fst eq; dsimp [west,south] at this; omega
        rw [truthCongr (cardOneTwo _ _ _ _ distinct (forkParents top ev)),truthXor,
          ih (west p) (oddPrior top ev).1,ih (south p) (oddPrior top ev).2]
        congr 2 <;> dsimp [west,south] <;> omega
    · rw [if_neg cap]; unfold truth; rw [if_neg (fun h => cap h.1)]

/-- The signed two-seed Pascal cell is now realized by the actual Frozen
machine at every physically available upper supporting point. -/
theorem physicalSigned (d : ℤ) (wide : 4≤d) (r : ℕ) (i j : ℤ) (clock : i+j=r) :
    truth (litAt d (2*r) (2*i+j,1+i+2*j)) =
      if 1+3*(r:ℤ)<d-2 ∧ -4 < i-j-1 then planar i j else 0 := by
  have top : onUpper (2*r) (2*i+j,1+i+2*j) := by
    unfold onUpper supportSum; dsimp; omega
  rw [physicalSlant d wide _ _ top,Diamond.slantClosed]
  have sum : supportSum (2*r)=1+3*(r:ℤ) := by unfold supportSum; omega
  have dif : 2*i+j-(1+i+2*j)=i-j-1 := by ring
  dsimp only
  rw [sum,dif,show 2*r/2=r by omega,Diamond.halfLineReflection]
  by_cases inLong : 1+3*(r:ℤ)<d-2
  · by_cases inTrans : -4 < i-j-1
    · simp only [inLong,inTrans,true_and,if_true]
      unfold planar
      rw [if_neg (by omega),show (i+j).toNat=r by omega,signedIsReflected]
      congr 1
      omega
    · simp only [inLong,inTrans,false_and,true_and,if_true,if_false]
  · simp only [inLong,false_and,if_false]

end ToothpickGrowth.DiamondPortal
end

section

/-! ## Reflection across the horizontal axis -/

namespace ToothpickGrowth.DiamondPortal
namespace DiamondRouterFacts
end DiamondRouterFacts
open DiamondRouterFacts
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen

private theorem DiamondRouterFacts.oldSym (p : Point) : Horizontal.point 0 p∈oldSites ↔ p∈oldSites := by
  have forward : ∀ p∈oldSites, Horizontal.point 0 p∈oldSites := by decide +kernel
  refine ⟨fun h => ?_,forward p⟩
  simpa using forward _ h

theorem diamondSymmetric (d : ℤ) : Horizontal.Symmetric 0 (diamond d) := by
  constructor
  · intro e
    change Horizontal.refl 0 e∈oldCross ↔ e∈oldCross
    have forward : ∀ e∈oldCross, Horizontal.refl 0 e∈oldCross := by decide +kernel
    refine ⟨fun m => ?_,forward e⟩
    simpa using forward _ m
  · intros t e; simp [diamond]
  · intro p u
    change (Horizontal.point 0 p,Horizontal.point 0 u)∈diamondSeeds ↔ (p,u)∈diamondSeeds
    have forward : ∀ z∈diamondSeeds, (Horizontal.point 0 z.1,Horizontal.point 0 z.2)∈diamondSeeds := by decide +kernel
    refine ⟨fun m => ?_,forward (p,u)⟩
    simpa using forward (Horizontal.point 0 p,Horizontal.point 0 u) m
  · intro p
    apply Bool.eq_iff_iff.mpr
    change decide (_ ∧ _ ∧ _ ∧ _ ∧ Horizontal.point 0 p∉oldSites)=true ↔
      decide (_ ∧ _ ∧ _ ∧ _ ∧ p∉oldSites)=true
    simp only [decide_eq_true_eq,oldSym]
    have one : (Horizontal.point 0 p).1+(Horizontal.point 0 p).2=p.1-p.2 := by dsimp [Horizontal.point]; ring
    have two : (Horizontal.point 0 p).1-(Horizontal.point 0 p).2=p.1+p.2 := by dsimp [Horizontal.point]; ring
    rw [one,two]
    tauto
  · intro e; rfl

theorem diamondReflection (d : ℤ) (t : ℕ) :
    Horizontal.Edges 0 (run (diamond d) t).edges ∧
      Horizontal.Records 0 (run (diamond d) t).live :=
  Horizontal.runSym (diamondSymmetric d) t
end ToothpickGrowth.DiamondPortal

/-! ## The rear and roofs of each axial chamber -/

namespace ToothpickGrowth.DiamondPortal
namespace DiamondRouterFacts
end DiamondRouterFacts
open DiamondRouterFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def axialChart (s : Seed) (p : Point) : Point := (2*(s.r:ℤ)-4+p.1,s.y+p.2)

/-- Every lit source on an even east column physically installs both
forward diagonals, whether or not their targets are admitted as new tips. -/
theorem eastDiagonals {d : ℤ} (wide : 4≤d) {t : ℕ} {y Y : ℤ} (even : t%2=0)
    (cap : (t:ℤ)+|y|<d-2) (on : pascal ((t+1)/2+1) y≠0) (up : Y=y-1 ∨ Y=y+1) :
    mkEdge ((t:ℤ),y) ((t:ℤ)+1,Y)∈accepted (diamond d) (t+1) (run (diamond d) t) := by
  have val:=physicalEastClosed d wide t y
  have lit : eastTip d t y := by
    by_contra no
    rw [if_pos cap] at val
    exact on (val.symm.trans (by simp [truth,no]))
  have near:= (eastNeighbor d t Y ((t:ℤ),y)).mpr ⟨rfl,lit,by simpa [nextHeight,even] using up⟩
  have edge:=(neighbor_mk (fun _ => acceptedCanon) _ _).mp near
  exact mk_swap _ _ ▸ edge

/-- All axial-hole rear and roof diagonals are installed at the physical
column of their target, whenever the starting point is below the D cap. -/
theorem axialRoofBorn (d : ℤ) (wide : 4≤d) (s : Seed) (early : 2 ≤ s.r) {a b : Point}
    (seam : sideDiagonal (2*s.H) a b)
    (gate : (axialChart s a).1+|(axialChart s a).2|<d-2) :
    ∃ t : ℕ, (t:ℤ)=(axialChart s b).1 ∧ mkEdge (axialChart s a) (axialChart s b)∈(run (diamond d) t).edges := by
  obtain ⟨x,y⟩:=a
  obtain ⟨X,Y⟩:=b
  change 2*(s.r:ℤ)-4+x+|s.y+y|<d-2 at gate
  have done (t : ℕ) (time : (t:ℤ)=2*(s.r:ℤ)-4+x) (delta : X=x+1) (even : t%2=0)
      (lit : pascal ((t+1)/2+1) (s.y+y)≠0) (sign : Y=y-1 ∨ Y=y+1) :
      ∃ n : ℕ, (n:ℤ)=(axialChart s (X,Y)).1 ∧
        mkEdge (axialChart s (x,y)) (axialChart s (X,Y))∈(run (diamond d) n).edges := by
    refine ⟨t+1,by dsimp [axialChart]; omega,Finset.mem_union_right _ ?_⟩
    have hit:=eastDiagonals (d:=d) (t:=t) (y:=s.y+y) (Y:=s.y+Y) wide even
      (by omega) lit (by omega)
    dsimp [axialChart]
    rwa [time,show 2*(s.r:ℤ)-4+x+1=2*(s.r:ℤ)-4+X by omega] at hit
  rcases seam with ⟨zero,low,high,odd,one,vert⟩|⟨low,high,next,ev,roof⟩
  · change x=0 at zero; change X=1 at one
    change 0<y at low; change y<2*(s.H:ℤ) at high; change y%2=1 at odd
    let t:=2*s.r-4
    apply done t (by dsimp [t]; omega) (by omega) (by dsimp [t]; omega) _ vert
    rw [show (t+1)/2+1=s.r-1 by dsimp [t]; omega]
    exact rearLives s y low high odd
  · change 1≤x at low; change x≤2*(s.H:ℤ) at high; change X=x+1 at next; change x%2=0 at ev
    let j:=(x/2-1).toNat
    have jc : (j:ℤ)=x/2-1 := by dsimp [j]; omega
    have under : j<s.H := by omega
    let t:=2*(s.r+j)-2
    have lit:=lipRows s j under
    apply done t (by dsimp [t]; omega) next (by dsimp [t]; omega)
    · rw [show (t+1)/2+1=s.r+j by dsimp [t]; omega]
      rcases roof with ⟨lo,_⟩|⟨lo,_⟩
      · change y=(x-1)/2 at lo
        rw [show s.y+y=s.y+j by omega]; exact lit.1
      · change y=2*(s.H:ℤ)-(x-1)/2 at lo
        rw [show s.y+y=s.y+2*s.H-j by omega]; exact lit.2
    · rcases roof with ⟨lo,top⟩|⟨lo,top⟩
      · change y=(x-1)/2 at lo; change Y=x/2 at top; omega
      · change y=2*(s.H:ℤ)-(x-1)/2 at lo; change Y=2*(s.H:ℤ)-x/2 at top; omega

end ToothpickGrowth.DiamondPortal

/-! ## Signed parents of eastern axial jets -/

namespace ToothpickGrowth.DiamondPortal
namespace DiamondRouterFacts
end DiamondRouterFacts
open DiamondRouterFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
end ToothpickGrowth.DiamondPortal

/-! ## The first departure from all leading faces -/

namespace ToothpickGrowth.DiamondPortal
namespace DiamondRouterFacts
end DiamondRouterFacts
open DiamondRouterFacts
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open Diamond (supportSum)

/-- The union of the three moving extremal faces of the two-seed pulse. -/
def onHull (t : ℕ) (p : Point) : Prop :=
  p.1=t ∨ p.1+p.2=supportSum t ∨ p.1-p.2=supportSum t

inductive Descends (d : ℤ) : ℕ → Point → ℕ → Point → Prop where
  | self (t : ℕ) (p : Point) : Descends d t p t p
  | next {start : ℕ} {root : Point} {t : ℕ} {p q : Point}
      (before : Descends d start root t p)
      (arrival : (q,p)∈(run (diamond d) (t+1)).live) : Descends d start root (t+1) q

/-- Any non-extremal active record descends from an actual physical move
that left all three faces. The source's complete incoming record is
retained, so its permitted turn can be read without assuming a picture. -/
theorem firstDeparture {d : ℤ} {t : ℕ} {p u : Point} (tip : (p,u)∈(run (diamond d) t).live)
    (behind : ¬onHull t p) :
    ∃ s : ℕ, s<t ∧ ∃ q a v : Point,
      (q,a)∈(run (diamond d) s).live ∧ onHull s q ∧
      (v,q)∈(run (diamond d) (s+1)).live ∧ ¬onHull (s+1) v ∧
      (v.1-q.1,v.2-q.2)∈branchDirs (q.1-a.1,q.2-a.2) ∧ Descends d (s+1) v t p := by
  induction t generalizing p u with
  | zero =>
    change (p,u)∈diamondSeeds at tip
    simp [diamondSeeds] at tip
    rcases tip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact False.elim (behind (Or.inl rfl))
  | succ t ih =>
    obtain ⟨v,prev,move⟩:=diamondParent d t tip
    by_cases front : onHull t u
    · exact ⟨t,by omega,u,v,p,prev,front,tip,behind,move,Descends.self _ _⟩
    · obtain ⟨s,bound,q,a,w,start,top,first,off,dir,trace⟩:=ih prev front
      exact ⟨s,by omega,q,a,w,start,top,first,off,dir,trace.next tip⟩

private def DiamondRouterFacts.lowerPoint (p : Point) : Point := (p.1,-p.2)

private theorem DiamondRouterFacts.lowerHeading {d : ℤ} {t : ℕ} {p u : Point} (tip : (p,u)∈(run (diamond d) t).live)
    (atMax : p.1-p.2=supportSum t) :
    if t%2=0 then p=(u.1+1,u.2) ∨ p=(u.1,u.2-1) else p=(u.1+1,u.2-1) := by
  cases t with
  | zero =>
    change (p,u)∈diamondSeeds at tip; simp [diamondSeeds] at tip
    rcases tip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t =>
    obtain ⟨v,old,_⟩:=diamondParent d t tip
    have prev:=(allDiamondTips d t old).1.2.2
    have dir:=(allDiamondTips d (t+1) tip).2.1
    have pb : (lowerPoint u).1+(lowerPoint u).2 ≤ supportSum t := by
      unfold lowerPoint supportSum; dsimp; omega
    have pt : onUpper (t+1) (lowerPoint p) := by
      unfold onUpper lowerPoint; dsimp; omega
    have hd : AxialChamber.heading (t+1) ((lowerPoint p).1-(lowerPoint u).1)
        ((lowerPoint p).2-(lowerPoint u).2) := by
      unfold AxialChamber.heading at dir ⊢
      dsimp [lowerPoint]; split at dir <;> rename_i time <;> simp [time] <;> omega
    have arrow:=(upperArrow pb hd pt).2
    unfold stepUpper at arrow
    by_cases even : t%2=0
    · have odd : (t+1)%2≠0 := by omega
      simp only [if_pos even] at arrow
      rw [if_neg odd]
      obtain ⟨h,v⟩:=Prod.mk.inj arrow
      exact Prod.ext h (by dsimp [lowerPoint] at v; omega)
    · have ev : (t+1)%2=0 := by omega
      simp only [if_neg even] at arrow
      rw [if_pos ev]
      rcases arrow with h|h
      · left; exact Prod.ext (by have h1:=congrArg Prod.fst h; exact h1) (by have:=congrArg Prod.snd h; dsimp [lowerPoint] at this; omega)
      · right; exact Prod.ext (by have h1:=congrArg Prod.fst h; exact h1) (by have:=congrArg Prod.snd h; dsimp [lowerPoint] at this; omega)

private theorem DiamondRouterFacts.eastApproach {d : ℤ} {t : ℕ} {p u : Point} (live : (p,u)∈(run (diamond d) t).live)
    (east : p.1=t) :
    p.1=u.1+1 ∧ (if t%2=0 then p.2=u.2 else p.2=u.2+1 ∨ p.2=u.2-1) := by
  cases t with
  | zero =>
    change (p,u)∈diamondSeeds at live; simp [diamondSeeds] at live
    rcases live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t =>
    have a:=eastArrival d t live (by push_cast at east; exact east)
    refine ⟨by push_cast at east; omega,?_⟩
    split at a <;> rename_i time <;> simp [time] at * <;> tauto

/-- The first genuine delayed move is an inward vertical turn from an odd
east clock, or an inward diagonal from one of the two even slant clocks. -/
theorem departureType {d : ℤ} {t : ℕ} {p u q : Point} (live : (p,u)∈(run (diamond d) t).live)
    (top : onHull t p) (turn : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2))
    (left : ¬onHull (t+1) q) :
    (p.1=t ∧ t%2=1 ∧ q.1=p.1 ∧ (q.2=p.2-1 ∨ q.2=p.2+1)) ∨
    (p.1+p.2=supportSum t ∧ t%2=0 ∧
      (q=(p.1+1,p.2-1) ∨ q=(p.1-1,p.2+1))) ∨
    (p.1-p.2=supportSum t ∧ t%2=0 ∧
      (q=(p.1+1,p.2+1) ∨ q=(p.1-1,p.2-1))) := by
  have offE : q.1≠(t+1:ℕ) := fun h => left (Or.inl h)
  have offU : q.1+q.2≠supportSum (t+1) := fun h => left (Or.inr (Or.inl h))
  have offL : q.1-q.2≠supportSum (t+1) := fun h => left (Or.inr (Or.inr h))
  rcases top with e|upper|lower
  · left
    obtain ⟨x,head⟩:=eastApproach live e
    by_cases ev : t%2=0
    · rw [if_pos ev] at head
      simp [branchDirs,head,show p.1-u.1=1 by omega] at turn; omega
    · rw [if_neg ev] at head
      have y : p.2-u.2≠0 := by omega
      simp [branchDirs,show p.1-u.1=1 by omega,y] at turn
      exact ⟨e,by omega,by omega,by omega⟩
  · right; left
    have head:=upperHeading live upper
    by_cases ev : t%2=0
    · rw [if_pos ev] at head
      refine ⟨upper,ev,?_⟩
      rcases head with h|h <;> rw [h] at turn ⊢ upper <;>
        simp [branchDirs] at turn <;> unfold supportSum at * <;> obtain ⟨x,y⟩:=q <;> simp only [Prod.mk.injEq] <;> dsimp at * <;> omega
    · rw [if_neg ev] at head
      rw [head] at turn upper
      simp [branchDirs] at turn
      unfold supportSum at *; dsimp at *; omega
  · right; right
    have head:=lowerHeading live lower
    by_cases ev : t%2=0
    · rw [if_pos ev] at head
      refine ⟨lower,ev,?_⟩
      rcases head with h|h <;> rw [h] at turn ⊢ lower <;>
        simp [branchDirs] at turn <;> unfold supportSum at * <;> obtain ⟨x,y⟩:=q <;> simp only [Prod.mk.injEq] <;> dsimp at * <;> omega
    · rw [if_neg ev] at head
      rw [head] at turn lower
      simp [branchDirs] at turn
      unfold supportSum at *; dsimp at *; omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.Room.Oblique (fromRoom)
open ToothpickGrowth.DiamondPortal

/-- The lower half of the diamond uses a translation alone. -/
def origin (H : ℕ) : Point := (2,(H:ℤ)+2)
def place (H : ℕ) (p : Point) := Shift.put (origin H) p
def gate (H : ℕ) (p : Point) : Prop := -4<p.1+p.2 ∧ p.1-p.2<(H:ℤ)
def wing (p : Point) : Prop := p.1+2*p.2≤ -4
def interior (H : ℕ) (p : Point) : Prop := gate H p ∧ wing p

theorem coordinates (H : ℕ) (p : Point) :
    interior H p ↔ (H:ℤ)<(place H p).1+(place H p).2 ∧ (place H p).1<(place H p).2 ∧
      inWing (fromRoom H (place H p)) := by
  dsimp [interior,gate,wing,place,origin,Shift.put,inWing,fromRoom];omega

theorem allowDiamond {H : ℕ} (hp : 2≤H) {p : Point} (inn : interior H p) :
    (diamond ((H:ℤ)+2)).allowed p=true := by
  rcases p with ⟨x,y⟩
  dsimp [interior,gate,wing] at inn
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) =true
  apply decide_eq_true;refine ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;omega,?_⟩
  simp [oldSites];omega
theorem diamondInitiallyVacant {H : ℕ} {p : Point} (inn : interior H p) :
    p∉vertices oldCross ∧ ∀ u,(p,u)∉diamondSeeds := by
  rcases p with ⟨x,y⟩
  dsimp [interior,gate,wing] at inn
  constructor
  · intro occ
    obtain ⟨e,ec,atP⟩:=Finset.mem_biUnion.mp occ
    obtain ⟨z,zz,ew⟩:=Finset.mem_biUnion.mp ec
    simp only [Finset.mem_insert,Finset.mem_singleton] at zz ew atP
    rcases zz with rfl|rfl <;> rcases ew with rfl|rfl|rfl <;>
      norm_num [mkEdge,ptLe] at atP <;> omega
  · intro u recd;simp [diamondSeeds] at recd;omega

/-- Original oblique static walls cannot touch the exterior's open
domain. Its very first near-lip ghost (0,H+1) is included. -/
theorem parentInitiallyVacant {H : ℕ} (hp : 2≤H) {p : Point} (inn : interior H p) :
    place H p ∉vertices (obRear H∪obRoofs H) := by
  intro occ
  obtain ⟨e,w,atP⟩:=Finset.mem_biUnion.mp occ
  have chooseWall {S : Finset Edge} (v:e∈S) : place H p∈vertices S := Finset.mem_biUnion.mpr ⟨e,v,atP⟩
  have dat:=(coordinates H p).mp inn
  rcases Finset.mem_union.mp w with back|roof
  · obtain ⟨i,_,u⟩:=Finset.mem_biUnion.mp back
    simp only [Finset.mem_insert,Finset.mem_singleton] at u atP
    rcases u with rfl|rfl <;>
      first | (rcases mk_cases _ _ with l|l <;> rw [l] at atP <;> dsimp at atP <;>
        rcases atP with eq|eq <;> rw [eq] at dat <;> dsimp at dat <;> omega)
  · have b:=staticRoof (chooseWall roof)
    dsimp [frontSite,place,Shift.put,origin] at b
    dsimp [interior,gate,wing] at inn
    omega

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.DiamondPortal

def placedDiamond (H : ℕ) := Shift.script (origin H) (diamond ((H:ℤ)+2))
end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.DiamondPortal
namespace SlantRunsFacts
end SlantRunsFacts
open SlantRunsFacts
open ToothpickGrowth.Room.Primary

private theorem SlantRunsFacts.ordinary (p q : ℕ) : bin (p+q) (p:ℤ)=cell p q := by
  unfold bin cell
  congr 1
  omega

private theorem SlantRunsFacts.natPlanar (p q : ℕ) : planar p q=signed (p+q) p := by
  unfold planar
  rw [if_neg (by omega),show ((p:ℤ)+q).toNat=p+q by omega]

theorem parityLookup (p q : ℕ) :
    planar (2*p:ℕ) (2*q:ℕ)=cell p q ∧
    planar (2*p+1:ℕ) (2*q:ℕ)=cell (p+2) q ∧
    planar (2*p:ℕ) (2*q+1:ℕ)=cell (p+1) q ∧
    planar (2*p+1:ℕ) (2*(q+1)+1:ℕ)=cell (p+2) q := by
  obtain ⟨a,_,c,d⟩:=motif (p+q) (p:ℤ)
  have b:=(motif (p+q+2) (p:ℤ)).2.1
  repeat rw [natPlanar]
  constructor
  · rw [show 2*p+2*q=2*(p+q) by omega]
    push_cast
    exact a.trans (ordinary p q)
  constructor
  · rw [show 2*p+1+2*q=2*(p+q)+1 by omega]
    push_cast
    rw [d,show p+q+2=p+2+q by omega]
    exact ordinary (p+2) q
  constructor
  · rw [show 2*p+(2*q+1)=2*(p+q)+1 by omega]
    push_cast
    rw [c,show p+q+1=p+1+q by omega]
    exact ordinary (p+1) q
  · rw [show 2*p+1+(2*(q+1)+1)=2*(p+q+2) by omega]
    push_cast
    rw [b,show p+q+2=p+2+q by omega]
    exact ordinary (p+2) q

private theorem SlantRunsFacts.binAbove (n : ℕ) (i : ℤ) (far : (n:ℤ) < i) : bin n i=0 := by
  induction n generalizing i with
  | zero =>
    change (if 2*i-0=0 then (1:ZMod 2) else 0)=0
    rw [if_neg (by omega)]
  | succ n ih =>
    rw [binStep,ih i (by omega),ih (i-1) (by omega),add_zero]

theorem firstRowOdd (p : ℕ) : planar (2*p+1:ℕ) 1=0 := by
  rw [show (1:ℤ)=((1:ℕ):ℤ) by rfl,natPlanar,show 2*p+1+1=2*(p+1) by omega]
  push_cast
  rw [(motif (p+1) (p:ℤ)).2.1]
  apply binAbove
  omega
/-- The row indexed by twice an odd number has only two possible nonzero
congruence classes modulo four. -/
theorem twiceOddRow (q i : ℕ) (odd : q%2=1) (res : 2 ≤ i%4) :
    planar i (2*q:ℕ)=0 := by
  let a:=i/4
  let b:=q/2
  have qi : q=2*b+1 := by dsimp [b]; omega
  have ii : i=2*(2*a+1) ∨ i=2*(2*a+1)+1 := by dsimp [a]; omega
  rcases ii with h|h
  · rw [h,(parityLookup (2*a+1) q).1,qi,oddOdd]
  · rw [h,(parityLookup (2*a+1) q).2.1,qi,show 2*a+1+2=2*(a+1)+1 by omega,oddOdd]

/-- On an even scale H, a coarse row consists of an occupied half-block
followed by a vacant half-block. -/
theorem coarseBlock (h u v s : ℕ) (hs : s < 2*2^h) :
    cell ((2*2^h)*u+s) ((2*v+1)*2^h) =
      if s < 2^h then cell u v else 0 := by
  let H : ℕ := 2^h
  have hp : 0 < H := by dsimp [H]; positivity
  rw [stripe]
  change (if ((2*H)*u+s)/H%2=0 then cell (((2*H)*u+s)/(H*2)) v else 0) = _
  rw [show (2*H)*u=H*(2*u) by ring, ←Nat.div_div_eq_div_mul, Nat.mul_add_div hp]
  by_cases small : s<H
  · rw [Nat.div_eq_of_lt small, if_pos small]
    simp
  · have eq : s/H=1 := by
      apply Nat.div_eq_of_lt_le <;> simp <;> omega
    rw [eq,if_neg small]
    simp

/-- Split a signed even row into periods of length 4H, with a three-place
offset. The fine support in one period has a central run and two singletons.
This describes every row with positive even 2-adic half-height. -/
theorem decoratedBlock (h u v r i : ℕ) (wide : 2 ≤ 2^h)
    (endp : r < 4*2^h) (atCol : i+3=4*2^h*u+r) :
    planar i (2*((2*v+1)*2^h):ℕ) =
      if r=0 ∨ (2 ≤ r ∧ r < 2*2^h) ∨ r=2*2^h+1 then cell u v else 0 := by
  let H : ℕ := 2^h
  let T := (2*H)*u
  let p:=i/2
  change 2 ≤ H at wide
  change r < 4*H at endp
  have addr : i+3=2*T+r := by
    dsimp [T,H]; rw [atCol]; ring
  rcases (show i=2*p ∨ i=2*p+1 by dsimp [p]; omega) with even|odd
  · rw [even,(parityLookup p ((2*v+1)*2^h)).1]
    by_cases one : r=1
    · have up : 0<u := by
        by_contra! hz
        obtain rfl : u=0 := by omega
        simp [T] at addr
        omega
      have prev : (2*H)*u=(2*H)*(u-1)+2*H := by
        rw [←Nat.mul_succ,show (u-1).succ=u by omega]
      have pe : p=(2*H)*(u-1)+(2*H-1) := by
        change i+3=2*((2*H)*u)+r at addr
        rw [prev] at addr
        omega
      rw [pe,coarseBlock h (u-1) v (2*H-1) (by change 2*H-1<2*H; omega),
        if_neg (by change ¬ 2*H-1<H; omega),if_neg (by change ¬ (r=0 ∨ (2 ≤ r ∧ r<2*H) ∨ r=2*H+1); omega)]
    · let s:=(r-3)/2
      have pe : p=T+s := by dsimp [s]; omega
      have se : s < 2*H := by dsimp [s]; omega
      rw [pe,coarseBlock h u v s se]
      congr 1
      apply propext
      change (s < H) ↔ (r=0 ∨ (2 ≤ r ∧ r<2*H) ∨ r=2*H+1)
      dsimp [s]; omega
  · rw [odd,(parityLookup p ((2*v+1)*2^h)).2.1]
    let s:=r/2
    have pe : p+2=T+s := by dsimp [s]; omega
    have se : s < 2*H := by dsimp [s]; omega
    rw [pe,coarseBlock h u v s se]
    congr 1
    apply propext
    change (s < H) ↔ (r=0 ∨ (2 ≤ r ∧ r<2*H) ∨ r=2*H+1)
    dsimp [s]; omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.Room.Frozen.Mirror
namespace MirrorObliqueFacts
end MirrorObliqueFacts
open MirrorObliqueFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem MirrorObliqueFacts.rearSym (w : ℕ) : Edges (obRear w) := by
  constructor <;> intro e m <;> obtain ⟨i,hi,edge⟩:=Finset.mem_biUnion.mp m
  · rcases Finset.mem_insert.mp edge with eq|eq
    · subst e; exact canon_mk _ _
    · obtain rfl:=Finset.mem_singleton.mp eq; exact canon_mk _ _
  · let j:=w-1-i
    have bound:=Finset.mem_range.mp hi
    have jc : (j:ℤ)=(w:ℤ)-1-i := by dsimp [j]; omega
    have jj : (w:ℤ)-1-j=i := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),?_⟩
    rcases Finset.mem_insert.mp edge with eq|eq
    · rw [eq,flipMk]
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.swap_prod_mk]
      right; rw [jj,jc]
    · rw [Finset.mem_singleton.mp eq,flipMk]
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.swap_prod_mk]
      left; rw [jj,jc]

private theorem MirrorObliqueFacts.roofsSym (w : ℕ) : Edges (obRoofs w) := by
  constructor <;> intro e m <;> obtain ⟨i,hi,edge⟩:=Finset.mem_biUnion.mp m
  · rcases Finset.mem_insert.mp edge with eq|eq
    · subst e; exact canon_mk _ _
    · obtain rfl:=Finset.mem_singleton.mp eq; exact canon_mk _ _
  · apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,?_⟩
    rcases Finset.mem_insert.mp edge with eq|eq
    · rw [eq,flipMk]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    · rw [Finset.mem_singleton.mp eq,flipMk]
      exact Finset.mem_insert_self _ _

structure Inlets (J : Finset (Point × Point)) : Prop where
  paired : Records J
  source : NoAxis J
  proper : Proper J
  short : ShortLive J

theorem obliqueInlets (w t : ℕ) : Inlets (obJets w t) := by
  by_cases on : 3≤t ∧ t≤2*w ∧ t%2=1
  · let p:=obLip w (t-1)
    let q:Point:=(p.1+1,p.2-1)
    have side : p.1<p.2 := by dsimp [p,obLip]; omega
    have eq : obJets w t={(p,q),(p.swap,q.swap)} := by simp [obJets,on,p,q]
    rw [eq]
    constructor <;> intro v u hit <;>
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hit <;>
      rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    · exact Finset.mem_insert_self _ _
    · omega
    · exact ne_of_gt side
    · intro e; have := congrArg Prod.fst e; dsimp [q] at this; omega
    · intro e; have := congrArg Prod.snd e; dsimp [q] at this; omega
    · dsimp [q,Adjacent]; omega
    · dsimp [q,Adjacent]; omega
  · simp only [obJets,if_neg on]
    constructor <;> intro p u m <;> simp at m

theorem Inlets.keep {J : Finset (Point × Point)} (j : Inlets J) (P : Point→Bool)
    (symm : ∀ p, P p.swap=P p) :
    Inlets (J.filter fun z => P z.1) := by
  constructor <;> intro p u hit <;> obtain ⟨inc,ok⟩:=Finset.mem_filter.mp hit
  · exact Finset.mem_filter.mpr ⟨j.paired _ _ inc,(symm p).trans ok⟩
  · exact j.source _ _ inc
  · exact j.proper _ _ inc
  · exact j.short _ _ inc

theorem Inlets.edges {J : Finset (Point × Point)} (j : Inlets J) : Edges (unoriented J) := by
  constructor <;> intro e m <;> obtain ⟨⟨p,q⟩,inc,rfl⟩:=Finset.mem_image.mp m
  · exact canon_mk _ _
  · rw [flipMk]
    exact Finset.mem_image.mpr ⟨(p.swap,q.swap),j.paired _ _ inc,rfl⟩

theorem Inlets.noLoops {J : Finset (Point × Point)} (j : Inlets J) : NoLoops (unoriented J) := by
  intro e m
  obtain ⟨⟨p,q⟩,inc,rfl⟩:=Finset.mem_image.mp m
  rcases mk_cases p q with h|h <;> rw [h]
  · exact j.proper _ _ inc
  · exact Ne.symm (j.proper _ _ inc)

theorem Inlets.noLine {J : Finset (Point × Point)} (j : Inlets J) : NoLineEdge (unoriented J) := by
  intro p q pa qa m
  obtain ⟨⟨v,u⟩,inc,eq⟩:=Finset.mem_image.mp m
  rcases in_mk_edge eq with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact j.source _ _ inc pa
  · exact j.source _ _ inc qa

theorem Inlets.small {J : Finset (Point × Point)} (j : Inlets J) : Short (unoriented J) := by
  intro e m
  obtain ⟨⟨p,q⟩,inc,rfl⟩:=Finset.mem_image.mp m
  rcases mk_cases p q with h|h <;> rw [h]
  · exact j.short _ _ inc
  · have := j.short _ _ inc
    unfold Adjacent at *; dsimp; omega

/-- Filtering unoriented relevant jets agrees exactly with keeping only the
directed nozzles in the strict positive half-plane, including the last pair
which emits a single common link crossing the symmetry diagonal. -/
theorem Inlets.directedHalf {J : Finset (Point × Point)} (j : Inlets J) :
    (unoriented J).filter Visible = unoriented (J.filter fun z => z.1.2<z.1.1) := by
  ext e
  constructor
  · intro m
    obtain ⟨edge,vis⟩:=Finset.mem_filter.mp m
    obtain ⟨⟨p,q⟩,tip,eq⟩:=Finset.mem_image.mp edge
    by_cases pos : p.2<p.1
    · exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨tip,pos⟩,eq⟩
    have neg : p.1<p.2 := lt_of_le_of_ne (by omega) (j.source p q tip)
    have same : q=p.swap:=crossesByReflection (j.short p q tip) neg (eq ▸ vis)
    refine Finset.mem_image.mpr ⟨(p.swap,q.swap),Finset.mem_filter.mpr ⟨j.paired _ _ tip,neg⟩,?_⟩
    change mkEdge p.swap q.swap=e
    rw [←eq,same]; exact mk_swap _ _
  · intro m
    obtain ⟨⟨p,q⟩,tip,eq⟩:=Finset.mem_image.mp m
    obtain ⟨inc,pos⟩:=Finset.mem_filter.mp tip
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,q),inc,eq⟩,?_⟩
    rw [←eq]; exact (visibleMk p q).mpr (Or.inl pos)

def cutRoom (w : ℕ) (P : Point→Bool) : Script where
  walls:=(oblique w).walls
  jetsAt t:=unoriented ((obJets w t).filter fun z => P z.1)
  allowed:=P

/-- Includes every longitudinal cut x+y<C and the entire oblique room. -/
theorem halfOblique (w : ℕ) (P : Point→Bool) (symm : ∀ p, P p.swap=P p) (t : ℕ) :
    let s:=cutRoom w P
    NoAxis (run s t).live ∧ HalfFits (run s t) (run (half s) t) := by
  let s:=cutRoom w P
  have inlet (n : ℕ) := (obliqueInlets w n).keep P symm
  have spec : Symmetric s :=
    ⟨(rearSym w).union (roofsSym w),fun n => (inlet n).edges,by intro p u m; simp [s,cutRoom] at m,
      symm,by intros; rfl⟩
  have clean : CleanScript s :=
    ⟨by intro p u m; simp [s,cutRoom] at m,fun n => (inlet n).noLoops⟩
  have small : ShortLive s.seeds := by intro p u m; simp [s,cutRoom] at m
  have off : NoAxis s.seeds := by intro p u m; simp [s,cutRoom] at m
  exact ⟨axisSterile spec clean off (fun n => (inlet n).noLine) t,
    exactHalf spec clean off (fun n => (inlet n).noLine) small (fun n => (inlet n).small) t⟩

end ToothpickGrowth.Room.Frozen.Mirror
end

section

namespace ToothpickGrowth.DiamondPortal
namespace SmallObliqueFacts
end SmallObliqueFacts
open SmallObliqueFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open ToothpickGrowth.Room.Frozen.Mirror

private theorem SmallObliqueFacts.pascalReflection (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

theorem signedWall (i : ℤ) : planar i (i+3)=0 := by
  unfold planar
  split
  · rfl
  · rename_i pos
    have cast : (((i+(i+3)).toNat:ℕ):ℤ)=i+(i+3) := by omega
    rw [signedIsReflected,show 2*i-((i+(i+3)).toNat:ℤ)-1= -4 by omega]
    unfold Diamond.reflected
    change pascal _ (-3)+pascal _ 3=0
    rw [pascalReflection,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

/-- Both transverse lips of a signed maximal Pascal run avoid the physical
mirror. It follows that the mirror is strictly clear of the entire room,
strictly beyond it, or exactly on its symmetry axis. -/
theorem transverseTrichotomy (a q : ℤ) (w : ℕ) (after : (w:ℤ) ≤ a+q)
    (first : planar (a-1) q=0) (last : planar (a+w) q=0)
    (run : ∀ i, a ≤ i → i < a+w → planar i q=1) :
    let c:=q-a-w-3
    c < -(w:ℤ) ∨ c=0 ∨ (w:ℤ)<c := by
  dsimp
  by_contra! bad
  obtain ⟨lower,nonzero,upper⟩:=bad
  by_cases side : q-a-w-3<0
  · have lit:=run (q-3) (by omega) (by omega)
    have zero:=signedWall (q-3)
    rw [show q-3+3=q by omega,lit] at zero
    exact one_ne_zero zero
  · let k:=(q-a-w-3).toNat
    have cast : (k:ℤ)=q-a-w-3 := by dsimp [k]; omega
    have lit:=(planarTriangle a q w after first last run k (by omega) (by omega)).2.1
    rw [show q-(k:ℤ)=a+w+3 by omega,signedWall] at lit
    exact zero_ne_one lit

private theorem SmallObliqueFacts.smallEndpoint (w t : ℕ) (width : w≤3) {e : Edge} (jet : e∈unoriented (obJets w t)) :
    ∀ p∈({e.1,e.2}:Finset Point), p∈vertices (oblique w).walls ∨ p.1=p.2 := by
  by_cases active : 3≤t ∧ t≤2*w ∧ t%2=1
  · have last : t≤6 := by omega
    interval_cases w <;> interval_cases t <;> first
      | omega
      | exact (by decide +kernel :
          ∀ e∈unoriented (obJets _ _), ∀ p∈({e.1,e.2}:Finset Point),
            p∈vertices (oblique _).walls ∨ p.1=p.2) e jet
  · simp [obJets,active,unoriented] at jet

/-- None of the interstitial widths 2,4,6 ever has a fresh record. This
continues to hold under any symmetric longitudinal/source cap. -/
theorem interstitialSilent (w : ℕ) (width : w≤3) (P : Point→Bool) (symm : ∀ p, P p.swap=P p) (t : ℕ) :
    (run (cutRoom w P) t).live=∅ := by
  let s:=cutRoom w P
  have closed (n : ℕ) : s.walls⊆(run s n).edges := by
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih => exact ih.trans Finset.subset_union_left
  induction t with
  | zero => rfl
  | succ t ih =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨p,u⟩ m
    let z:=run s t
    let add:=accepted s (t+1) z
    obtain ⟨fresh,_,_,mem⟩:=memArrivals.mp m
    change u∈neighbors add p at mem
    obtain ⟨e,hit,ends⟩:=(neighbor_iff _ _ _).mp mem
    have raw:=acceptedOffer hit
    change (run (cutRoom w P) t).live=∅ at ih
    have em : e∈s.jetsAt (t+1) := by
      rcases Finset.mem_union.mp raw with source|j
      · change e∈(run (cutRoom w P) t).live.biUnion _ at source
        rw [ih] at source; simp at source
      · exact j
    obtain ⟨z,j,eq⟩:=Finset.mem_image.mp em
    have plain : e∈unoriented (obJets w (t+1)) :=
      Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp j).1,eq⟩
    have endpoint : p∈({e.1,e.2}:Finset Point) := by
      rcases ends with ⟨a,_⟩|⟨_,b⟩
      · exact Finset.mem_insert.mpr (Or.inl a.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr b.symm))
    rcases smallEndpoint w _ width plain p endpoint with wall|axis
    · obtain ⟨a,ae,ap⟩:=Finset.mem_biUnion.mp wall
      exact fresh (Finset.mem_biUnion.mpr ⟨a,closed t ae,ap⟩)
    · exact (halfOblique w P symm (t+1)).1 p u m axis
end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace SignedBoundaryFacts
end SignedBoundaryFacts
open SignedBoundaryFacts
open ToothpickGrowth.Room ToothpickGrowth.Room.Primary

private theorem SignedBoundaryFacts.binLow (n : ℕ) (i : ℤ) (neg : i < 0) : bin n i=0 := by
  induction n generalizing i with
  | zero =>
    change (if 2*i-0=0 then (1:ZMod 2) else 0)=0
    exact if_neg (by omega)
  | succ n ih => rw [binStep,ih i neg,ih (i-1) (by omega),add_zero]

private theorem SignedBoundaryFacts.binHigh (n : ℕ) (i : ℤ) (hi : (n:ℤ) < i) : bin n i=0 := by
  induction n generalizing i with
  | zero =>
    change (if 2*i-0=0 then (1:ZMod 2) else 0)=0
    exact if_neg (by omega)
  | succ n ih => rw [binStep,ih i (by omega),ih (i-1) (by omega),add_zero]

private theorem SignedBoundaryFacts.binNat (i j : ℕ) : bin (i+j) i=cell i j := by
  unfold bin cell; congr 1; omega

theorem firstCell (v : ℕ) : cell 0 v=1 := by
  rw [←binNat]
  simp only [Nat.zero_add,Nat.cast_zero]
  induction v with
  | zero => decide
  | succ n ih => rw [binStep,ih,binLow n _ (by norm_num),add_zero]

theorem outsideQuadrant (i j : ℤ) (absent : i < -3 ∨ j < 0) : planar i j=0 := by
  unfold planar
  split
  · rfl
  · rename_i pos
    have eq : (((i+j).toNat:ℕ):ℤ)=i+j := by omega
    unfold signed
    rcases absent with col|row
    · rw [binLow _ _ (by omega),binLow _ _ (by omega),add_zero]
    · rw [binHigh _ _ (by omega),binHigh _ _ (by omega),add_zero]
/-- The three signed columns before the ordinary Pascal quadrant are
literally the first three columns of the reflected seed's ordinary array. -/
theorem leftFringe (i j : ℕ) (before : i < 3) :
    planar ((i:ℤ)-3) ((j:ℤ)+3)=cell i j := by
  unfold planar
  rw [if_neg (by omega),show (((i:ℤ)-3)+((j:ℤ)+3)).toNat=i+j by omega]
  unfold signed
  rw [binLow _ _ (by omega),zero_add,show (i:ℤ)-3+3=i by omega,binNat]

private theorem SignedBoundaryFacts.mirrorBin (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

theorem planarMirror (i j : ℤ) : planar (j-3) (i+3)=planar i j := by
  unfold planar
  rw [show j-3+(i+3)=i+j by ring]
  split
  · rfl
  · rename_i active
    have cast : (((i+j).toNat:ℕ):ℤ)=i+j := by omega
    rw [signedIsReflected,signedIsReflected]
    unfold Diamond.reflected
    rw [show 2*(j-3)-((i+j).toNat:ℤ)-1+1= -(2*i-((i+j).toNat:ℤ)-1+7) by omega,
      show 2*(j-3)-((i+j).toNat:ℤ)-1+7= -(2*i-((i+j).toNat:ℤ)-1+1) by omega,
      mirrorBin,mirrorBin,add_comm]

private theorem SignedBoundaryFacts.negativeLarge (n : ℕ) :
    planar (-3) (4*(n:ℤ)+4)=1 ∧ planar (-2) (4*(n:ℤ)+4)=0 ∧ planar (-1) (4*(n:ℤ)+4)=1 := by
  have a:=leftFringe 0 (4*n+1) (by decide)
  have b:=leftFringe 1 (4*n+1) (by decide)
  have c:=leftFringe 2 (4*n+1) (by decide)
  push_cast at a b c
  rw [show 4*(n:ℤ)+1+3=4*n+4 by ring] at a b c
  have s : 4*n+1=2*(2*n)+1 := by omega
  rw [firstCell] at a
  rw [s,show 1=2*0+1 by decide,oddOdd] at b
  rw [s,evenOdd 1 (2*n),oddEven 0 n,firstCell] at c
  exact ⟨a,b,c⟩

/-- Complete four-H period with signed column indexing, including all
three extended fringe columns used by a transposed upper-face emitter. -/
theorem signedDecorated (h u v r : ℕ) (i : ℤ) (wide : 2 ≤ 2^h)
    (endp : r < 4*2^h) (atCol : i+3=((4*2^h*u+r:ℕ):ℤ)) :
    planar i (2*((2*v+1)*2^h):ℕ) =
      if r=0 ∨ (2 ≤ r ∧ r < 2*2^h) ∨ r=2*2^h+1 then cell u v else 0 := by
  by_cases pos : 0 ≤ i
  · have eq : (i.toNat:ℤ)=i := by omega
    rw [←eq]
    exact decoratedBlock h u v r i.toNat wide endp (by omega)
  · have uz : u=0 := by
      by_contra! up
      have hu:=Nat.mul_le_mul_left (4*2^h) (show 1 ≤ u by omega)
      rw [Nat.mul_one] at hu
      omega
    subst u
    simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_ofNat] at atCol
    have hp : 0 < h := by
      by_contra! k
      obtain rfl : h=0 := by omega
      simp at wide
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
    let m:=(2*v+1)*2^b
    have mp : 0 < m := by dsimp [m]; positivity
    obtain ⟨n,ne⟩:=Nat.exists_eq_succ_of_ne_zero mp.ne'
    have scale : 2*((2*v+1)*2^(b+1))=4*n+4 := by
      calc 2*((2*v+1)*2^(b+1))=4*m := by dsimp [m]; rw [pow_succ]; ring
           _=4*n+4 := by rw [ne]; omega
    rw [scale]
    push_cast
    have fringe:=negativeLarge n
    have rr : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases rr with hr|hr|hr
    · have ci : i= -3 := by omega
      rw [ci,fringe.1,if_pos (Or.inl hr),firstCell]
    · have ci : i= -2 := by omega
      rw [ci,fringe.2.1,if_neg (by omega)]
    · have ci : i= -1 := by omega
      rw [ci,fringe.2.2,if_pos (Or.inr (Or.inl ⟨by omega,by omega⟩)),firstCell]

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondOuterLipFacts
end DiamondOuterLipFacts
open DiamondOuterLipFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem DiamondOuterLipFacts.edgeBin (n : ℕ) : pascal n (-(n:ℤ))=1 := by
  have value:=firstCell n
  simpa [cell] using value

private theorem DiamondOuterLipFacts.lowerLit (d : ℤ) (wide : 4≤d) (t : ℕ)
    (gate : (t:ℤ)+((t+1)/2:ℕ)+1<d-2) :
    eastTip d t (-(((t+1)/2+1:ℕ):ℤ)) := by
  have hit:=physicalEastClosed d wide t (-(((t+1)/2+1:ℕ):ℤ))
  rw [if_pos (by rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]; omega),edgeBin] at hit
  by_contra no; rw [truth,if_neg no] at hit; exact zero_ne_one hit

/-- The lower outer east ray has a known oriented tip at every admitted
tick, including the negative incoming stub at tick zero. -/
theorem lowerRimRecord (d : ℤ) (wide : 4≤d) (t : ℕ)
    (cap : (t:ℤ)+((t+1)/2:ℕ)+1<d-2) :
    (((t:ℤ),-(((t+1)/2+1:ℕ):ℤ)),((t:ℤ)-1,-((t/2+1:ℕ):ℤ)))∈(run (diamond d) t).live := by
  have hot:=lowerLit d wide t cap
  cases t with
  | zero => change ((0,-1),(-1,-1))∈diamondSeeds; decide
  | succ t =>
    obtain ⟨u,tip⟩:=hot
    have earlier:=lowerLit d wide t (by omega)
    let y:ℤ:= -(((t+1+1)/2+1:ℕ):ℤ)
    let v:Point:=((t:ℤ),-(((t+1)/2+1:ℕ):ℤ))
    have parent:=(eastNeighbor d t y v).mpr
      ⟨rfl,earlier,by dsimp [nextHeight,y,v]; split <;> omega⟩
    obtain ⟨fresh,yes,one,_⟩:=memArrivals.mp tip
    refine memArrivals.mpr ⟨fresh,yes,one,?_⟩
    simpa [y,v] using parent

/-- No link was previously installed entirely within the new easternmost
column. This covers the same-column cardinal departures that feed the two
exterior sectors along this rim. -/
theorem unusedColumnLink (d : ℤ) (t : ℕ) {p q : Point} (pa : p.1=t) (qb : q.1=t) :
    mkEdge p q∉(run (diamond d) t).edges := by
  cases t with
  | zero =>
    intro m
    have bounds : ∀ e∈oldCross, e.1.1<0 ∧ e.2.1<0 := by decide +kernel
    have loc:=bounds _ m
    rcases mk_cases p q with eq|eq <;> rw [eq] at loc <;> dsimp at loc <;> omega
  | succ t =>
    intro m
    rcases Finset.mem_union.mp m with past|add
    · have old:=fullEnvelope d t past
      rcases mk_cases p q with eq|eq <;> rw [eq] at old <;> dsimp [eastBound] at old <;> omega
    · obtain ⟨v,u,z,tip,_,eq⟩:=offersDiamond.mp (Mirror.acceptedOffer add)
      have pastBound:=(allDiamondTips d t tip).1.1
      rcases in_mk_edge eq with ⟨l,_⟩|⟨l,_⟩ <;> rw [l] at pastBound <;> omega

theorem lowerRimTurns (d : ℤ) (wide : 4≤d) (s : ℕ) (cap : 3*(s:ℤ)+3<d-2) :
    let p : Point := (2*(s:ℤ)+1,-(s:ℤ)-2)
    mkEdge p (p.1+1,p.2)∈accepted (diamond d) (2*s+1+1) (run (diamond d) (2*s+1)) ∧
    mkEdge p (p.1,p.2-1)∈accepted (diamond d) (2*s+1+1) (run (diamond d) (2*s+1)) := by
  let p : Point:=(2*(s:ℤ)+1,-(s:ℤ)-2)
  let u : Point:=(2*(s:ℤ),-(s:ℤ)-1)
  have tip : (p,u)∈(run (diamond d) (2*s+1)).live := by
    have o:=lowerRimRecord d wide (2*s+1) (by push_cast; omega)
    have pEq : (((2*s+1:ℕ):ℤ),-(((2*s+1+1)/2+1:ℕ):ℤ))=p := by dsimp [p]; apply Prod.ext <;> dsimp <;> omega
    have uEq : (((2*s+1:ℕ):ℤ)-1,-(((2*s+1)/2+1:ℕ):ℤ))=u := by dsimp [u]; apply Prod.ext <;> dsimp <;> omega
    rwa [pEq,uEq] at o
  have unit : p.1-u.1=1 ∧ p.2-u.2= -1 := by dsimp [p,u]; omega
  have emit (z : Point) (delta : (z.1-p.1,z.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) :
      mkEdge p z∈offers (diamond d) (2*s+1+1) (run (diamond d) (2*s+1)) :=
    offersDiamond.mpr ⟨p,u,z,tip,delta,rfl⟩
  constructor
  · apply eastAccept
    have off:=emit (p.1+1,p.2) (by simp [branchDirs,unit.1,unit.2])
    simpa [p] using off
  · have off:=emit (p.1,p.2-1) (by simp [branchDirs,unit.1,unit.2])
    have plain : isDiag (mkEdge p (p.1,p.2-1))=false := by simp [diag_mk]
    have free := unusedColumnLink d (2*s+1) (p:=p) (q:=(p.1,p.2-1))
      (by dsimp [p]) (by dsimp [p])
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨off,rfl,free,fun h => Bool.false_ne_true (plain.symm.trans h.1)⟩,fun h => Bool.false_ne_true (plain.symm.trans h.1)⟩

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
namespace ObliqueWingPortsFacts
end ObliqueWingPortsFacts
open ObliqueWingPortsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.DiamondPortal

private theorem ObliqueWingPortsFacts.hist {s : Script} {i j : ℕ} (le : i≤j) : (run s i).edges⊆(run s j).edges := by
  induction j,le using Nat.le_induction with
  | base=>exact fun _ x=>x
  | succ _ _ ih=>exact ih.trans Finset.subset_union_left
/-- Occupied lower diamond lip records occur at a unique clock, both at
the positive-clock sites and the time-zero seed on the old rear. -/
theorem diamondRimTime {H t : ℕ} (big : 4≤H) {p u : Point}
    (lit : (p,u)∈(run (diamond ((H:ℤ)+2)) t).live) (lo : 0≤p.1)
    (yy : p.2= -((p.1+1)/2+1)) (perm : p.1-p.2<(H:ℤ)) : p.1=(t:ℤ) := by
  let n:=p.1.toNat
  have nc : (n:ℤ)=p.1 := Int.toNat_of_nonneg lo
  have cap : (n:ℤ)+((n+1)/2:ℕ)+1<((H:ℤ)+2)-2 := by omega
  have mark:=lowerRimRecord ((H:ℤ)+2) (by omega) n cap
  have same : (((n:ℤ),-(((n+1)/2+1:ℕ):ℤ)):Point)=p := Prod.ext nc (by dsimp;omega)
  rw [same] at mark
  have upto:=(allDiamondTips _ t lit).1.1
  by_contra diff
  cases t with
  | zero=>omega
  | succ t=>
    have previous : n≤t := by omega
    rcases tipOld _ n mark with old|initial
    · obtain ⟨e,mem,site⟩:=Finset.mem_biUnion.mp old
      exact (memArrivals.mp lit).1 (Finset.mem_biUnion.mpr ⟨e,hist previous mem,site⟩)
    · exact (diamondRecords lit).2.2.2.2 initial

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
namespace ObliqueWingGhostFacts
end ObliqueWingGhostFacts
open ObliqueWingGhostFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary ToothpickGrowth.DiamondPortal

private theorem ObliqueWingGhostFacts.walls {s : Script} (t : ℕ) : s.walls⊆(run s t).edges := by
  induction t with
  | zero=>exact fun _ h=>h
  | succ _ ih=>exact ih.trans Finset.subset_union_left

/-- The apparent extra lattice point just outside the oblique top left
corner cannot ever emit in its translated diamond. The only two
possible incoming rays cross the diagonal walls already at clock zero. -/
theorem diamondGhost (d : ℤ) (t : ℕ) (u : Point) : (((-2,-1),u):Point×Point)∉(run (diamond d) t).live := by
  intro lit
  cases t with
  | zero=>simp [run,initial,diamond,diamondSeeds] at lit
  | succ t=>
    obtain ⟨v,prior,_⟩:=diamondParent d t lit
    have near:=(allDiamondTips d (t+1) lit).2.1
    change AxialChamber.heading (t+1) (-2-u.1) (-1-u.2) at near
    have unit : -3≤u.1 ∧ u.1≤ -1 ∧ -2≤u.2 ∧ u.2≤0 := by dsimp [AxialChamber.heading] at near;omega
    have possibles : u=(-3,0) ∨ u=(-1,-2) := by
      cases t with
      | zero=>change (u,v)∈diamondSeeds at prior;simp [diamondSeeds] at prior <;> rcases prior with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp at unit <;> omega
      | succ t=>
        have ⟨sum,_,_,_,nostart⟩:=diamondRecords prior
        have moved : u≠(-2,-1) := by
          rintro rfl
          dsimp [AxialChamber.heading] at near; split at near <;> omega
        rcases u with ⟨x,y⟩
        dsimp at unit
        obtain ⟨xl,xr,yl,yr⟩:=unit
        interval_cases x <;> interval_cases y
        all_goals first | decide | exact (nostart (by decide)).elim | exact (moved rfl).elim | (exfalso;dsimp at sum;omega)
    have canon : ∀ e∈accepted (diamond d) (t+1) (run (diamond d) t),mkEdge e.1 e.2=e := by
      intro e add;obtain ⟨p,u,q,_,_,rfl⟩:=offersDiamond.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1;exact canon_mk _ _
    have edge:=(neighbor_mk canon _ _).mp (memArrivals.mp lit).2.2.2
    have veto:=(Finset.mem_filter.mp (Finset.mem_filter.mp edge).1).2.2.2
    rcases possibles with rfl|rfl
    · exact veto ⟨by decide,walls t (by decide : oppDiag (mkEdge (-2,-1) (-3,0))∈oldCross)⟩
    · exact veto ⟨by decide,walls t (by decide : oppDiag (mkEdge (-2,-1) (-1,-2))∈oldCross)⟩

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondAxialBirthFacts
end DiamondAxialBirthFacts
open DiamondAxialBirthFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def axialGate (d : ℤ) (p : Point) : Prop := p.1+|p.2|<d-2

def FirstColumn (d : ℤ) (p : Point) : Prop :=
  ∃ n : ℕ, (n:ℤ)=p.1 ∧ (p∈vertices (run (diamond d) n).edges ∨ p∈oldSites)

private theorem DiamondAxialBirthFacts.earlierSeen {s : Script} {p : Point} {n t : ℕ} (inc : n ≤ t)
    (hit : p∈vertices (run s n).edges) : p∈vertices (run s t).edges := by
  induction t,inc using Nat.le_induction with
  | base => exact hit
  | succ t _ ih =>
    obtain ⟨e,old,ends⟩:=Finset.mem_biUnion.mp ih
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_union_left _ old,ends⟩

theorem liveAtColumn {d : ℤ} {p u : Point} {t : ℕ} (tip : (p,u)∈(run (diamond d) t).live)
    (first : FirstColumn d p) : p.1=t := by
  obtain ⟨n,clock,old⟩:=first
  have bound:=(allDiamondTips d t tip).1.1
  by_contra sep
  cases t with
  | zero => omega
  | succ t =>
    rcases old with earlier|seed
    · exact (memArrivals.mp tip).1 (earlierSeen (by omega : n≤t) earlier)
    · exact (diamondRecords tip).2.2.2.2 seed

private theorem DiamondAxialBirthFacts.eastLand {d : ℤ} (wide : 4≤d) {s : Seed} (rp : 2 ≤ s.r) {a b : Point}
    (rim : sideDiagonal (2*s.H) a b) (gate : axialGate d (axialChart s b)) :
    FirstColumn d (axialChart s b) := by
  have earlier : axialGate d (axialChart s a) := by
    dsimp [axialGate,axialChart] at *
    rw [abs_eq_max_neg] at gate ⊢
    rcases rim with ⟨_,_,_,_,_,sign⟩|⟨_,_,_,_,lip⟩ <;> omega
  obtain ⟨n,tick,edge⟩:=axialRoofBorn d wide s rp rim earlier
  refine ⟨n,tick,Or.inl (Finset.mem_biUnion.mpr ⟨_,edge,?_⟩)⟩
  rcases mk_cases (axialChart s a) (axialChart s b) with eq|eq <;> rw [eq] <;> simp

theorem firstAxialWall {d : ℤ} (wide : 4≤d) (s : Seed) (rp : 2 ≤ s.r) (p : Point)
    (wall : sideVertex (2*s.H) p) (gate : axialGate d (axialChart s p)) : FirstColumn d (axialChart s p) := by
  obtain ⟨x,y⟩:=p
  have hp : 0 < s.H := by dsimp [Seed.H]; positivity
  let n:=(2*(s.r:ℤ)-4+x).toNat
  have hit (nonneg : 0 ≤ 2*(s.r:ℤ)-4+x)
      (lit : pascal ((n+1)/2+1) (s.y+y)≠0) : FirstColumn d (axialChart s (x,y)) := by
    have nc : (n:ℤ)=2*(s.r:ℤ)-4+x := by dsimp [n]; omega
    have bound : (n:ℤ)+|s.y+y| < d-2 := nc ▸ gate
    have row:=physicalEastClosed d wide n (s.y+y)
    rw [if_pos bound] at row
    have hot : eastTip d n (s.y+y) := by by_contra no; rw [show truth (eastTip d n (s.y+y))=0 by simp [truth,no]] at row; exact lit row.symm
    obtain ⟨u,tip⟩:=hot
    refine ⟨n,nc,?_⟩
    have pos : ((n:ℤ),s.y+y)=axialChart s (x,y) := by rw [nc]; rfl
    exact pos ▸ tipOld d n tip
  rcases wall with ⟨yl,yh,row⟩|⟨xl,xh,lip⟩
  · change 0≤y at yl; change y≤2*(s.H:ℤ) at yh; change x=1-y%2 at row
    by_cases odd : y%2=1
    · apply hit (by omega)
      rw [show (n+1)/2+1=s.r-1 by dsimp [n]; omega]
      exact rearLives s y (by omega) (by omega) odd
    · let j:=if y=0 then 1 else y-1
      apply eastLand wide rp (a:=(0,j)) _ gate
      left; dsimp [j]; split <;> omega
  · change 1≤x at xl; change x≤2*(s.H:ℤ)+1 at xh
    change y=(x-1)/2 ∨ y=2*(s.H:ℤ)-(x-1)/2 at lip
    by_cases endp : x=2*(s.H:ℤ)+1
    · apply eastLand wide rp (a:=(x-1,y-1)) _ gate
      right; dsimp; omega
    · let k:=((x-1)/2).toNat
      have kc : (k:ℤ)=(x-1)/2 := by dsimp [k]; omega
      have lit:=lipRows s k (by omega)
      apply hit (by omega)
      rw [show (n+1)/2+1=s.r+k by dsimp [n]; omega]
      rcases lip with l|l
      · rw [show s.y+y=s.y+k by omega]; exact lit.1
      · rw [show s.y+y=s.y+2*s.H-k by omega]; exact lit.2

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondAxialGeometryFacts
end DiamondAxialGeometryFacts
open DiamondAxialGeometryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def axisEligible (s : Seed) (d : ℤ) (p : Point) := axialGate d (axialChart s p)
def axisInterior (s : Seed) (d : ℤ) (p : Point) := sideInside (2*s.H) p ∧ axisEligible s d p
def axisWatch (s : Seed) (d : ℤ) := AcceptedReplay.Watch (axisInterior s d) (axisEligible s d) (Frozen.axial s.H).walls

private theorem DiamondAxialGeometryFacts.westwardGate (s : Seed) (d : ℤ) {p q : Point} (x : p.1≤q.1) (y : p.2=q.2)
    (allow : axisEligible s d q) : axisEligible s d p := by
  unfold axisEligible axialGate axialChart at allow ⊢; dsimp at *; rw [y]; omega

private theorem DiamondAxialGeometryFacts.sideForward {s : Seed} {a b : Point} (seam : sideDiagonal (2*s.H) a b) : a.1+1=b.1 := by
  rcases seam with l|r <;> omega

/-- A watched opposing diagonal of either axial roof or its zigzag rear is
installed in the real diamond early enough to forbid a crossing at every
clock, even when a different corner of its unit cell lies beyond a crop. -/
theorem axialOpposing (s : Seed) (rp : 2 ≤ s.r) (d : ℤ) (wide : 4≤d) (t : ℕ) (p q : Point)
    (allow : (axisEligible s d p ∧ axisEligible s d q) ∨
      (axisEligible s d (p.1,q.2) ∧ axisEligible s d (q.1,p.2)))
    (seam : sideDiagonal (2*s.H) (p.1,q.2) (q.1,p.2) ∨ sideDiagonal (2*s.H) (q.1,p.2) (p.1,q.2))
    (diag : p.1≠q.1 ∧ p.2≠q.2) :
    mkEdge (axialChart s p) (axialChart s q)∉accepted (diamond d) (t+1) (run (diamond d) t) := by
  let c:Point:=(p.1,q.2)
  let b:Point:=(q.1,p.2)
  have gate : ∃ n, mkEdge (axialChart s c) (axialChart s b)∈(run (diamond d) n).edges := by
    rcases seam with seg|seg
    · have src : axisEligible s d c := by
        rcases allow with a|a
        · apply westwardGate s d (p:=c) (q:=q) _ rfl a.2; have a1:=sideForward seg; dsimp [c,b] at *; omega
        · exact a.1
      obtain ⟨n,_,e⟩:=axialRoofBorn d wide s rp seg src; exact ⟨n,e⟩
    · have src : axisEligible s d b := by
        rcases allow with a|a
        · apply westwardGate s d (p:=b) (q:=p) _ rfl a.1; have a1:=sideForward seg; dsimp [c,b] at *; omega
        · exact a.2
      obtain ⟨n,_,e⟩:=axialRoofBorn d wide s rp seg src; exact ⟨n,mk_swap _ _ ▸ e⟩
  intro hit
  obtain ⟨n,e⟩:=gate
  have dd : isDiag (mkEdge (axialChart s p) (axialChart s q))=true := by
    rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne]; dsimp [axialChart]; omega
  have forbidden:=Oblique.noFuture (k:=n) hit dd
  rw [opp_mk] at forbidden; exact forbidden e

theorem axialWatchShape {s : Seed} {d : ℤ} {p q : Point}
    (watch : axisWatch s d (mkEdge p q)) (adj : Adjacent p q) :
    ((axisEligible s d p ∧ axisEligible s d q) ∨
      (axisEligible s d (p.1,q.2) ∧ axisEligible s d (q.1,p.2))) ∧
      (sideInside (2*s.H) p ∨ sideInside (2*s.H) q) := by
  rcases watch.2.2 with direct|⟨dgn,cross⟩
  · rw [AcceptedReplay.Direct] at direct
    rcases mk_cases p q with eq|eq <;> rw [eq] at direct <;> dsimp only at direct
    · exact ⟨Or.inl ⟨direct.1,direct.2.1⟩,direct.2.2.imp And.left And.left⟩
    · exact ⟨Or.inl ⟨direct.2.1,direct.1⟩,(direct.2.2.imp And.left And.left).symm⟩
  · rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at dgn
    rw [AcceptedReplay.Direct,opp_mk] at cross
    let c : Point:=(p.1,q.2)
    let b : Point:=(q.1,p.2)
    change axisEligible s d (mkEdge c b).1 ∧ axisEligible s d (mkEdge c b).2 ∧
      (axisInterior s d (mkEdge c b).1 ∨ axisInterior s d (mkEdge c b).2) at cross
    have data : (axisEligible s d c ∧ axisEligible s d b) ∧
        (sideInside (2*s.H) c ∨ sideInside (2*s.H) b) := by
      rcases mk_cases c b with eq|eq <;> rw [eq] at cross <;> dsimp only at cross
      · exact ⟨⟨cross.1,cross.2.1⟩,cross.2.2.imp And.left And.left⟩
      · exact ⟨⟨cross.2.1,cross.1⟩,(cross.2.2.imp And.left And.left).symm⟩
    refine ⟨Or.inr data.1,?_⟩
    have ev : (2*(s.H:ℤ))%2=0 := by omega
    have dg : c.1≠b.1 ∧ c.2≠b.2 := ⟨dgn.1,dgn.2.symm⟩
    have ad : Adjacent c b := by dsimp [c,b,Adjacent] at *; omega
    have ad' : Adjacent b c := by dsimp [c,b,Adjacent] at *; omega
    have cases : sideInside (2*s.H) p ∨ sideInside (2*s.H) q ∨
        sideDiagonal (2*s.H) p q ∨ sideDiagonal (2*s.H) q p := by
      rcases data.2 with new|new
      · have eq:=sideOtherCorners ev new ad' dg.1.symm dg.2.symm
        change sideInside (2*s.H) q ∨ sideInside (2*s.H) p ∨ sideDiagonal (2*s.H) q p ∨ sideDiagonal (2*s.H) p q at eq
        tauto
      · exact sideOtherCorners ev new ad dg.1 dg.2
    rcases cases with inP|inQ|wall|wall
    · exact Or.inl inP
    · exact Or.inr inQ
    · exact False.elim (watch.2.1 (sideWallDiag wall))
    · exact False.elim (watch.2.1 (mk_swap _ _ ▸ sideWallDiag wall))

end ToothpickGrowth.DiamondPortal

namespace ToothpickGrowth.DiamondPortal
namespace DiamondAxialGeometryFacts
end DiamondAxialGeometryFacts
open DiamondAxialGeometryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem DiamondAxialGeometryFacts.hotEast {d : ℤ} (wide : 4≤d) (t : ℕ) (y : ℤ)
    (cap : (t:ℤ)+|y|<d-2) (lit : pascal ((t+1)/2+1) y≠0) : eastTip d t y := by
  have value:=physicalEastClosed d wide t y
  rw [if_pos cap] at value
  by_contra off
  rw [truth,if_neg off] at value
  exact lit value.symm

private theorem DiamondAxialGeometryFacts.verticalAtOdd (d : ℤ) (wide : 4≤d) (t : ℕ) (y b : ℤ) (even : t%2=0)
    (unit : b=1 ∨ b= -1) (cap : (t:ℤ)+1+|y| < d-2)
    (lit : pascal ((t+1+1)/2+1) y≠0) (prev : pascal ((t+1)/2+1) (y-b)≠0) :
    mkEdge ((t:ℤ)+1,y) ((t:ℤ)+1,y+b)∈offers (diamond d) (t+1+1) (run (diamond d) (t+1)) := by
  let p:Point:=((t:ℤ)+1,y)
  let u:Point:=((t:ℤ),y-b)
  have prior:=hotEast wide t (y-b) (by rw [abs_eq_max_neg] at cap ⊢; omega) prev
  have curr:=hotEast wide (t+1) y (by push_cast; exact cap) lit
  obtain ⟨v,iv⟩:=curr
  have current : (p,v)∈(run (diamond d) (t+1)).live := by simpa only [Nat.cast_add,Nat.cast_one,p] using iv
  have old : u∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) p := by
    apply (eastNeighbor d t y u).mpr
    exact ⟨rfl,prior,by dsimp [u,nextHeight]; rw [if_pos even]; omega⟩
  obtain ⟨fresh,allowed,one,_⟩:=memArrivals.mp current
  have input : (p,u)∈(run (diamond d) (t+1)).live := memArrivals.mpr ⟨fresh,allowed,one,old⟩
  apply offersDiamond.mpr
  refine ⟨p,u,((t:ℤ)+1,y+b),input,?_,rfl⟩
  dsimp [p,u]; simp [branchDirs,show y-(y-b)=b by ring,show b≠0 by omega]

/-- The two nominal vertical axial nozzles are physically offered if their
launch sites are admitted. This includes the full and one-sided far cuts. -/
theorem eastWallEmit (d : ℤ) (wide : 4≤d) (s : Seed) (rp : 2 ≤ s.r) (t : ℕ)
    (p q : Point) (port : (p,q)∈axialJets s.H (t+1)) (gate : axialGate d (axialChart s p)) :
    mkEdge (axialChart s p) (axialChart s q)∈offers (diamond d) (2*s.r-4+t+1) (run (diamond d) (2*s.r-4+t)) := by
  unfold axialJets at port
  split at port
  next valid =>
    let a:=(t+1)/2-1
    have ap : 0 < a := by dsimp [a]; omega
    have aw : a < s.H := by dsimp [a]; omega
    have time : t=2*a+1 := by dsimp [a]; omega
    let n:=2*s.r-4+t-1
    have even : n%2=0 := by dsimp [n]; omega
    have clock : 2*s.r-4+t=n+1 := by dsimp [n]; omega
    have row : (n+1+1)/2+1=s.r+a := by dsimp [n]; omega
    have old : (n+1)/2+1=s.r+(a-1) := by dsimp [n]; omega
    have upper:=lipRows s a aw
    have prior:=lipRows s (a-1) (by omega)
    have delta : (((t+1:ℕ):ℤ)/2-1)=(a:ℤ) := by dsimp [a]; omega
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at port
    have send (y b : ℤ) (sign : b=1 ∨ b= -1) (hot : pascal (s.r+a) y≠0)
        (was : pascal (s.r+(a-1)) (y-b)≠0)
        (src : axialChart s p=((n:ℤ)+1,y)) (dst : axialChart s q=((n:ℤ)+1,y+b)) :
        mkEdge (axialChart s p) (axialChart s q)∈offers (diamond d) (2*s.r-4+t+1) (run (diamond d) (2*s.r-4+t)) := by
      have cc : (n:ℤ)+1+|y| < d-2 := by rw [src] at gate; exact gate
      rw [src,dst,clock]; exact verticalAtOdd d wide n y b even sign cc (row ▸ hot) (old ▸ was)
    rcases port with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply send (s.y+a) 1 (by omega) upper.1
      · convert prior.1 using 2 <;> omega
      all_goals dsimp [axialChart,n]; apply Prod.ext <;> dsimp <;> omega
    · apply send (s.y+2*s.H-a) (-1) (by omega) upper.2
      · convert prior.2 using 2 <;> omega
      all_goals dsimp [axialChart,n]; apply Prod.ext <;> dsimp <;> omega
  next => simp at port

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondAxialPortsFacts
end DiamondAxialPortsFacts
open DiamondAxialPortsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def axialStart (s : Seed) : ℕ := 2*s.r-4

theorem axialStamp (s : Seed) (rp : 2 ≤ s.r) :
    (axialStart s:ℤ)=2*(s.r:ℤ)-4 ∧ (axialStart s)%2=0 := by dsimp [axialStart]; omega

private theorem DiamondAxialPortsFacts.axialHeading {d : ℤ} {t : ℕ} {p u : Point}
    (live : (p,u)∈(run (diamond d) t).live) (east : p.1=t) :
    p.1-u.1=1 ∧ (if t%2=0 then p.2-u.2=0 else p.2-u.2=1 ∨ p.2-u.2= -1) := by
  cases t with
  | zero =>
    change (p,u)∈diamondSeeds at live; simp only [diamondSeeds,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at live
    rcases live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t =>
    have arr:=eastArrival d t live (by omega)
    refine ⟨by omega,?_⟩
    split at arr <;> rename_i ck <;> simp [ck] at * <;> omega

/-- At the first odd local column a vertical step towards an internal rear
row would point backwards along one of its known incoming diagonals. -/
private theorem DiamondAxialPortsFacts.rearInput (d : ℤ) (wide : 4≤d) (s : Seed) (rp : 2 ≤ s.r)
    (y Y : ℤ) (even : y%2=0) (lo : 0<Y) (hi : Y<2*(s.H:ℤ))
    (step : Y=y-1 ∨ Y=y+1)
    (gate : axialGate d (axialChart s (1,y)))
    : ((axialStart s,s.y+Y):Point)∈neighbors (accepted (diamond d) (axialStart s+1)
      (run (diamond d) (axialStart s))) (axialChart s (1,y)) := by
  have base:=axialStamp s rp
  have rear:=rearLives s Y lo hi (by omega)
  have wall:=eastDiagonals (d:=d) (t:=axialStart s) (y:=s.y+Y) (Y:=s.y+y) wide base.2
    (by dsimp [axialGate,axialChart] at gate; rw [abs_eq_max_neg] at gate ⊢; omega)
    (by rw [show (axialStart s+1)/2+1=s.r-1 by dsimp [axialStart]; omega]; exact rear) (by omega)
  let a : Point:=(axialStart s,s.y+Y)
  let p:=axialChart s (1,y)
  have place : ((axialStart s:ℤ)+1,s.y+y)=p := by dsimp [p,axialChart]; rw [base.1]
  rw [place] at wall
  have near : a∈neighbors (accepted (diamond d) (axialStart s+1) (run (diamond d) (axialStart s))) p :=
    (neighbor_mk (fun _=>acceptedCanon) _ _).mpr (mk_swap _ _ ▸ wall)
  exact near

private theorem DiamondAxialPortsFacts.noRearTurn (d : ℤ) (wide : 4≤d) (s : Seed) (rp : 2 ≤ s.r)
    (y Y : ℤ) (u : Point) (even : y%2=0) (lo : 0<Y) (hi : Y<2*(s.H:ℤ))
    (step : Y=y-1 ∨ Y=y+1)
    (gate : axialGate d (axialChart s (1,y)))
    (tip : (axialChart s (1,y),u)∈(run (diamond d) (axialStart s+1)).live)
    (move : (0,Y-y)∈branchDirs ((axialChart s (1,y)).1-u.1,(axialChart s (1,y)).2-u.2)) : False := by
  have base:=axialStamp s rp
  have rear:=rearLives s Y lo hi (by omega)
  have wall:=eastDiagonals (d:=d) (t:=axialStart s) (y:=s.y+Y) (Y:=s.y+y) wide base.2
    (by dsimp [axialGate,axialChart] at gate; rw [abs_eq_max_neg] at gate ⊢; omega)
    (by rw [show (axialStart s+1)/2+1=s.r-1 by dsimp [axialStart]; omega]; exact rear) (by omega)
  let a : Point:=(axialStart s,s.y+Y)
  let p:=axialChart s (1,y)
  have place : ((axialStart s:ℤ)+1,s.y+y)=p := by dsimp [p,axialChart]; rw [base.1]
  rw [place] at wall
  have near : a∈neighbors (accepted (diamond d) (axialStart s+1) (run (diamond d) (axialStart s))) p :=
    (neighbor_mk (fun _=>acceptedCanon) _ _).mpr (mk_swap _ _ ▸ wall)
  obtain ⟨_,_,one,prior⟩:=memArrivals.mp tip
  obtain ⟨v,unique⟩:=Finset.card_eq_one.mp one
  rw [unique,Finset.mem_singleton] at prior near
  have same : u=a := prior.trans near.symm
  rw [same] at move
  have dx : (axialChart s (1,y)).1-a.1=1 := by dsimp [axialChart,a]; omega
  have dy : (axialChart s (1,y)).2-a.2=y-Y := by dsimp [axialChart,a]; ring
  rw [dx,dy] at move
  simp [branchDirs,show y-Y≠0 by omega] at move; omega

set_option maxHeartbeats 1600000 in
theorem axialWallEntry (d : ℤ) (wide : 4≤d) (s : Seed) (rp : 2 ≤ s.r) (t : ℕ)
    (p q u : Point) (wall : sideVertex (2*s.H) p) (gate : axialGate d (axialChart s p))
    (tip : (axialChart s p,u)∈(run (diamond d) (axialStart s+t)).live)
    (turn : (q.1-p.1,q.2-p.2)∈branchDirs ((axialChart s p).1-u.1,(axialChart s p).2-u.2))
    (inside : sideInside (2*s.H) q) : (p,q)∈axialJets s.H (t+1) := by
  obtain ⟨x,y⟩:=p; obtain ⟨X,Y⟩:=q
  have front:=liveAtColumn tip (firstAxialWall wide s rp _ wall gate)
  have base:=axialStamp s rp
  have xt : x=t := by dsimp [axialChart] at front; omega
  have head:=axialHeading tip front
  have original:=turn
  rw [head.1] at turn
  by_cases even : t%2=0
  · rw [if_pos (by omega)] at head
    simp [branchDirs,head.2] at turn; dsimp [sideInside,sideVertex] at *; omega
  rw [if_neg (by omega)] at head
  have nz : (axialChart s (x,y)).2-u.2≠0 := by omega
  simp only [branchDirs,Int.reduceEq,if_false,nz,List.mem_cons,List.not_mem_nil,or_false] at turn
  simp only [Prod.mk.injEq,Prod.fst,Prod.snd] at turn
  by_cases first : t=1
  · subst t
    obtain xx : x=1 := by omega
    subst x
    have bb : 0≤y ∧ y≤2*(s.H:ℤ) ∧ y%2=0 := by dsimp [sideVertex] at wall; omega
    dsimp [sideInside] at inside
    have mid : y=0 ∨ y=2*(s.H:ℤ) := by
      by_contra! interior
      have inputM:=rearInput d wide s rp y (y-1) bb.2.2 (by omega) (by omega) (Or.inl rfl) gate
      have inputP:=rearInput d wide s rp y (y+1) bb.2.2 (by omega) (by omega) (Or.inr rfl) gate
      obtain ⟨z,one⟩:=Finset.card_eq_one.mp (memArrivals.mp tip).2.2.1
      norm_num only [Nat.cast_one] at one
      rw [one,Finset.mem_singleton] at inputM inputP
      have clash:=congrArg Prod.snd (inputM.trans inputP.symm); dsimp at clash; omega
    have dxy : X=1 ∧ (Y=y-1 ∨ Y=y+1) := by omega
    apply False.elim
    apply noRearTurn d wide s rp y Y u bb.2.2 (by omega) (by omega) dxy.2 gate tip
    simpa only [dxy.1,Nat.cast_one,sub_self] using original
  have side : 1≤x ∧ x≤2*(s.H:ℤ)+1 ∧ (y=(x-1)/2 ∨ y=2*(s.H:ℤ)-(x-1)/2) := by
    dsimp [sideVertex] at wall; omega
  dsimp [sideInside] at inside
  have live : 4≤t+1 ∧ t+1≤2*s.H ∧ (t+1)%2=0 := by omega
  simp only [axialJets,if_pos live,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  push_cast
  omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondEmittersFacts
end DiamondEmittersFacts
open DiamondEmittersFacts
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open Diamond (supportSum)

def upperPt (i j : ℤ) : Point := (2*i+j,1+i+2*j)
def ne (p : Point) : Point := (p.1+1,p.2+1)

private theorem DiamondEmittersFacts.truthIff {P Q : Prop} (h : truth P=truth Q) : P ↔ Q := by
  by_cases p : P <;> by_cases q : Q <;> simp_all [truth]

private theorem DiamondEmittersFacts.truthOne {P : Prop} : truth P=1 ↔ P := by by_cases h : P <;> simp [truth,h]

theorem midLit {d : ℤ} (wide : 4≤d) (r : ℕ) {v : Point} (upper : onUpper (2*r) v)
    (clear : supportSum (2*r+1)<d-2) : litAt d (2*r+1) (ne v) ↔ litAt d (2*r) v := by
  apply truthIff
  have next : onUpper (2*r+1) (ne v) := by unfold onUpper supportSum at *; dsimp [ne]; omega
  have prior : supportSum (2*r)<d-2 := by unfold supportSum at *; omega
  rw [physicalSlant d wide _ _ next,physicalSlant d wide _ _ upper,
    Diamond.slantClosed,Diamond.slantClosed,if_pos clear,if_pos prior]
  have times : (2*r+1)/2=(2*r)/2 := by omega
  simp [times,ne]

private theorem DiamondEmittersFacts.twoClockParent {d : ℤ} (wide : 4≤d) (r : ℕ) {v p : Point}
    (early : onUpper (2*r) v) (late : onUpper (2*r+1+1) p)
    (clear : supportSum (2*r+1)<d-2) (arrow : stepUpper (2*r+1) (ne v) p) :
    (p,ne v)∈(run (diamond d) (2*r+1+1)).live ↔
      litAt d (2*r+1+1) p ∧ litAt d (2*r) v := by
  have mid : onUpper (2*r+1) (ne v) := by unfold onUpper supportSum at *; dsimp [ne]; omega
  constructor
  · intro tip
    obtain ⟨u,prev,_⟩:=diamondParent d (2*r+1) tip
    exact ⟨⟨_,tip⟩,(midLit wide r early clear).mp ⟨u,prev⟩⟩
  · rintro ⟨⟨u,tip⟩,prev⟩
    obtain ⟨fresh,ok,one,_⟩:=memArrivals.mp tip
    exact memArrivals.mpr ⟨fresh,ok,one,(upperNeighbor late _).mpr
      ⟨(midLit wide r early clear).mpr prev,mid,arrow⟩⟩

/-- Inside the upper wall and on its sterile boundary, the raw signed cell
is exactly the physical zero/one occupancy. -/
theorem planarLit (d : ℤ) (wide : 4≤d) (r : ℕ) (i j : ℤ) (clock : i+j=r)
    (far : 1+3*(r:ℤ)<d-2) (near : -4 ≤ i-j-1) :
    litAt d (2*r) (upperPt i j) ↔ planar i j=1 := by
  rw [←truthOne (P:=litAt _ _ _)]
  change truth (litAt d (2*r) (2*i+j,1+i+2*j))=1 ↔ _
  rw [physicalSigned d wide r i j clock]
  by_cases inside : -4 < i-j-1
  · rw [if_pos ⟨far,inside⟩]
  · have wall : j=i+3 := by omega
    rw [if_neg (by tauto),wall,signedWall]

/-- An even-clock upper-front record has physically come from the west or
south precisely according to the two adjacent signed Pascal cells. These
are the actual directed parents that control the inward slant-room jets. -/
theorem signedEmitters (d : ℤ) (wide : 4≤d) (r : ℕ) (i j : ℤ)
    (clock : i+j=(r:ℤ)+1) (far : 1+3*((r:ℤ)+1)<d-2) (near : -4 < i-j-1) :
    let p:=upperPt i j
    ((p,(p.1-1,p.2))∈(run (diamond d) (2*(r+1))).live ↔
      planar i j=1 ∧ planar (i-1) j=1) ∧
    ((p,(p.1,p.2-1))∈(run (diamond d) (2*(r+1))).live ↔
      planar i j=1 ∧ planar i (j-1)=1) := by
  let p:=upperPt i j
  let west:=upperPt (i-1) j
  let south:=upperPt i (j-1)
  have wtop : onUpper (2*r) west := by unfold onUpper supportSum; dsimp [west,upperPt]; omega
  have stop : onUpper (2*r) south := by unfold onUpper supportSum; dsimp [south,upperPt]; omega
  have next : onUpper (2*r+1+1) p := by unfold onUpper supportSum; dsimp [p,upperPt]; omega
  have cap : supportSum (2*r+1)<d-2 := by unfold supportSum; omega
  have wc : ne west=(p.1-1,p.2) := by dsimp [ne,west,p,upperPt]; congr 1 <;> ring
  have sc : ne south=(p.1,p.2-1) := by dsimp [ne,south,p,upperPt]; congr 1 <;> ring
  have ec : stepUpper (2*r+1) (ne west) p := by
    rw [stepUpper,if_neg (by omega),wc]; left; simp
  have nc : stepUpper (2*r+1) (ne south) p := by
    rw [stepUpper,if_neg (by omega),sc]; right; simp
  have left:=twoClockParent wide r wtop next cap ec
  have right:=twoClockParent wide r stop next cap nc
  have num : 2*r+1+1=2*(r+1) := by omega
  have pl:=planarLit d wide (r+1) i j (by omega) (by push_cast; omega) (by omega)
  have wl:=planarLit d wide r (i-1) j (by omega) (by omega) (by omega)
  have sl:=planarLit d wide r i (j-1) (by omega) (by omega) (by omega)
  change litAt d (2*(r+1)) p ↔ _ at pl
  change litAt d (2*r) west ↔ _ at wl
  change litAt d (2*r) south ↔ _ at sl
  rw [wc,num,pl,wl] at left
  rw [sc,num,pl,sl] at right
  exact ⟨left,right⟩

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open Diamond (supportSum)

def admitted (d : ℤ) (p : Point) : Prop := p.1+p.2 < d-2 ∧ -4 < p.1-p.2

/-- Three maximal links of a signed cell. The gate tests the actual
launching endpoint, so a segment is still permitted to terminate on or
beyond the physical cut. -/
structure Fan (d : ℤ) (r : ℕ) (p : Point) : Prop where
  diagonal : admitted d p →
    mkEdge p (ne p)∈accepted (diamond d) (2*r+1) (run (diamond d) (2*r))
  cardinals : admitted d (ne p) →
    mkEdge (ne p) ((ne p).1+1,(ne p).2)∈
      accepted (diamond d) (2*r+1+1) (run (diamond d) (2*r+1)) ∧
    mkEdge (ne p) ((ne p).1,(ne p).2+1)∈
      accepted (diamond d) (2*r+1+1) (run (diamond d) (2*r+1))

theorem signedFan (d : ℤ) (wide : 4≤d) (r : ℕ) (i j : ℤ) (clock : i+j=r)
    (lit : planar i j=1) : Fan d r (upperPt i j) := by
  let p:=upperPt i j
  have top : onUpper (2*r) p := by unfold onUpper supportSum; dsimp [p,upperPt]; omega
  have mid : onUpper (2*r+1) (ne p) := by unfold onUpper supportSum; dsimp [p,upperPt,ne]; omega
  have actual : admitted d p → litAt d (2*r) p := by
    rintro ⟨far,near⟩
    dsimp [p,upperPt] at far near
    exact (planarLit d wide r i j clock (by omega) (by omega)).mpr lit
  constructor
  · intro gate
    obtain ⟨u,tip⟩:=actual gate
    exact acceptUpper tip top mid (by rw [stepUpper,if_pos (by omega)]; rfl)
  · intro gate
    change admitted d (ne p) at gate
    have prev : admitted d p := by unfold admitted ne at *; dsimp at *; omega
    have cap : supportSum (2*r+1)<d-2 := by
      have reach:=gate.1
      unfold onUpper at mid
      omega
    obtain ⟨u,tip⟩:=(midLit wide r top cap).mpr (actual prev)
    have nextE : onUpper (2*r+1+1) ((ne p).1+1,(ne p).2) := by
      unfold onUpper supportSum at *; dsimp only; omega
    have nextN : onUpper (2*r+1+1) ((ne p).1,(ne p).2+1) := by
      unfold onUpper supportSum at *; dsimp only; omega
    have odd : (2*r+1)%2≠0 := by omega
    exact ⟨acceptUpper tip mid nextE (by rw [stepUpper,if_neg odd]; exact Or.inl rfl),
      acceptUpper tip mid nextN (by rw [stepUpper,if_neg odd]; exact Or.inr rfl)⟩

/-- Every cell required for both sloping roofs and the earlier staircase
of a complete signed run actually installs its own sequence of links,
whenever the physical launch point is admitted. The three local-coordinate
families are those of roomSockets; the clocks in this statement are global. -/
theorem runWallFans (d : ℤ) (wide : 4≤d) (a q : ℤ) (w : ℕ) (after : (w:ℤ) ≤ a+q)
    (first : planar (a-1) q=0) (last : planar (a+w) q=0)
    (run : ∀ i, a ≤ i → i < a+w → planar i q=1) :
    (∀ s : ℕ, s<w →
      Fan d (a+q+s).toNat (upperPt (a+s) q) ∧
      Fan d (a+q+s).toNat (upperPt (a+w) (q-w+s))) ∧
    (∀ k : ℕ, 0<k → k≤w →
      Fan d (a+q-1).toNat (upperPt (a+k-1) (q-k))) := by
  constructor
  · intro s small
    let k:=w-s
    have kp : 0<k := by dsimp [k]; omega
    have kw : k≤w := by dsimp [k]; omega
    have kc : (k:ℤ)=(w:ℤ)-s := by dsimp [k]; omega
    obtain ⟨_,low,_⟩:=planarTriangle a q w after first last run k kp kw
    rw [show q-(k:ℤ)=q-w+s by omega] at low
    have upper:=run (a+s) (by omega) (by omega)
    exact ⟨signedFan d wide _ _ _ (by omega) upper,signedFan d wide _ _ _ (by omega) low⟩
  · intro k kp kw
    have back:=(planarTriangle a q w after first last run k kp kw).1
    exact signedFan d wide _ _ _ (by omega) back

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondSlantWallsFacts
end DiamondSlantWallsFacts
open DiamondSlantWallsFacts
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def slantChart (a q : ℤ) (w : ℕ) (p : Point) : Point :=
  (2*a+q+p.1,1+a+2*q-w+p.2)

private theorem DiamondSlantWallsFacts.diagShape {w : ℕ} {p v : Point} (rim : roofDiagonal w p v) :
    ∃ n : ℕ, n<w ∧ p=(2*(n:ℤ),(w:ℤ)+n) ∧ v=ne p := by
  obtain ⟨nonneg,bound,even,y,X,Y⟩:=rim
  let n:=(p.1/2).toNat
  have co : (n:ℤ)=p.1/2 := by dsimp [n]; omega
  refine ⟨n,by omega,Prod.ext (by dsimp; omega) (by dsimp; omega),Prod.ext X Y⟩

/-- Every diagonal of the normalized oblique boundary has actually been
installed by its leading face whenever its launching endpoint is admitted.
The result records the exact tick in terms of the socket column index. -/
theorem canonicalRoofBorn (d : ℤ) (wide : 4≤d) (a q : ℤ) (w : ℕ)
    (after : (w:ℤ) ≤ a+q) (first : planar (a-1) q=0) (last : planar (a+w) q=0)
    (runLit : ∀ i, a ≤ i → i < a+w → planar i q=1) {p v : Point}
    (seam : obDiagonal w p v) (gate : admitted d (slantChart a q w p)) :
    ∃ n : ℕ, n<w ∧
      mkEdge (slantChart a q w p) (slantChart a q w v)∈
        (run (diamond d) (2*(a+q+n).toNat+1)).edges := by
  have walls:=runWallFans d wide a q w after first last runLit
  rcases seam with high|low
  · obtain ⟨n,under,hp,rfl⟩:=diagShape high
    have src : slantChart a q w p=upperPt (a+n) q := by
      rw [hp]; dsimp [slantChart,upperPt]; ext <;> ring
    have dest : slantChart a q w (ne p)=ne (slantChart a q w p) := by
      dsimp [slantChart,ne]; ext <;> ring
    refine ⟨n,under,Finset.mem_union_right _ ?_⟩
    rw [dest,src]
    exact (walls.1 n under).1.diagonal (src ▸ gate)
  · obtain ⟨n,under,hp,hv⟩:=diagShape low
    have pL : p=((w:ℤ)+n,2*(n:ℤ)) := by
      have e:=congrArg Prod.swap hp; simpa using e
    have vL : v=ne p := by
      have e:=congrArg Prod.swap hv; simpa [ne] using e
    have src : slantChart a q w p=upperPt (a+w) (q-w+n) := by
      rw [pL]; dsimp [slantChart,upperPt]; ext <;> ring
    have dest : slantChart a q w v=ne (slantChart a q w p) := by
      rw [vL]; dsimp [slantChart,ne]; ext <;> ring
    refine ⟨n,under,Finset.mem_union_right _ ?_⟩
    rw [dest,src]
    exact (walls.1 n under).2.diagonal (src ▸ gate)

/-- On every NE roof diagonal, an admitted edge joining its two opposite
corners forces the leading endpoint of the wall into the permitted gates.
Thus the eventual-diagonal barrier applies to any watched crossing. -/
theorem admittedRoofSource {d : ℤ} {p q : Point} (neStep : q=ne p)
    (one : admitted d (p.1,q.2)) : admitted d p := by
  rw [neStep] at one
  unfold admitted ne at *
  dsimp at *
  omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondBirthFacts
end DiamondBirthFacts
open DiamondBirthFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open Diamond (supportSum)

def north (p : Point) : Point := (p.1,p.2+1)

def FirstLine (d : ℤ) (p : Point) : Prop :=
  ∃ n : ℕ, onUpper n p ∧ (p∈vertices (run (diamond d) n).edges ∨ p∈oldSites)

private theorem DiamondBirthFacts.seenMono {d : ℤ} {p : Point} {t k : ℕ} (time : t≤k)
    (hit : p∈vertices (run (diamond d) t).edges) : p∈vertices (run (diamond d) k).edges := by
  induction k, time using Nat.le_induction with
  | base => exact hit
  | succ n _ ih =>
    obtain ⟨e,old,ends⟩:=Finset.mem_biUnion.mp ih
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_union_left _ old,ends⟩

theorem liveOnFirstLine {d : ℤ} {p u : Point} {t : ℕ} (tip : (p,u)∈(run (diamond d) t).live)
    (first : FirstLine d p) : onUpper t p := by
  obtain ⟨n,line,seen⟩:=first
  have bound:=(allDiamondTips d t tip).1.2.1
  have nt : n≤t := by unfold onUpper supportSum at *; omega
  by_cases eq : n=t
  · exact eq ▸ line
  cases t with
  | zero => omega
  | succ t =>
    rcases seen with mem|old
    · exact False.elim ((memArrivals.mp tip).1 (seenMono (by omega : n≤t) mem))
    · exact False.elim ((diamondRecords tip).2.2.2.2 old)

private theorem DiamondBirthFacts.reached {d : ℤ} {t : ℕ} {p q : Point}
    (add : mkEdge p q∈accepted (diamond d) (t+1) (run (diamond d) t)) :
    q∈vertices (run (diamond d) (t+1)).edges := by
  apply Finset.mem_biUnion.mpr
  refine ⟨mkEdge p q,Finset.mem_union_right _ add,?_⟩
  rcases mk_cases p q with e|e <;> rw [e] <;> simp

def stages (b p : Point) : Prop := p=b ∨ p=ne b ∨ p=north (ne b)

private theorem DiamondBirthFacts.cellStages (d : ℤ) (wide : 4≤d) (r : ℕ) (i j : ℤ) (clock : i+j=r)
    (lit : planar i j=1) (p : Point) (stage : stages (upperPt i j) p) (gate : admitted d p) :
    FirstLine d p := by
  let b:=upperPt i j
  have fan:=signedFan d wide r i j clock lit
  rcases stage with eq|eq|eq
  · subst p
    have actual:= (planarLit d wide r i j clock (by dsimp [admitted,upperPt] at gate; omega)
      (by dsimp [admitted,upperPt] at gate; omega)).mpr lit
    obtain ⟨u,live⟩:=actual
    exact ⟨2*r,by unfold onUpper supportSum; dsimp [upperPt]; omega,tipOld d _ live⟩
  · subst p
    have prev : admitted d (upperPt i j) := by unfold admitted ne at *; dsimp at *; omega
    exact ⟨2*r+1,by unfold onUpper supportSum; dsimp [upperPt,ne]; omega,Or.inl (reached (fan.diagonal prev))⟩
  · subst p
    have prev : admitted d (ne (upperPt i j)) := by unfold admitted north at *; dsimp at *; omega
    exact ⟨2*r+1+1,by unfold onUpper supportSum; dsimp [upperPt,ne,north]; omega,Or.inl (reached (fan.cardinals prev).2)⟩

def template (w : ℕ) (b : Point) : Prop :=
  (∃ s : ℕ, s<w ∧ (b=(2*(s:ℤ),(w:ℤ)+s) ∨ b=((w:ℤ)+s,2*(s:ℤ)))) ∨
  (∃ k : ℕ, 0<k ∧ k≤w ∧ b=((k:ℤ)-2,(w:ℤ)-k-1))

private theorem DiamondBirthFacts.rimStages {w : ℕ} {p : Point} (rim : obRim w p) :
    p=(2*(w:ℤ),2*(w:ℤ)) ∨ ∃ s : ℕ, s<w ∧
      (p=(2*(s:ℤ),(w:ℤ)+s) ∨ p=ne (2*(s:ℤ),(w:ℤ)+s)) := by
  obtain ⟨x,y⟩:=p
  obtain ⟨zero,high,roof⟩:=rim
  dsimp at *
  by_cases cap : x=2*w
  · exact Or.inl (Prod.ext cap (by dsimp; omega))
  right
  let s:=(x/2).toNat
  have sc : (s:ℤ)=x/2 := by dsimp [s]; omega
  refine ⟨s,by omega,?_⟩
  by_cases even : x%2=0
  · left; apply Prod.ext <;> dsimp <;> omega
  · right; apply Prod.ext <;> dsimp [ne] <;> omega

/-- Each normalized wall vertex is a signed even source, its next NE
endpoint, or the N endpoint of that NE vertex. The choice of N for the
last type makes admission pass to its predecessor also at the near cap. -/
theorem wallTemplate (w : ℕ) (pos : 0<w) (p : Point) (wall : obVertex w p) :
    ∃ b, template w b ∧ stages b p := by
  have cap : ∃ b, template w b ∧ stages b (2*(w:ℤ),2*(w:ℤ)) := by
    let j:=w-1
    have eq : (j:ℤ)=(w:ℤ)-1 := by dsimp [j]; omega
    exact ⟨((w:ℤ)+j,2*(j:ℤ)),Or.inl ⟨j,by dsimp [j]; omega,Or.inr rfl⟩,
      Or.inr (Or.inr (Prod.ext (by dsimp [north,ne]; omega) (by dsimp [north,ne]; omega)))⟩
  rcases wall with ⟨px,py,low|high⟩|upper|lower
  · let k:=p.1.toNat+1
    have eq : (k:ℤ)=p.1+1 := by dsimp [k]; omega
    exact ⟨((k:ℤ)-2,(w:ℤ)-k-1),Or.inr ⟨k,by omega,by omega,rfl⟩,
      Or.inr (Or.inl (Prod.ext (by dsimp [ne]; omega) (by dsimp [ne]; omega)))⟩
  · by_cases bottom : p.2=0
    · have eq : p=((w:ℤ),0) := Prod.ext (by dsimp; omega) bottom
      exact ⟨p,Or.inl ⟨0,pos,Or.inr (by simpa using eq)⟩,Or.inl rfl⟩
    · let k:=p.1.toNat+1
      have eq : (k:ℤ)=p.1+1 := by dsimp [k]; omega
      exact ⟨((k:ℤ)-2,(w:ℤ)-k-1),Or.inr ⟨k,by omega,by omega,rfl⟩,
        Or.inr (Or.inr (Prod.ext (by dsimp [ne,north]; omega) (by dsimp [ne,north]; omega)))⟩
  · rcases rimStages upper with eq|⟨s,sm,eq|eq⟩
    · exact eq ▸ cap
    · exact ⟨_,Or.inl ⟨s,sm,Or.inl rfl⟩,Or.inl eq⟩
    · exact ⟨_,Or.inl ⟨s,sm,Or.inl rfl⟩,Or.inr (Or.inl eq)⟩
  · rcases rimStages lower with eq|⟨s,sm,eq|eq⟩
    · have e:=congrArg Prod.swap eq
      have pEq : p=(2*(w:ℤ),2*(w:ℤ)) := by simpa using e
      exact pEq ▸ cap
    · have e:=congrArg Prod.swap eq
      exact ⟨_,Or.inl ⟨s,sm,Or.inr rfl⟩,Or.inl (by simpa using e)⟩
    · have e:=congrArg Prod.swap eq
      exact ⟨_,Or.inl ⟨s,sm,Or.inr rfl⟩,Or.inr (Or.inl (by simpa [ne] using e))⟩

theorem signedWallFirst (d : ℤ) (wide : 4≤d) (a q : ℤ) (w : ℕ) (wp : 0<w)
    (after : (w:ℤ) ≤ a+q) (first : planar (a-1) q=0) (last : planar (a+w) q=0)
    (runLit : ∀ i, a ≤ i → i < a+w → planar i q=1) (p : Point)
    (wall : obVertex w p) (gate : admitted d (slantChart a q w p)) : FirstLine d (slantChart a q w p) := by
  obtain ⟨b,data,stage⟩:=wallTemplate w wp p wall
  have chartStage : stages (slantChart a q w b) (slantChart a q w p) := by
    rcases stage with rfl|rfl|rfl
    · exact Or.inl rfl
    · right; left; dsimp [slantChart,ne]; ext <;> ring
    · right; right; dsimp [slantChart,ne,north]; ext <;> ring
  have useCell (i j : ℤ) (time : 0 ≤ i+j) (lit : planar i j=1) (eq : slantChart a q w b=upperPt i j) :
      FirstLine d (slantChart a q w p) :=
    cellStages d wide (i+j).toNat i j (by omega) lit _ (eq ▸ chartStage) gate
  rcases data with ⟨s,sm,eq|eq⟩|⟨k,kp,kw,eq⟩
  · apply useCell (a+s) q (by omega) (runLit _ (by omega) (by omega))
    rw [eq]; dsimp [slantChart,upperPt]; ext <;> ring
  · let k:=w-s
    have kc : (k:ℤ)=w-s := by dsimp [k]; omega
    have lit:=(planarTriangle a q w after first last runLit k (by omega) (by omega)).2.1
    rw [show q-(k:ℤ)=q-w+s by omega] at lit
    apply useCell (a+w) (q-w+s) (by omega) lit
    rw [eq]; dsimp [slantChart,upperPt]; ext <;> ring
  · have lit:=(planarTriangle a q w after first last runLit k kp kw).1
    apply useCell (a+k-1) (q-k) (by omega) lit
    rw [eq]; dsimp [slantChart,upperPt]; ext <;> ring

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondEntryFacts
end DiamondEntryFacts
open DiamondEntryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open Diamond (supportSum)

/-- The data of a finite signed run whose staircase starts after clock zero. -/
structure Hole where
  a : ℤ
  row : ℤ
  w : ℕ
  size : 2 ≤ w
  after : (w:ℤ) ≤ a+row
  before : planar (a-1) row=0
  past : planar (a+w) row=0
  fill : ∀ i, a ≤ i → i < a+w → planar i row=1

def Hole.place (h : Hole) := slantChart h.a h.row h.w
def Hole.start (h : Hole) : ℕ := 2*(h.a+h.row).toNat

private theorem DiamondEntryFacts.phase (h : Hole) : (h.start:ℤ)=2*(h.a+h.row) ∧ h.start%2=0 := by
  have pos:=h.after
  dsimp [Hole.start]; omega

private theorem DiamondEntryFacts.upperChoices {d : ℤ} {t : ℕ} {p u : Point}
    (live : (p,u)∈(run (diamond d) t).live) (top : onUpper t p)
    {dx dy : ℤ} (dir : (dx,dy)∈branchDirs (p.1-u.1,p.2-u.2)) :
    if t%2=0 then (dx=1 ∧ dy=1) ∨ (dx=1 ∧ dy= -1) ∨ (dx= -1 ∧ dy=1)
    else (dx=1 ∧ dy=0) ∨ (dx=0 ∧ dy=1) := by
  have form:=upperHeading live top
  split at form <;> rename_i clock <;> simp only [clock,if_true,if_false] at *
  · rcases form with f|f <;> obtain ⟨l,r⟩:=Prod.mk.inj f <;> simp [branchDirs,l,r] at dir <;> tauto
  · obtain ⟨l,r⟩:=Prod.mk.inj form; simpa [branchDirs,l,r] using dir

private theorem DiamondEntryFacts.rimClock (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p u : Point)
    (wall : obVertex h.w p) (gate : admitted d (h.place p))
    (live : (h.place p,u)∈(run (diamond d) (h.start+t)).live) :
    onUpper (h.start+t) (h.place p) ∧ p.1+p.2=h.w+(t:ℤ)+((t:ℤ)+1)/2 := by
  have first:=signedWallFirst d wide h.a h.row h.w (by have:=h.size; omega)
    h.after h.before h.past h.fill p wall gate
  have top:=liveOnFirstLine live first
  refine ⟨top,?_⟩
  have time:=phase h
  unfold onUpper supportSum at top
  dsimp [Hole.place,slantChart] at top; omega

/-- The relative interior of the closed rear is a zero signed cell on the
only clock on which it could turn. Both ends have outward-directed parents. -/
private theorem DiamondEntryFacts.rearMiddle (h : Hole) (d : ℤ) (wide : 4≤d) (x y : ℤ) (sum : x+y=h.w)
    (xp : 0 < x) (yp : 0 < y) (gate : admitted d (h.place (x,y))) :
    ¬litAt d h.start (h.place (x,y)) := by
  let k:=x.toNat
  have kc : (k:ℤ)=x := by dsimp [k]; omega
  have pos:=h.after
  have dark:=(planarTriangle h.a h.row h.w h.after h.before h.past h.fill k (by omega) (by omega)).2.2
    (h.a+k) le_rfl (by omega)
  have chart : h.place (x,y)=upperPt (h.a+k) (h.row-k) := by
    dsimp [Hole.place,slantChart,upperPt]; apply Prod.ext <;> dsimp <;> omega
  have eq : h.a+k+(h.row-k)=((h.a+h.row).toNat:ℤ) := by omega
  rw [chart] at gate ⊢
  have iff:=planarLit d wide (h.a+h.row).toNat (h.a+k) (h.row-k) eq
    (by dsimp [admitted,upperPt] at gate; omega) (by dsimp [admitted,upperPt] at gate; omega)
  exact fun on => zero_ne_one (dark.symm.trans (iff.mp on))

/-- An actual branch from a point of the signed staircase/roof into the
strict oblique child must be one of that child's prescribed inlet jets. -/
theorem wallEntry (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p q u : Point)
    (wall : obVertex h.w p) (gate : admitted d (h.place p))
    (live : (h.place p,u)∈(run (diamond d) (h.start+t)).live)
    (dir : (q.1-p.1,q.2-p.2)∈branchDirs ((h.place p).1-u.1,(h.place p).2-u.2))
    (inside : obInside h.w q) : (p,q)∈obJets h.w (t+1) := by
  obtain ⟨x,y⟩:=p
  obtain ⟨X,Y⟩:=q
  obtain ⟨top,param⟩:=rimClock h d wide t (x,y) u wall gate live
  have form:=upperChoices live top dir
  have time:=phase h
  have patch : (0 ≤ x ∧ x ≤ 2*h.w ∧ y=h.w+(x+1)/2 ∧ x=t) ∨
      (0 ≤ y ∧ y ≤ 2*h.w ∧ x=h.w+(y+1)/2 ∧ y=t) := by
    dsimp at param
    rcases wall with base|roof|roof
    · dsimp at base
      by_cases ep : x=0 ∨ y=0
      · omega
      have tt : t=0 := by omega
      subst t
      exact False.elim (rearMiddle h d wide x y (by omega) (by omega) (by omega) gate ⟨u,live⟩)
    · dsimp [obRim] at roof; omega
    · dsimp [obRim,Prod.swap] at roof; omega
  dsimp [obInside] at inside
  by_cases odd : t%2=1
  · rw [if_neg (by omega)] at form; dsimp at form; omega
  rw [if_pos (by omega)] at form
  dsimp at form
  have valid : 3≤t+1 ∧ t+1≤2*h.w ∧ (t+1)%2=1 := by omega
  simp only [obJets,if_pos valid,Nat.add_sub_cancel,obLip,Finset.mem_insert,
    Finset.mem_singleton,Prod.mk.injEq,Prod.swap]
  omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondSocketsFacts
end DiamondSocketsFacts
open DiamondSocketsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open Diamond (supportSum)

private theorem DiamondSocketsFacts.phase (h : Hole) : (h.start:ℤ)=2*(h.a+h.row) ∧ h.start%2=0 := by
  have pos:=h.after
  dsimp [Hole.start]; omega

private theorem DiamondSocketsFacts.upperChoices {d : ℤ} {t : ℕ} {p u : Point}
    (live : (p,u)∈(run (diamond d) t).live) (top : onUpper t p)
    {dx dy : ℤ} (dir : (dx,dy)∈branchDirs (p.1-u.1,p.2-u.2)) :
    if t%2=0 then (dx=1 ∧ dy=1) ∨ (dx=1 ∧ dy= -1) ∨ (dx= -1 ∧ dy=1)
    else (dx=1 ∧ dy=0) ∨ (dx=0 ∧ dy=1) := by
  have form:=upperHeading live top
  split at form <;> rename_i clock <;> simp only [clock,if_true,if_false] at *
  · rcases form with f|f <;> obtain ⟨l,r⟩:=Prod.mk.inj f <;> simp [branchDirs,l,r] at dir <;> tauto
  · obtain ⟨l,r⟩:=Prod.mk.inj form; simpa [branchDirs,l,r] using dir

private theorem DiamondSocketsFacts.rimClock (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p u : Point)
    (wall : obVertex h.w p) (gate : admitted d (h.place p))
    (live : (h.place p,u)∈(run (diamond d) (h.start+t)).live) :
    onUpper (h.start+t) (h.place p) ∧ p.1+p.2=h.w+(t:ℤ)+((t:ℤ)+1)/2 := by
  have first:=signedWallFirst d wide h.a h.row h.w (by have:=h.size; omega)
    h.after h.before h.past h.fill p wall gate
  have top:=liveOnFirstLine live first
  refine ⟨top,?_⟩
  have time:=phase h
  unfold onUpper supportSum at top
  dsimp [Hole.place,slantChart] at top; omega

/-- The relative interior of the closed rear is a zero signed cell on the
only clock on which it could turn. Both ends have outward-directed parents. -/
private theorem DiamondSocketsFacts.rearMiddle (h : Hole) (d : ℤ) (wide : 4≤d) (x y : ℤ) (sum : x+y=h.w)
    (xp : 0 < x) (yp : 0 < y) (gate : admitted d (h.place (x,y))) :
    ¬litAt d h.start (h.place (x,y)) := by
  let k:=x.toNat
  have kc : (k:ℤ)=x := by dsimp [k]; omega
  have pos:=h.after
  have dark:=(planarTriangle h.a h.row h.w h.after h.before h.past h.fill k (by omega) (by omega)).2.2
    (h.a+k) le_rfl (by omega)
  have chart : h.place (x,y)=upperPt (h.a+k) (h.row-k) := by
    dsimp [Hole.place,slantChart,upperPt]; apply Prod.ext <;> dsimp <;> omega
  have eq : h.a+k+(h.row-k)=((h.a+h.row).toNat:ℤ) := by omega
  rw [chart] at gate ⊢
  have iff:=planarLit d wide (h.a+h.row).toNat (h.a+k) (h.row-k) eq
    (by dsimp [admitted,upperPt] at gate; omega) (by dsimp [admitted,upperPt] at gate; omega)
  exact fun on => zero_ne_one (dark.symm.trans (iff.mp on))

end ToothpickGrowth.DiamondPortal

namespace ToothpickGrowth.DiamondPortal
namespace DiamondSocketsFacts
end DiamondSocketsFacts
open DiamondSocketsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem DiamondSocketsFacts.offersDir {d : ℤ} {t : ℕ} {p u v : Point}
    (live : (p,u)∈(run (diamond d) t).live)
    (move : (v.1-p.1,v.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) :
    mkEdge p v∈offers (diamond d) (t+1) (run (diamond d) t) := by
  apply Finset.mem_union_left _
  apply Finset.mem_biUnion.mpr
  refine ⟨(p,u),live,Finset.mem_image.mpr ⟨(v.1-p.1,v.2-p.2),List.mem_toFinset.mpr move,?_⟩⟩
  congr 1; apply Prod.ext <;> dsimp <;> ring

private theorem DiamondSocketsFacts.emitAtCell (d : ℤ) (wide : 4≤d) (r : ℕ) (i j : ℤ) (clock : i+j=(r:ℤ)+1)
    (gate : admitted d (upperPt i j)) (lit : planar i j=1) (v : Point)
    (port : (planar (i-1) j=1 ∧ v=((upperPt i j).1+1,(upperPt i j).2-1)) ∨
      (planar i (j-1)=1 ∧ v=((upperPt i j).1-1,(upperPt i j).2+1))) :
    mkEdge (upperPt i j) v∈offers (diamond d) (2*(r+1)+1) (run (diamond d) (2*(r+1))) := by
  have arrow:=signedEmitters d wide r i j clock
    (by dsimp [admitted,upperPt] at gate; omega) (by dsimp [admitted,upperPt] at gate; omega)
  rcases port with ⟨prior,rfl⟩|⟨prior,rfl⟩
  · apply offersDir (arrow.1.mpr ⟨lit,prior⟩); simp [branchDirs]
  · apply offersDir (arrow.2.mpr ⟨lit,prior⟩); simp [branchDirs]

/-- Every admitted prescribed inlet in the canonical signed hole is really
offered by a physical tip with the correct parent at that tick. -/
theorem wallEmit (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p v : Point)
    (inlet : (p,v)∈obJets h.w (t+1)) (gate : admitted d (h.place p)) :
    mkEdge (h.place p) (h.place v)∈offers (diamond d) (h.start+t+1) (run (diamond d) (h.start+t)) := by
  by_cases active : 3≤t+1 ∧ t+1≤2*h.w ∧ (t+1)%2=1
  · let s:=t/2
    have twice : t=2*s := by dsimp [s]; omega
    have pos:=h.after
    let r:=(h.a+h.row+s-1).toNat
    have rc : (r:ℤ)=h.a+h.row+s-1 := by dsimp [r]; omega
    have tick : h.start+t=2*(r+1) := by dsimp [Hole.start]; omega
    let p0 : Point := (2*(s:ℤ),(h.w:ℤ)+s)
    let v0 : Point := (p0.1+1,p0.2-1)
    have origin : obLip h.w t=p0 := by dsimp [obLip,p0]; apply Prod.ext <;> dsimp <;> omega
    simp only [obJets,if_pos active,Nat.add_sub_cancel,origin,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq] at inlet
    change (p=p0 ∧ v=v0) ∨ (p=p0.swap ∧ v=v0.swap) at inlet
    rw [tick]
    rcases inlet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have addr : h.place p0=upperPt (h.a+s) h.row := by
        dsimp [Hole.place,slantChart,p0,upperPt]; ext <;> ring
      rw [addr] at gate ⊢
      apply emitAtCell d wide r (h.a+s) h.row (by omega) gate (h.fill _ (by omega) (by omega))
      left; refine ⟨h.fill _ (by omega) (by omega),?_⟩
      dsimp [Hole.place,slantChart,p0,v0,upperPt]; ext <;> ring
    · let k:=h.w-s
      have kc : (k:ℤ)=h.w-s := by dsimp [k]; omega
      have addr : h.place p0.swap=upperPt (h.a+h.w) (h.row-k) := by
        dsimp [Hole.place,slantChart,p0,upperPt]; apply Prod.ext <;> dsimp <;> omega
      rw [addr] at gate ⊢
      have hot (j : ℕ) (jp : 0 < j) (jw : j ≤ h.w) :=
        (planarTriangle h.a h.row h.w h.after h.before h.past h.fill j jp jw).2.1
      apply emitAtCell d wide r (h.a+h.w) (h.row-k) (by omega) gate (hot k (by omega) (by omega))
      right
      refine ⟨?_,?_⟩
      · rw [show h.row-k-1=h.row-((k+1:ℕ):ℤ) by omega]
        exact hot (k+1) (by omega) (by omega)
      · dsimp [Hole.place,slantChart,p0,v0,upperPt]; apply Prod.ext <;> dsimp <;> omega
  · rw [obJets,if_neg active] at inlet; exact False.elim (Finset.notMem_empty _ inlet)

end ToothpickGrowth.DiamondPortal

namespace ToothpickGrowth.DiamondPortal
namespace DiamondSocketsFacts
end DiamondSocketsFacts
open DiamondSocketsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

/-- Reflection of a complete signed-cell run is the *opposite rim* of
another complete horizontal run with the same start clock and width. -/
def Hole.dual (h : Hole) : Hole where
  a:=h.row-h.w-3
  row:=h.a+h.w+3
  w:=h.w
  size:=h.size
  after:=by have:=h.after; omega
  before:=by
    have t:=planarTriangle h.a h.row h.w h.after h.before h.past h.fill h.w
      (by have:=h.size; omega) le_rfl
    have back:=planarBack (h.a+h.w) (h.row-h.w) (by have:=h.after; have:=h.size; omega)
    rw [t.2.1,t.1] at back
    have mir:=planarMirror (h.a+h.w) (h.row-h.w-1)
    rw [show h.row-h.w-3-1=h.row-h.w-1-3 by ring,mir,back]; decide
  past:=by
    have mir:=planarMirror (h.a+h.w) h.row
    rw [show h.row-h.w-3+h.w=h.row-3 by ring,mir]; exact h.past
  fill:=by
    intro j lo hi
    let k:=(h.row-3-j).toNat
    have kc : (k:ℤ)=h.row-3-j := by dsimp [k]; omega
    have blue:=(planarTriangle h.a h.row h.w h.after h.before h.past h.fill k
      (by omega) (by omega)).2.1
    have mir:=planarMirror (h.a+h.w) (h.row-k)
    rw [show h.row-k-3=j by omega] at mir; exact mir.trans blue

theorem Hole.dualStart (h : Hole) : h.dual.start=h.start := by
  dsimp [Hole.start,Hole.dual]; congr 2; ring

/-- The upper SE nozzle of the reflected mathematical run is a literal
NW nozzle on the lower rim of its physical dual. -/
theorem Hole.dualPort (h : Hole) (s : ℕ) (pos : 0 < s) (endBefore : s < h.w) :
    let p := upperPt (h.row-3) (h.a+s+3)
    let A : Point := ((h.w:ℤ)+s,2*(s:ℤ))
    let B : Point := (A.1-1,A.2+1)
    h.dual.place A=p ∧ h.dual.place B=(p.1-1,p.2+1) ∧ (A,B)∈obJets h.w (2*s+1) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · dsimp [Hole.dual,Hole.place,slantChart,upperPt]; ext <;> ring
  · dsimp [Hole.dual,Hole.place,slantChart,upperPt]; ext <;> ring
  · simp only [obJets,if_pos (by omega : 3≤2*s+1 ∧ 2*s+1≤2*h.w ∧ (2*s+1)%2=1),
      Nat.add_sub_cancel,obLip,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Prod.swap]
    right; push_cast; omega

end ToothpickGrowth.DiamondPortal

namespace ToothpickGrowth.DiamondPortal
namespace DiamondSocketsFacts
end DiamondSocketsFacts
open DiamondSocketsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open Diamond (supportSum)



/-- An admitted branch along the rear cannot travel between two rear vertices.
A middle site is dark. Each endpoint's only possible inward-facing parent
is the zero neighbor just outside the complete run (or its finite difference). -/
private theorem DiamondSocketsFacts.rearOutward (h : Hole) (d : ℤ) (wide : 4≤d) (p v u : Point)
    (base : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2=h.w) (parallel : v.1+v.2=h.w)
    (gate : admitted d (h.place p)) (live : (h.place p,u)∈(run (diamond d) h.start).live)
    (dir : (v.1-p.1,v.2-p.2)∈branchDirs ((h.place p).1-u.1,(h.place p).2-u.2)) :
    v.1<0 ∨ v.2<0 := by
  obtain ⟨x,y⟩:=p
  dsimp at base dir
  by_cases middle : 0 < x ∧ 0 < y
  · exact False.elim (rearMiddle h d wide x y base.2.2 middle.1 middle.2 gate ⟨u,live⟩)
  let r:=(h.a+h.row-1).toNat
  have ag:=h.after; have hw:=h.size
  have rc : (r:ℤ)=h.a+h.row-1 := by dsimp [r]; omega
  have tick : h.start=2*(r+1) := by dsimp [Hole.start]; omega
  let i:=h.a+x
  let j:=h.row-x
  have clock : i+j=(r:ℤ)+1 := by dsimp [i,j]; omega
  have P : h.place (x,y)=upperPt i j := by
    dsimp [Hole.place,slantChart,upperPt,i,j]; apply Prod.ext <;> dsimp <;> omega
  rw [tick,P] at live
  rw [P] at gate
  change (v.1-x,v.2-y)∈branchDirs ((h.place (x,y)).1-u.1,(h.place (x,y)).2-u.2) at dir
  rw [P] at dir
  have spec:=signedEmitters d wide r i j clock (by dsimp [admitted,upperPt] at gate; omega)
    (by dsimp [admitted,upperPt] at gate; omega)
  have maxAt : onUpper (2*(r+1)) (upperPt i j) := by
    dsimp [onUpper,upperPt,supportSum]; omega
  have head:=upperHeading live maxAt
  rw [if_pos (by omega)] at head
  rcases head with e|n
  · have xx : (upperPt i j).1=u.1+1 := congrArg Prod.fst e
    have yy : (upperPt i j).2=u.2 := by have he:=congrArg Prod.snd e; exact he
    have pred : u=((upperPt i j).1-1,(upperPt i j).2) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    have previous:= (spec.1.mp (pred ▸ live)).2
    have xnz : x≠0 := by
      intro z
      dsimp [i,j] at previous; rw [z,add_zero,sub_zero,h.before] at previous; exact zero_ne_one previous
    have yy0 : y=0 := by omega
    have du : (upperPt i j).1-u.1=1 := by omega
    have dv : (upperPt i j).2-u.2=0 := by omega
    simp [branchDirs,du,dv] at dir; omega
  · have xx : (upperPt i j).1=u.1 := by have hn:=congrArg Prod.fst n; exact hn
    have yy : (upperPt i j).2=u.2+1 := congrArg Prod.snd n
    have pred : u=((upperPt i j).1,(upperPt i j).2-1) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    have previous:= (spec.2.mp (pred ▸ live)).2
    have ynz : y≠0 := by
      intro z
      have xw : x=h.w := by omega
      have cells:=planarTriangle h.a h.row h.w h.after h.before h.past h.fill h.w (by omega) le_rfl
      have bk:=planarBack (h.a+h.w) (h.row-h.w) (by omega)
      rw [cells.2.1,cells.1] at bk
      dsimp [i,j] at previous
      rw [xw,bk] at previous; exact (by decide : ¬(1+1=(1:ZMod 2))) previous
    have xx0 : x=0 := by omega
    have du : (upperPt i j).1-u.1=0 := by omega
    have dv : (upperPt i j).2-u.2=1 := by omega
    simp [branchDirs,du,dv] at dir; omega

/-- The only shadow of an interior incident square with both endpoints
on the walls is either an unoffered rear tangent or an actual mouth jet. -/
theorem wallTangent (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p v u : Point)
    (seam : obTangent h.w p v ∨ obTangent h.w v p) (gate : admitted d (h.place p))
    (live : (h.place p,u)∈(run (diamond d) (h.start+t)).live)
    (dir : (v.1-p.1,v.2-p.2)∈branchDirs ((h.place p).1-u.1,(h.place p).2-u.2)) :
    (p,v)∈obJets h.w (t+1) := by
  obtain ⟨x,y⟩:=p; obtain ⟨X,Y⟩:=v
  have hw:=h.size
  have wall : obVertex h.w (x,y) := by
    dsimp [obVertex,obRim,obTangent,Prod.swap] at *; omega
  obtain ⟨top,param⟩:=rimClock h d wide t (x,y) u wall gate live
  have form:=upperChoices live top dir
  have ph:=phase h
  dsimp [obTangent] at seam; dsimp at param
  by_cases rear : x+y=h.w
  · have tt : t=0 := by omega
    subst t
    have escape:=rearOutward h d wide (x,y) (X,Y) u (by dsimp; omega) (by dsimp; omega) gate live dir
    dsimp at escape; omega
  have stages : t=2*h.w-2 ∨ t=2*h.w-1 := by omega
  by_cases last : t=2*h.w-1
  · rw [if_neg (by omega)] at form; dsimp at form; omega
  have active : 3≤t+1 ∧ t+1≤2*h.w ∧ (t+1)%2=1 := by omega
  simp only [obJets,if_pos active,Nat.add_sub_cancel,obLip,Finset.mem_insert,
    Finset.mem_singleton,Prod.mk.injEq,Prod.swap]
  omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondCalibrationFacts
end DiamondCalibrationFacts
open DiamondCalibrationFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open Diamond (supportSum)

private theorem DiamondCalibrationFacts.jetEnds {w t : ℕ} {p q : Point} (hit : (p,q)∈obJets w t) :
    obVertex w p ∧ (obInside w q ∨ obVertex w q) := by
  unfold obJets at hit
  split at hit
  next cond =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,obInside,obVertex,obRim,Prod.swap] <;> omega
  next => simp at hit

private theorem DiamondCalibrationFacts.canonicalJet {w t : ℕ} {P : Point → Bool} {e : Edge}
    (jet : e∈(Mirror.cutRoom w P).jetsAt t) :
    ∃ v z : Point, (v,z)∈obJets w t ∧ P v=true ∧ mkEdge v z=e := by
  obtain ⟨⟨v,z⟩,hit,eq⟩:=Finset.mem_image.mp jet
  obtain ⟨entered,gate⟩:=Finset.mem_filter.mp hit
  exact ⟨v,z,entered,gate,eq⟩

private theorem DiamondCalibrationFacts.shortTips (w : ℕ) (P : Point→Bool) (t : ℕ) :
    Mirror.ShortLive (run (Mirror.cutRoom w P) t).live := by
  apply Mirror.shortRun
  · intro p u hit; simp [Mirror.cutRoom] at hit
  · intro n e hit
    obtain ⟨v,z,jet,_,eq⟩:=canonicalJet hit
    exact (Mirror.obliqueInlets w n).small _ (Finset.mem_image.mpr ⟨(v,z),jet,eq⟩)

private theorem DiamondCalibrationFacts.staticWalls (s : Script) (t : ℕ) : s.walls⊆(run s t).edges := by
  induction t with
  | zero => exact fun _ h => h
  | succ t ih => exact fun _ h => Finset.mem_union_left _ (ih h)

/-- Arbitrary site/nozzle cuts of the finite oblique room trap every active
site inside its strict geometric interior. This includes the actual signed
longitudinal and transverse cuts even when the cuts are asymmetric. -/
theorem cutConfined (w : ℕ) (wp : 0 < w) (P : Point → Bool) (t : ℕ) {p u : Point}
    (tip : (p,u)∈(run (Mirror.cutRoom w P) t).live) : obInside w p ∧ P p=true := by
  let s:=Mirror.cutRoom w P
  induction t generalizing p u with
  | zero => exact False.elim (Finset.notMem_empty _ tip)
  | succ t ih =>
    obtain ⟨fresh,ok,_,neighbor⟩:=memArrivals.mp tip
    refine ⟨?_,ok⟩
    by_contra outside
    have off : ¬obVertex w p := by
      intro wall
      obtain ⟨e,mem,ends⟩:=Finset.mem_biUnion.mp (obStaticSite wp wall)
      exact fresh (Finset.mem_biUnion.mpr ⟨e,staticWalls s t mem,ends⟩)
    obtain ⟨e,added,ends⟩:=(neighbor_iff _ _ _).mp neighbor
    have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp added).1).1
    rcases Finset.mem_union.mp raw with fromTip|jet
    · obtain ⟨⟨v,z⟩,prior,out⟩:=Finset.mem_biUnion.mp fromTip
      have inside:=(ih prior).1
      obtain ⟨b,walk,pattern⟩:=Finset.mem_image.mp out
      let endPt:Point:=(v.1+b.1,v.2+b.2)
      change mkEdge v endPt=e at pattern
      have shape : mkEdge p u=e := by
        rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rw [←l,←r]
        · rw [←pattern]; exact canon_mk _ _
        · rw [mk_swap]; rw [←pattern]; exact canon_mk _ _
      have up : u=v := by
        rcases in_mk_edge (pattern.trans shape.symm) with ⟨vq,_⟩|⟨vu,_⟩
        · exact False.elim (outside (vq ▸ inside))
        · exact vu.symm
      have adj:=(shortTips w P (t+1)) _ _ tip
      obtain ⟨xx,yy,barriers⟩:=(obBarrier (by exact_mod_cast wp) (up ▸ inside) outside adj).resolve_left off
      have diag : isDiag (mkEdge p u)=true := by rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne]; exact ⟨xx,yy⟩
      have never:=Oblique.noFuture (s:=s) (k:=0) (shape ▸ added) diag
      rw [opp_mk] at never
      rcases barriers with a|a
      · exact never (obWallDiag a)
      · exact never (mk_swap _ _ ▸ obWallDiag a)
    · obtain ⟨v,z,em,_,eq⟩:=canonicalJet jet
      obtain ⟨wall,which⟩:=jetEnds em
      rw [←eq] at ends
      rcases mk_cases v z with h|h <;> rw [h] at ends <;> dsimp at ends <;>
        rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> first
        | exact off (l ▸ wall)
        | exact which.elim (fun inZ => outside (r ▸ inZ)) (fun onZ => off (r ▸ onZ))
        | exact off (r ▸ wall)
        | exact which.elim (fun inZ => outside (l ▸ inZ)) (fun onZ => off (l ▸ onZ))

/-- At the relative origin even the oldest allowed interior site lies past the
parent's leading line. -/
theorem vacantAtStart (h : Hole) (d : ℤ) (p : Point) (inRoom : obInside h.w p) :
    h.place p∉vertices (run (diamond d) h.start).edges := by
  intro seen
  have ramp:=(seenEnvelope d h.start seen).2.1
  have pos:=h.after
  dsimp [Hole.place,Hole.start,slantChart] at ramp
  dsimp [obInside] at inRoom; omega

/-- Both endpoints of a single installed edge cannot occupy the new leading
line. One of its endpoints was a live source on the preceding clock. -/
theorem beforePlateau (d : ℤ) (t : ℕ) {p q : Point}
    (pHigh : supportSum (t+1) ≤ p.1+p.2) (qHigh : supportSum (t+1) ≤ q.1+q.2) :
    mkEdge p q∉(run (diamond d) (t+1)).edges := by
  intro mem
  rcases Finset.mem_union.mp mem with earlier|added
  · have both:=fullEnvelope d t earlier
    rcases mk_cases p q with eq|eq <;> rw [eq] at both <;> dsimp [eastBound,supportSum] at * <;> omega
  · have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp added).1).1
    obtain ⟨v,z,k,prior,_,eq⟩:=offersDiamond.mp raw
    have bound:=(allDiamondTips d t prior).1.2.1
    rcases in_mk_edge eq with ⟨l,r⟩|⟨l,r⟩ <;> rw [l] at bound <;> dsimp [supportSum] at * <;> omega
end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondWatchFacts
end DiamondWatchFacts
open DiamondWatchFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def Hole.gate (h : Hole) (d : ℤ) (p : Point) := admitted d (h.place p)
def Hole.inside (h : Hole) (d : ℤ) (p : Point) := obInside h.w p ∧ h.gate d p
def eitherPair (h : Hole) (d : ℤ) (p q : Point) : Prop :=
  (h.gate d p ∧ h.gate d q) ∨
    (h.gate d (p.1,q.2) ∧ h.gate d (q.1,p.2))

private theorem DiamondWatchFacts.geometricNE (h : Hole) {a b : Point} (seam : obDiagonal h.w a b) :
    h.place b=ne (h.place a) := by
  rcases seam with ⟨_,_,_,_,xx,yy⟩|⟨_,_,_,_,yy,xx⟩ <;>
    (try dsimp at xx yy) <;> dsimp [Hole.place,slantChart,ne] <;> apply Prod.ext <;> dsimp <;> omega

/-- Any wall diagonal opposing a watched edge has an actually admitted
launching site. A shadow watch can supply its two admitted cross-corners
even if one endpoint of the original edge is beyond the physical cutoff. -/
theorem opposingRoof (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p q : Point)
    (gates : eitherPair h d p q)
    (seam : obDiagonal h.w (p.1,q.2) (q.1,p.2) ∨ obDiagonal h.w (q.1,p.2) (p.1,q.2))
    (diagonal : p.1≠q.1 ∧ p.2≠q.2) :
    mkEdge (h.place p) (h.place q)∉accepted (diamond d) (t+1) (run (diamond d) t) := by
  let c : Point := (p.1,q.2)
  let b : Point := (q.1,p.2)
  have wall : ∃ j, mkEdge (h.place c) (h.place b)∈(run (diamond d) j).edges := by
    rcases seam with go|go
    · have allow : h.gate d c := by
        rcases gates with pair|corners
        · exact admittedRoofSource (geometricNE h go) pair.1
        · exact corners.1
      obtain ⟨j,_,edge⟩:=canonicalRoofBorn d wide h.a h.row h.w h.after h.before h.past h.fill go allow
      exact ⟨_,edge⟩
    · have allow : h.gate d b := by
        rcases gates with pair|corners
        · exact admittedRoofSource (geometricNE h go) pair.2
        · exact corners.2
      obtain ⟨j,_,edge⟩:=canonicalRoofBorn d wide h.a h.row h.w h.after h.before h.past h.fill go allow
      exact ⟨_,mk_swap _ _ ▸ edge⟩
  intro added
  obtain ⟨j,edge⟩:=wall
  have diag : isDiag (mkEdge (h.place p) (h.place q))=true := by
    rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne]; dsimp [Hole.place,slantChart]; omega
  have dead:=Oblique.noFuture (k:=j) added diag
  rw [opp_mk] at dead; exact dead edge

set_option maxHeartbeats 2000000 in
theorem wallDiagonalPair {w : ℕ} {p q : Point} (mem : mkEdge p q∈(oblique w).walls)
    (diag : p.1≠q.1 ∧ p.2≠q.2) : obDiagonal w p q ∨ obDiagonal w q p := by
  rcases Finset.mem_union.mp mem with rear|roof
  · obtain ⟨i,_,edge⟩:=Finset.mem_biUnion.mp rear
    rcases Finset.mem_insert.mp edge with eq|eq
    · rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp at diag <;> omega
    · rcases in_mk_edge (Finset.mem_singleton.mp eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp at diag <;> omega
  · obtain ⟨i,ir,edge⟩:=Finset.mem_biUnion.mp roof
    have bound:=Finset.mem_range.mp ir
    rcases Finset.mem_insert.mp edge with eq|eq
    · rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        dsimp [obDiagonal,roofDiagonal,obLip,Prod.swap] at * <;> omega
    · rcases in_mk_edge (Finset.mem_singleton.mp eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        dsimp [obDiagonal,roofDiagonal,obLip,Prod.swap] at * <;> omega

/-- Canonical geometric alternatives for an accepted *watched* edge.
The final two alternatives are exactly the rear/end tangencies whose
history matters through an interior opposing diagonal. -/
theorem watchShape {h : Hole} {d : ℤ} {p q : Point}
    (watched : AcceptedReplay.Watch (h.inside d) (h.gate d) (oblique h.w).walls (mkEdge p q))
    (close : Adjacent p q) :
    eitherPair h d p q ∧
      (obInside h.w p ∨ obInside h.w q ∨ obTangent h.w p q ∨ obTangent h.w q p) := by
  rcases watched.2.2 with direct|⟨diag,cross⟩
  · rw [AcceptedReplay.Direct] at direct
    rcases mk_cases p q with eq|eq <;> rw [eq] at direct <;> dsimp at direct
    · exact ⟨Or.inl ⟨direct.1,direct.2.1⟩,direct.2.2.elim (fun l => Or.inl l.1) (fun r => Or.inr (Or.inl r.1))⟩
    · exact ⟨Or.inl ⟨direct.2.1,direct.1⟩,direct.2.2.elim (fun l => Or.inr (Or.inl l.1)) (fun r => Or.inl r.1)⟩
  · rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at diag
    rw [opp_mk,AcceptedReplay.Direct] at cross
    let c : Point := (p.1,q.2)
    let b : Point := (q.1,p.2)
    change h.gate d (mkEdge c b).1 ∧ h.gate d (mkEdge c b).2 ∧
      (h.inside d (mkEdge c b).1 ∨ h.inside d (mkEdge c b).2) at cross
    have cdata : (h.gate d c ∧ h.gate d b) ∧ (obInside h.w c ∨ obInside h.w b) := by
      rcases mk_cases c b with eq|eq <;> rw [eq] at cross <;> dsimp only at cross
      · exact ⟨⟨cross.1,cross.2.1⟩,cross.2.2.imp And.left And.left⟩
      · exact ⟨⟨cross.2.1,cross.1⟩,(cross.2.2.imp And.left And.left).symm⟩
    refine ⟨Or.inr cdata.1,?_⟩
    have hsize : (2:ℤ) ≤ h.w := by exact_mod_cast h.size
    have neq : c.1≠b.1 ∧ c.2≠b.2 := ⟨diag.1,Ne.symm diag.2⟩
    have adj1 : Adjacent c b := by dsimp [c,b,Adjacent] at *; omega
    have adj2 : Adjacent b c := by dsimp [c,b,Adjacent] at *; omega
    have cases : obInside h.w p ∨ obInside h.w q ∨ obDiagonal h.w p q ∨ obDiagonal h.w q p ∨
        obTangent h.w p q ∨ obTangent h.w q p := by
      rcases cdata.2 with ci|bi
      · have a:=obOtherCorners hsize ci adj2 neq.1.symm neq.2.symm
        change obInside h.w q ∨ obInside h.w p ∨ obDiagonal h.w q p ∨ obDiagonal h.w p q ∨
          obTangent h.w q p ∨ obTangent h.w p q at a; tauto
      · exact obOtherCorners hsize bi adj1 neq.1 neq.2
    rcases cases with a|a|a|a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact False.elim (watched.2.1 (obWallDiag a))
    · exact False.elim (watched.2.1 (mk_swap _ _ ▸ obWallDiag a))
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr a))

/-- The physical emitter of an accepted watched edge is an admitted interior
tip or exactly one of the child nozzles at the corresponding relative tick. -/
theorem watchEntry (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p q u : Point)
    (watched : AcceptedReplay.Watch (h.inside d) (h.gate d) (oblique h.w).walls (mkEdge p q))
    (gp : h.gate d p) (adj : Adjacent p q)
    (live : (h.place p,u)∈(run (diamond d) (h.start+t)).live)
    (dir : (q.1-p.1,q.2-p.2)∈branchDirs ((h.place p).1-u.1,(h.place p).2-u.2))
    (add : mkEdge (h.place p) (h.place q)∈accepted (diamond d) (h.start+t+1) (run (diamond d) (h.start+t))) :
    h.inside d p ∨ (p,q)∈obJets h.w (t+1) := by
  obtain ⟨gates,whereAt⟩:=watchShape watched adj
  by_cases inside : obInside h.w p
  · exact Or.inl ⟨inside,gp⟩
  right
  rcases whereAt with cut|other|tg|tg
  · exact False.elim (inside cut)
  · have barrier:=obBarrier (by have hw:=h.size; exact_mod_cast (by omega : 0 < h.w)) other inside adj
    rcases barrier with wall|⟨dx,dy,se⟩
    · exact wallEntry h d wide t p q u wall gp live dir other
    · exact False.elim (opposingRoof h d wide _ p q gates se ⟨dx,dy⟩ add)
  · exact wallTangent h d wide t p q u (Or.inl tg) gp live dir
  · exact wallTangent h d wide t p q u (Or.inr tg) gp live dir

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

instance (d : ℤ) (p : Point) : Decidable (admitted d p) := by unfold admitted; infer_instance

def Hole.offset (h : Hole) : Point := (-(2*h.a+h.row),-(1+h.a+2*h.row-h.w))
def Hole.outer (h : Hole) (d : ℤ) : Script := Shift.script h.offset (diamond d)
def Hole.child (h : Hole) (d : ℤ) : Script :=
  Mirror.cutRoom h.w (fun p => decide (admitted d (h.place p)))

@[simp] theorem Hole.project (h : Hole) (p : Point) : Shift.put h.offset (h.place p)=p := by
  apply Prod.ext <;> dsimp [Hole.offset,Hole.place,slantChart,Shift.put] <;> ring

@[simp] theorem Hole.lift (h : Hole) (p : Point) : Shift.pull h.offset p=h.place p := by
  apply Prod.ext <;> dsimp [Hole.offset,Hole.place,slantChart,Shift.pull] <;> ring

@[simp] theorem Hole.downMk (h : Hole) (p q : Point) :
    Shift.down h.offset (mkEdge p q)=mkEdge (h.place p) (h.place q) := by
  apply (Shift.edgeInj (o:=h.offset)).mp; simp

theorem localOld (h : Hole) (d : ℤ) (t : ℕ) (e : Edge) :
    e∈(run (h.outer d) t).edges ↔ Shift.down h.offset e∈(run (diamond d) t).edges := by
  rw [Hole.outer,Shift.runImage]
  simpa only [Shift.state,Shift.edgeDown] using Shift.memEdges h.offset (Shift.down h.offset e) (run (diamond d) t).edges

theorem localSeen (h : Hole) (d : ℤ) (t : ℕ) (p : Point) :
    p∈vertices (run (h.outer d) t).edges ↔ h.place p∈vertices (run (diamond d) t).edges := by
  rw [Hole.outer,Shift.runImage]
  simpa only [Shift.state,Hole.project] using Shift.occupied h.offset (run (diamond d) t).edges (h.place p)

theorem localTip (h : Hole) (d : ℤ) (t : ℕ) (p u : Point) :
    (p,u)∈(run (h.outer d) t).live ↔ (h.place p,h.place u)∈(run (diamond d) t).live := by
  rw [Hole.outer,Shift.runImage]
  simpa only [Shift.state,Shift.edge,Hole.project] using Shift.memEdges h.offset (h.place p,h.place u) (run (diamond d) t).live

theorem localOffers (h : Hole) (d : ℤ) (t : ℕ) (e : Edge) :
    e∈offers (h.outer d) (t+1) (run (h.outer d) t) ↔
      Shift.down h.offset e∈offers (diamond d) (t+1) (run (diamond d) t) := by
  rw [Hole.outer,Shift.runImage]
  simpa only [Shift.edgeDown] using Shift.offersIff h.offset (diamond d) (t+1) (run (diamond d) t) (Shift.down h.offset e)

theorem localFree (h : Hole) (d : ℤ) (t : ℕ) (e : Edge) :
    e∈free (h.outer d) (t+1) (run (h.outer d) t) ↔
      Shift.down h.offset e∈free (diamond d) (t+1) (run (diamond d) t) := by
  rw [Hole.outer,Shift.runImage]
  simpa only [Shift.edgeDown] using Shift.freeIff h.offset (diamond d) (t+1) (run (diamond d) t) (Shift.down h.offset e)

theorem localAdds (h : Hole) (d : ℤ) (t : ℕ) (e : Edge) :
    e∈accepted (h.outer d) (t+1) (run (h.outer d) t) ↔
      Shift.down h.offset e∈accepted (diamond d) (t+1) (run (diamond d) t) := by
  rw [Hole.outer,Shift.runImage]
  simpa only [Shift.edgeDown] using Shift.acceptedIff h.offset (diamond d) (t+1) (run (diamond d) t) (Shift.down h.offset e)

theorem interiorAllow (h : Hole) (d : ℤ) (p : Point) (inside : obInside h.w p)
    (gate : admitted d (h.place p)) : (h.outer d).allowed p=(h.child d).allowed p := by
  have rwz : 0 ≤ h.row := by
    by_contra! neg
    have dark:=outsideQuadrant h.a h.row (Or.inr neg)
    have lit:=h.fill h.a le_rfl (by have:=h.size; omega)
    exact zero_ne_one (dark.symm.trans lit)
  have onset:=h.after
  have wp:=h.size
  have g:=gate
  dsimp [Hole.place,slantChart,admitted] at g
  dsimp [obInside] at inside
  have Y : 1 < (h.place p).2 := by dsimp [Hole.place,slantChart]; omega
  have far : (h.place p).1-(h.place p).2 < d-2 := by dsimp [Hole.place,slantChart]; omega
  have above : -4 < (h.place p).1+(h.place p).2 := by dsimp [Hole.place,slantChart]; omega
  have unseen : h.place p∉oldSites := by
    intro hit
    simp only [oldSites,Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with l|l|l|l|l|l <;> rw [l] at Y <;> norm_num at Y
  change decide (-4 < (Shift.pull h.offset p).1+(Shift.pull h.offset p).2 ∧
    (Shift.pull h.offset p).1+(Shift.pull h.offset p).2<d-2 ∧
    -4 < (Shift.pull h.offset p).1-(Shift.pull h.offset p).2 ∧
    (Shift.pull h.offset p).1-(Shift.pull h.offset p).2<d-2 ∧ Shift.pull h.offset p∉oldSites) = decide (admitted d (h.place p))
  rw [Hole.lift]; simp [gate,gate.1,gate.2,far,above,unseen]

theorem parentAcceptsFree (h : Hole) (d : ℤ) (t : ℕ) {e : Edge}
    (hit : e∈free (h.outer d) (t+1) (run (h.outer d) t)) :
    e∈accepted (h.outer d) (t+1) (run (h.outer d) t) := by
  apply (localAdds h d t e).mpr
  have real:=(localFree h d t e).mp hit
  apply Finset.mem_filter.mpr
  refine ⟨real,?_⟩
  rintro ⟨dg,cross⟩
  exact neverSimultaneous (Finset.mem_filter.mp real).1 dg (Finset.mem_filter.mp cross).1

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondTraceFacts
end DiamondTraceFacts
open DiamondTraceFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open AcceptedReplay
instance (h : Hole) (d : ℤ) (p : Point) : Decidable (h.gate d p) := inferInstanceAs (Decidable (admitted d (h.place p)))

def Hole.tracks (h : Hole) (d : ℤ) := Watch (h.inside d) (h.gate d) (oblique h.w).walls

theorem traceStarts (h : Hole) : 0 < h.start := by
  have a:=h.after; have w:=h.size; dsimp [Hole.start]; omega

theorem tipSeen {s : Script} {t : ℕ} {p u : Point} (time : 0 < t)
    (tip : (p,u)∈(run s t).live) : p∈vertices (run s t).edges := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero time.ne'
  have n:=(memArrivals.mp tip).2.2.2
  obtain ⟨e,added,ends⟩:=(neighbor_iff _ _ _).mp n
  apply Finset.mem_biUnion.mpr
  refine ⟨e,Finset.mem_union_right _ added,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> tauto

theorem staticEndpoints (w : ℕ) {e : Edge} (mem : e∈(oblique w).walls) :
    obVertex w e.1 ∧ obVertex w e.2 := by
  have pair {p q : Point} (hp : obVertex w p) (hq : obVertex w q) :
      obVertex w (mkEdge p q).1 ∧ obVertex w (mkEdge p q).2 := by
    rcases mk_cases p q with eq|eq <;> rw [eq] <;> exact ⟨by assumption,by assumption⟩
  rcases Finset.mem_union.mp mem with rear|roof
  · obtain ⟨i,ir,edge⟩:=Finset.mem_biUnion.mp rear
    have cap:=Finset.mem_range.mp ir
    rcases Finset.mem_insert.mp edge with rfl|eq
    · apply pair <;> left <;> dsimp <;> omega
    · obtain rfl:=Finset.mem_singleton.mp eq; apply pair <;> left <;> dsimp <;> omega
  · obtain ⟨i,ir,edge⟩:=Finset.mem_biUnion.mp roof
    have cap:=Finset.mem_range.mp ir
    rcases Finset.mem_insert.mp edge with rfl|eq
    · apply pair <;> exact Or.inr (Or.inl (by dsimp [obRim,obLip]; omega))
    · obtain rfl:=Finset.mem_singleton.mp eq; apply pair <;> exact Or.inr (Or.inr (by dsimp [obRim,obLip]; omega))

private theorem DiamondTraceFacts.offWall {w : ℕ} {p : Point} (inside : obInside w p) : ¬obVertex w p := by
  dsimp [obInside,obVertex,obRim,Prod.swap] at *; omega

private theorem DiamondTraceFacts.recorded {s : Script} {n : ℕ} {z : State} {e : Edge}
    (off : e∈offers s n z) :
    (∃ p u q : Point, (p,u)∈z.live ∧
      (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q=e) ∨ e∈s.jetsAt n := by
  rcases Finset.mem_union.mp off with raw|jet
  · obtain ⟨⟨p,u⟩,tip,out⟩:=Finset.mem_biUnion.mp raw
    obtain ⟨b,delta,eq⟩:=Finset.mem_image.mp out
    exact Or.inl ⟨p,u,(p.1+b.1,p.2+b.2),tip,by simpa using List.mem_toFinset.mp delta,eq⟩
  · exact Or.inr jet

private theorem DiamondTraceFacts.roomBranch {p u q : Point}
    (dir : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : mkEdge p q∈branches p u := by
  exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr dir,by simp⟩

theorem outerOrigin (h : Hole) (d : ℤ) (t : ℕ) {e : Edge}
    (off : e∈offers (h.outer d) (t+1) (run (h.outer d) t)) :
    ∃ p u q : Point, (p,u)∈(run (h.outer d) t).live ∧
      (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q=e := by
  rcases recorded off with branch|jet
  · exact branch
  · simp [Hole.outer,Shift.script,Shift.edges,diamond] at jet

private theorem DiamondTraceFacts.originGate (h : Hole) (d : ℤ) (t : ℕ) {p u : Point}
    (tip : (p,u)∈(run (h.outer d) (h.start+t)).live) : h.gate d p := by
  have phys:=(localTip h d _ p u).mp tip
  have pos:=traceStarts h
  obtain ⟨j,time⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : h.start+t ≠ 0)
  rw [time] at phys
  have bounds:=diamondRecords phys
  exact ⟨bounds.2.1,bounds.2.2.1⟩

theorem shortTurn (h : Hole) (d : ℤ) (t : ℕ) {p u q : Point}
    (tip : (p,u)∈(run (h.outer d) t).live)
    (dir : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : Adjacent p q := by
  have shape:=(allDiamondTips d t ((localTip h d t p u).mp tip)).2.1
  have coords : ((h.place p).1-(h.place u).1,(h.place p).2-(h.place u).2)=(p.1-u.1,p.2-u.2) := by
    dsimp [Hole.place,slantChart]; congr 1 <;> ring
  have dx:=congrArg Prod.fst coords; have dy:=congrArg Prod.snd coords
  dsimp only at dx dy
  rw [dx,dy] at shape
  have next:=AxialChamber.nextDirection shape dir
  unfold AxialChamber.heading at next; split at next <;> dsimp [Adjacent] <;> omega

private theorem DiamondTraceFacts.rawInlet (h : Hole) (d : ℤ) {n : ℕ} {e : Edge} (hit : e∈(h.child d).jetsAt n) :
    ∃ p q, (p,q)∈obJets h.w n ∧ h.gate d p ∧ mkEdge p q=e := by
  obtain ⟨⟨p,q⟩,mem,eq⟩:=Finset.mem_image.mp hit
  obtain ⟨port,ok⟩:=Finset.mem_filter.mp mem
  exact ⟨p,q,port,of_decide_eq_true ok,eq⟩

theorem localInletOffers (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) {e : Edge}
    (hit : e∈(h.child d).jetsAt (t+1)) :
    e∈offers (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t)) := by
  obtain ⟨p,q,jet,gate,rfl⟩:=rawInlet h d hit
  apply (localOffers h d _ _).mpr
  rw [Hole.downMk]; exact wallEmit h d wide t p q jet gate

theorem outerTracked (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) {e : Edge}
    (watch : h.tracks d e)
    (add : e∈accepted (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t))) :
    e∈(h.child d).jetsAt (t+1) ∨ fromInside (h.inside d) (run (h.outer d) (h.start+t)) e := by
  obtain ⟨p,u,q,live,dir,rfl⟩:=outerOrigin h d _ (Mirror.acceptedOffer add)
  have gate:=originGate h d t live
  have adj:=shortTurn h d _ live dir
  have physical:=(localTip h d _ p u).mp live
  have installed:=(localAdds h d _ _).mp add; rw [Hole.downMk] at installed
  have turn : (q.1-p.1,q.2-p.2)∈branchDirs ((h.place p).1-(h.place u).1,(h.place p).2-(h.place u).2) := by
    have coords : ((h.place p).1-(h.place u).1,(h.place p).2-(h.place u).2)=(p.1-u.1,p.2-u.2) := by
      dsimp [Hole.place,slantChart]; congr 1 <;> ring
    rw [coords]; exact dir
  rcases watchEntry h d wide t p q (h.place u) watch gate adj physical turn installed with site|jet
  · exact Or.inr ⟨p,u,site,live,roomBranch dir⟩
  · left
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨jet,decide_eq_true gate⟩,rfl⟩

theorem childTracked (h : Hole) (d : ℤ) (t : ℕ) {e : Edge}
    (off : e∈offers (h.child d) (t+1) (run (h.child d) t)) :
    e∈(h.child d).jetsAt (t+1) ∨ fromInside (h.inside d) (run (h.child d) t) e := by
  rcases recorded off with ⟨p,u,q,live,dir,rfl⟩|jet
  · have info:=cutConfined h.w (by have:=h.size; omega) _ t live
    exact Or.inr ⟨p,u,⟨info.1,of_decide_eq_true info.2⟩,live,roomBranch dir⟩
  · exact Or.inl jet

private theorem DiamondTraceFacts.watchingArrival (h : Hole) (d : ℤ) {A : Finset Edge} {e : Edge} {p : Point}
    (inside : h.inside d p) (fresh : p∉vertices A) (endpt : touches e p)
    (repr : ∃ a b, mkEdge a b=e ∧ h.gate d a ∧ a∈vertices A) : h.tracks d e := by
  obtain ⟨a,b,rfl,gate,old⟩:=repr
  have bp : b=p := by
    rcases mk_cases a b with eq|eq <;> rw [eq] at endpt <;> dsimp [touches] at endpt <;> rcases endpt with rfl|rfl <;> first | rfl | exact False.elim (fresh old)
  apply watchArrival inside endpt (canon_mk _ _)
  · intro wall
    have sites:=staticEndpoints h.w wall
    exact offWall inside.1 (endpt.elim (fun l => l ▸ sites.1) (fun r => r ▸ sites.2))
  · rw [←bp] at inside; rcases mk_cases a b with eq|eq <;> rw [eq] <;> exact ⟨by first | exact gate | exact inside.2,by first | exact gate | exact inside.2⟩

theorem outerArrival (h : Hole) (d : ℤ) (t : ℕ) {e : Edge} {p : Point}
    (inside : h.inside d p) (fresh : p∉vertices (run (h.outer d) (h.start+t)).edges)
    (add : e∈accepted (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t))) (endpt : touches e p) :
    h.tracks d e := by
  obtain ⟨a,u,b,tip,_,eq⟩:=outerOrigin h d _ (Mirror.acceptedOffer add)
  exact watchingArrival h d inside fresh endpt ⟨a,b,eq,originGate h d t tip,tipSeen (by have:=traceStarts h; omega) tip⟩

theorem childArrival (h : Hole) (d : ℤ) (t : ℕ) {e : Edge} {p : Point}
    (inside : h.inside d p) (fresh : p∉vertices (run (h.child d) t).edges)
    (add : e∈accepted (h.child d) (t+1) (run (h.child d) t)) (endpt : touches e p) :
    h.tracks d e := by
  apply watchingArrival h d inside fresh endpt
  rcases recorded (Mirror.acceptedOffer add) with ⟨a,u,b,tip,_,eq⟩|jet
  · have st:=cutConfined h.w (by have:=h.size; omega) _ t tip
    have tp : 0 < t := by
      by_contra! le; have z : t=0 := by omega
      rw [z] at tip; exact Finset.notMem_empty _ tip
    exact ⟨a,b,eq,of_decide_eq_true st.2,tipSeen tp tip⟩
  · obtain ⟨a,b,port,gate,eq⟩:=rawInlet h d jet
    have wall : obVertex h.w a := by
      unfold obJets at port; split at port
      next cond =>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at port
        rcases port with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obVertex,obRim,obLip,Prod.swap] <;> omega
      next => simp at port
    obtain ⟨g,old,ends⟩:=Finset.mem_biUnion.mp (obStaticSite (by have:=h.size; omega) wall)
    have includes (n : ℕ) : (h.child d).walls⊆(run (h.child d) n).edges := by
      induction n with
      | zero => exact fun _ m => m
      | succ n ih => exact fun _ m => Finset.mem_union_left _ (ih m)
    exact ⟨a,b,eq,gate,Finset.mem_biUnion.mpr ⟨g,includes t old,ends⟩⟩

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal.East
namespace DiamondAxialTransferFacts
end DiamondAxialTransferFacts
open DiamondAxialTransferFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open AcceptedReplay
instance (s : Seed) (d : ℤ) (p : Point) : Decidable (axisEligible s d p) :=
  inferInstanceAs (Decidable ((axialChart s p).1+|(axialChart s p).2|<d-2))

structure Chamber where
  seed : Seed
  size : 2 ≤ seed.H

theorem Chamber.scale (h : Chamber) : 2 ≤ h.seed.r := by
  have:=h.size; dsimp [Seed.r]; omega

def Chamber.place (h : Chamber) (p : Point) := axialChart h.seed p
def Chamber.offset (h : Chamber) : Point := (-(2*(h.seed.r:ℤ)-4),-h.seed.y)
def Chamber.start (h : Chamber) := axialStart h.seed
def Chamber.outer (h : Chamber) (d : ℤ) := Shift.script h.offset (diamond d)
def Chamber.keep (h : Chamber) (d : ℤ) (p : Point) : Bool :=
  decide ((h.place p).1+|(h.place p).2|<d-2)
def Chamber.child (h : Chamber) (d : ℤ) := withCuts (Frozen.axial h.seed.H).walls (axialJets h.seed.H) (h.keep d)

@[simp] theorem Chamber.project (h : Chamber) (p : Point) : Shift.put h.offset (h.place p)=p := by
  apply Prod.ext <;> dsimp [Chamber.offset,Chamber.place,axialChart,Shift.put] <;> ring

@[simp] theorem Chamber.lift (h : Chamber) (p : Point) : Shift.pull h.offset p=h.place p := by
  apply Prod.ext <;> dsimp [Chamber.offset,Chamber.place,axialChart,Shift.pull] <;> ring

@[simp] theorem Chamber.downMk (h : Chamber) (p q : Point) :
    Shift.down h.offset (mkEdge p q)=mkEdge (h.place p) (h.place q) := by
  apply (Shift.edgeInj (o:=h.offset)).mp; simp
theorem localSeen (h : Chamber) (d : ℤ) (t : ℕ) (p : Point) :
    p∈vertices (run (h.outer d) t).edges ↔ h.place p∈vertices (run (diamond d) t).edges := by
  rw [Chamber.outer,Shift.runImage]
  simpa only [Shift.state,Chamber.project] using Shift.occupied h.offset (run (diamond d) t).edges (h.place p)

theorem localTip (h : Chamber) (d : ℤ) (t : ℕ) (p u : Point) :
    (p,u)∈(run (h.outer d) t).live ↔ (h.place p,h.place u)∈(run (diamond d) t).live := by
  rw [Chamber.outer,Shift.runImage]
  simpa only [Shift.state,Shift.edge,Chamber.project] using Shift.memEdges h.offset (h.place p,h.place u) (run (diamond d) t).live

theorem localOffers (h : Chamber) (d : ℤ) (t : ℕ) (e : Edge) :
    e∈offers (h.outer d) (t+1) (run (h.outer d) t) ↔
      Shift.down h.offset e∈offers (diamond d) (t+1) (run (diamond d) t) := by
  rw [Chamber.outer,Shift.runImage]
  simpa only [Shift.edgeDown] using Shift.offersIff h.offset (diamond d) (t+1) (run (diamond d) t) (Shift.down h.offset e)

theorem localFree (h : Chamber) (d : ℤ) (t : ℕ) (e : Edge) :
    e∈free (h.outer d) (t+1) (run (h.outer d) t) ↔
      Shift.down h.offset e∈free (diamond d) (t+1) (run (diamond d) t) := by
  rw [Chamber.outer,Shift.runImage]
  simpa only [Shift.edgeDown] using Shift.freeIff h.offset (diamond d) (t+1) (run (diamond d) t) (Shift.down h.offset e)

theorem localAdds (h : Chamber) (d : ℤ) (t : ℕ) (e : Edge) :
    e∈accepted (h.outer d) (t+1) (run (h.outer d) t) ↔
      Shift.down h.offset e∈accepted (diamond d) (t+1) (run (diamond d) t) := by
  rw [Chamber.outer,Shift.runImage]
  simpa only [Shift.edgeDown] using Shift.acceptedIff h.offset (diamond d) (t+1) (run (diamond d) t) (Shift.down h.offset e)

theorem parentAcceptsFree (h : Chamber) (d : ℤ) (t : ℕ) {e : Edge}
    (hit : e∈free (h.outer d) (t+1) (run (h.outer d) t)) :
    e∈accepted (h.outer d) (t+1) (run (h.outer d) t) := by
  apply (localAdds h d t e).mpr
  have real:=(localFree h d t e).mp hit
  apply Finset.mem_filter.mpr
  refine ⟨real,?_⟩
  rintro ⟨dg,cross⟩
  exact neverSimultaneous (Finset.mem_filter.mp real).1 dg (Finset.mem_filter.mp cross).1


theorem properTime (h : Chamber) : (h.start:ℤ)=2*(h.seed.r:ℤ)-4 := (axialStamp _ h.scale).1

theorem gateActual (h : Chamber) (d : ℤ) (wide : 4≤d) (t : ℕ) {p u : Point}
    (tip : (p,u)∈(run (h.outer d) t).live) : axisEligible h.seed d p := by
  have real:=(localTip h d t p u).mp tip
  change axialGate d (h.place p)
  cases t with
  | zero =>
    change (h.place p,h.place u)∈diamondSeeds at real
    simp only [diamondSeeds,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at real
    rcases real with ⟨a,_⟩|⟨a,_⟩ <;> unfold axialGate <;> rw [a] <;> norm_num <;> omega
  | succ t =>
    have b:=diamondRecords real
    dsimp [axialGate]; rw [abs_eq_max_neg]; omega

theorem gateInside (h : Chamber) (d : ℤ) (p : Point) (inside : axisInterior h.seed d p) :
    (h.outer d).allowed p=(h.child d).allowed p := by
  obtain ⟨geo,gate⟩:=inside
  have g : (h.place p).1+|(h.place p).2|<d-2 := gate
  have x : 0 < (h.place p).1 := by
    have:=h.scale; dsimp [sideInside] at geo; dsimp [Chamber.place,axialChart]; omega
  have near : -4 < (h.place p).1-|(h.place p).2| := by
    have sr:=h.scale
    dsimp [sideInside] at geo
    dsimp [Chamber.place,axialChart,Seed.y,Seed.r]; rw [abs_eq_max_neg]
    dsimp [Seed.r] at sr; omega
  have clear : h.place p∉oldSites := by
    intro mem
    simp only [oldSites,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with eq|eq|eq|eq|eq|eq <;> rw [eq] at x <;> norm_num at x
  change allowedDiamond d (Shift.pull h.offset p)=h.keep d p
  rw [Chamber.lift]
  apply Bool.eq_iff_iff.mpr
  simp only [Chamber.keep,allowedDiamond,decide_eq_true_eq]
  rw [abs_eq_max_neg] at g near ⊢; simp [clear]; omega

theorem localVacant (h : Chamber) (d : ℤ) (p : Point) (inside : sideInside (2*h.seed.H) p) :
    p∉vertices (run (h.outer d) h.start).edges := by
  intro old
  have seen:=(seenEnvelope d h.start ((localSeen h d _ p).mp old)).1
  have clk:=properTime h
  dsimp [Chamber.place,axialChart] at seen; dsimp [sideInside] at inside; omega

private theorem DiamondAxialTransferFacts.sideEnds {H : ℕ} {e : Edge} (hit : e∈(Frozen.axial H).walls) :
    sideVertex (2*H) e.1 ∧ sideVertex (2*H) e.2 := by
  have pair {a b : Point} (l : sideVertex (2*H) a) (r : sideVertex (2*H) b) :
      sideVertex (2*H) (mkEdge a b).1 ∧ sideVertex (2*H) (mkEdge a b).2 := by
    rcases mk_cases a b with eq|eq <;> rw [eq] <;> exact ⟨by assumption,by assumption⟩
  rcases Finset.mem_union.mp hit with rear|roof
  · obtain ⟨i,ir,edge⟩:=Finset.mem_biUnion.mp rear
    have cap:=Finset.mem_range.mp ir
    rcases Finset.mem_insert.mp edge with rfl|eq
    · apply pair <;> left <;> dsimp <;> omega
    · obtain rfl:=Finset.mem_singleton.mp eq; apply pair <;> left <;> dsimp <;> omega
  · obtain ⟨i,ir,edge⟩:=Finset.mem_biUnion.mp roof
    have cap:=Finset.mem_range.mp ir
    rcases Finset.mem_insert.mp edge with rfl|eq
    · apply pair <;> right <;> dsimp [sideLip] <;> omega
    · obtain rfl:=Finset.mem_singleton.mp eq; apply pair <;> right <;> dsimp [sideLip] <;> omega

set_option maxHeartbeats 1800000 in
theorem geometricWall {H : ℕ} {p q : Point} (hit : mkEdge p q∈(Frozen.axial H).walls)
    (dg : p.1≠q.1 ∧ p.2≠q.2) : sideDiagonal (2*H) p q ∨ sideDiagonal (2*H) q p := by
  rcases Finset.mem_union.mp hit with rear|roof
  · obtain ⟨i,ir,edge⟩:=Finset.mem_biUnion.mp rear
    have cap:=Finset.mem_range.mp ir
    rcases Finset.mem_insert.mp edge with eq|eq
    · rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideDiagonal] at * <;> omega
    · rcases in_mk_edge (Finset.mem_singleton.mp eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideDiagonal] at * <;> omega
  · obtain ⟨i,ir,edge⟩:=Finset.mem_biUnion.mp roof
    have cap:=Finset.mem_range.mp ir
    rcases Finset.mem_insert.mp edge with eq|eq
    · rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideDiagonal,sideLip] at * <;> omega
    · rcases in_mk_edge (Finset.mem_singleton.mp eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideDiagonal,sideLip] at * <;> omega

private theorem DiamondAxialTransferFacts.recorded {s : Script} {n : ℕ} {z : State} {e : Edge}
    (off : e∈offers s n z) :
    (∃ p u q : Point, (p,u)∈z.live ∧
      (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q=e) ∨ e∈s.jetsAt n := by
  rcases Finset.mem_union.mp off with raw|jet
  · obtain ⟨⟨p,u⟩,tip,out⟩:=Finset.mem_biUnion.mp raw
    obtain ⟨b,delta,eq⟩:=Finset.mem_image.mp out
    exact Or.inl ⟨p,u,(p.1+b.1,p.2+b.2),tip,by simpa using List.mem_toFinset.mp delta,eq⟩
  · exact Or.inr jet

private theorem DiamondAxialTransferFacts.roomBranch {p u q : Point}
    (dir : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : mkEdge p q∈branches p u := by
  exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr dir,by simp⟩

theorem outerOrigin (h : Chamber) (d : ℤ) (t : ℕ) {e : Edge}
    (off : e∈offers (h.outer d) (t+1) (run (h.outer d) t)) :
    ∃ p u q : Point, (p,u)∈(run (h.outer d) t).live ∧
      (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q=e := by
  rcases recorded off with branch|jet
  · exact branch
  · simp [Chamber.outer,Shift.script,Shift.edges,diamond] at jet

theorem shortTurn (h : Chamber) (d : ℤ) (t : ℕ) {p u q : Point}
    (tip : (p,u)∈(run (h.outer d) t).live)
    (dir : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : Adjacent p q := by
  have shape:=(allDiamondTips d t ((localTip h d t p u).mp tip)).2.1
  have coords : ((h.place p).1-(h.place u).1,(h.place p).2-(h.place u).2)=(p.1-u.1,p.2-u.2) := by
    dsimp [Chamber.place,axialChart]; congr 1 <;> ring
  have dx:=congrArg Prod.fst coords; have dy:=congrArg Prod.snd coords
  dsimp only at dx dy
  rw [dx,dy] at shape
  have next:=AxialChamber.nextDirection shape dir
  unfold AxialChamber.heading at next; split at next <;> dsimp [Adjacent] <;> omega

private theorem DiamondAxialTransferFacts.rawInlet (h : Chamber) (d : ℤ) {n : ℕ} {e : Edge} (hit : e∈(h.child d).jetsAt n) :
    ∃ p q, (p,q)∈axialJets h.seed.H n ∧ axisEligible h.seed d p ∧ mkEdge p q=e := by
  obtain ⟨⟨p,q⟩,mem,eq⟩:=Finset.mem_image.mp hit
  obtain ⟨port,ok⟩:=Finset.mem_filter.mp mem
  exact ⟨p,q,port,of_decide_eq_true ok,eq⟩

theorem localInletOffers (h : Chamber) (d : ℤ) (wide : 4≤d) (t : ℕ) {e : Edge}
    (hit : e∈(h.child d).jetsAt (t+1)) :
    e∈offers (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t)) := by
  obtain ⟨p,q,jet,gate,rfl⟩:=rawInlet h d hit
  apply (localOffers h d _ _).mpr
  rw [Chamber.downMk]; exact eastWallEmit d wide h.seed h.scale t p q jet gate


private theorem DiamondAxialTransferFacts.outerTracked (h : Chamber) (d : ℤ) (wide : 4≤d) (t : ℕ) {e : Edge}
    (watch : axisWatch h.seed d e)
    (add : e∈accepted (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t))) :
    e∈(h.child d).jetsAt (t+1) ∨ fromInside (axisInterior h.seed d) (run (h.outer d) (h.start+t)) e := by
  obtain ⟨p,u,q,live,dir,rfl⟩:=outerOrigin h d _ (Mirror.acceptedOffer add)
  have gate:=gateActual h d wide _ live
  have adj:=shortTurn h d _ live dir
  have shape:=axialWatchShape watch adj
  by_cases inner : sideInside (2*h.seed.H) p
  · exact Or.inr ⟨p,u,⟨inner,gate⟩,live,roomBranch dir⟩
  have landing:=shape.2.resolve_left inner
  have installed:=(localAdds h d _ _).mp add; rw [Chamber.downMk] at installed
  rcases sideBarrier (by omega) landing inner adj with wall|⟨x,y,seam⟩
  · have coords : ((h.place p).1-(h.place u).1,(h.place p).2-(h.place u).2)=(p.1-u.1,p.2-u.2) := by
      dsimp [Chamber.place,axialChart]; congr 1 <;> ring
    have jet:=axialWallEntry d wide h.seed h.scale t p q (h.place u) wall gate ((localTip h d _ p u).mp live) (coords ▸ dir) landing
    exact Or.inl (Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨jet,decide_eq_true gate⟩,rfl⟩)
  · exact False.elim (axialOpposing h.seed h.scale d wide _ p q shape.1 seam ⟨x,y⟩ installed)

private theorem DiamondAxialTransferFacts.childTracked (h : Chamber) (d : ℤ) (t : ℕ) {e : Edge}
    (off : e∈offers (h.child d) (t+1) (run (h.child d) t)) :
    e∈(h.child d).jetsAt (t+1) ∨ fromInside (axisInterior h.seed d) (run (h.child d) t) e := by
  rcases recorded off with ⟨p,u,q,live,dir,rfl⟩|jet
  · have info:=Oblique.capturedAxial h.seed.H (by have:=h.size; omega) (h.keep d) t p u live
    exact Or.inr ⟨p,u,⟨info.1,of_decide_eq_true info.2.1⟩,live,roomBranch dir⟩
  · exact Or.inl jet

private theorem DiamondAxialTransferFacts.offWall {H : ℕ} {p : Point} (i : sideInside (2*H) p) (rim : sideVertex (2*H) p) : False := by
  dsimp [sideInside,sideVertex] at *; omega

private theorem DiamondAxialTransferFacts.above (h : Chamber) {p : Point} (inner : sideInside (2*h.seed.H) p) : 0 < (h.place p).1 := by
  have:=h.scale; dsimp [Chamber.place,axialChart]; dsimp [sideInside] at inner; omega

private theorem DiamondAxialTransferFacts.offSeeds {p : Point} (ahead : 0<p.1) : p∉oldSites := by
  intro hit
  simp only [oldSites,Finset.mem_insert,Finset.mem_singleton] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at ahead

private theorem DiamondAxialTransferFacts.watchingArrival (h : Chamber) (d : ℤ) {e : Edge} {p : Point}
    (inside : axisInterior h.seed d p) (endpt : touches e p)
    (repr : ∃ a b, mkEdge a b=e ∧ axisEligible h.seed d a ∧ a≠p) : axisWatch h.seed d e := by
  obtain ⟨a,b,rfl,gate,other⟩:=repr
  have bp : b=p := by
    rcases mk_cases a b with eq|eq <;> rw [eq] at endpt <;> dsimp [touches] at endpt <;> tauto
  apply watchArrival inside endpt (canon_mk _ _)
  · intro wall
    have ends:=sideEnds wall
    exact offWall inside.1 (endpt.elim (fun l=> l ▸ ends.1) (fun r=> r ▸ ends.2))
  · rw [←bp] at inside; rcases mk_cases a b with eq|eq <;> rw [eq] <;> exact ⟨by first | exact gate | exact inside.2,by first | exact gate | exact inside.2⟩

private theorem DiamondAxialTransferFacts.outerArrival (h : Chamber) (d : ℤ) (wide : 4≤d) (t : ℕ) {e : Edge} {p : Point}
    (inside : axisInterior h.seed d p) (fresh : p∉vertices (run (h.outer d) (h.start+t)).edges)
    (add : e∈accepted (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t))) (endpt : touches e p) :
    axisWatch h.seed d e := by
  obtain ⟨a,u,b,tip,_,eq⟩:=outerOrigin h d _ (Mirror.acceptedOffer add)
  apply watchingArrival h d inside endpt
  refine ⟨a,b,eq,gateActual h d wide _ tip,?_⟩
  rintro rfl
  rcases tipOld d _ ((localTip h d _ _ _).mp tip) with old|seed
  · exact fresh ((localSeen h d _ _).mpr old)
  · exact offSeeds (above h inside.1) seed

private theorem DiamondAxialTransferFacts.childArrival (h : Chamber) (d : ℤ) (t : ℕ) {e : Edge} {p : Point}
    (inside : axisInterior h.seed d p) (fresh : p∉vertices (run (h.child d) t).edges)
    (add : e∈accepted (h.child d) (t+1) (run (h.child d) t)) (endpt : touches e p) :
    axisWatch h.seed d e := by
  obtain ⟨a,b,eq,old,allowed⟩:=Oblique.axialEmitter (h.keep d) (by have:=h.size; omega) add
  apply watchingArrival h d inside endpt
  exact ⟨a,b,eq,of_decide_eq_true allowed,fun same=>fresh (same ▸ old)⟩


private theorem DiamondAxialTransferFacts.noOldWatched (h : Chamber) (d : ℤ) {e : Edge}
    (seen : e∈(run (h.outer d) h.start).edges) (watched : axisWatch h.seed d e) : False := by
  have bounds (p : Point) (endp : p=e.1 ∨ p=e.2) : p.1 ≤ 0 := by
    have old : p∈vertices (run (h.outer d) h.start).edges :=
      Finset.mem_biUnion.mpr ⟨e,seen,by simp only [Finset.mem_insert,Finset.mem_singleton]; exact endp⟩
    have limit:=(seenEnvelope d _ ((localSeen h d _ p).mp old)).1
    have stamp:=properTime h; dsimp [Chamber.place,axialChart] at limit; omega
  have l:=bounds e.1 (Or.inl rfl); have r:=bounds e.2 (Or.inr rfl)
  have inner {p : Point} (hit : axisInterior h.seed d p) : 0 < p.1 := by
    have a:=hit.1; dsimp [sideInside] at a; omega
  rcases watched.2.2 with direct|⟨_,cross⟩
  · rcases direct.2.2 with a|a <;> have:=inner a <;> omega
  · have sides:=cross.2.2
    have canon:=watched.1
    change mkEdge e.1 e.2=e at canon
    rw [←canon,opp_mk] at sides
    rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with eq|eq <;> rw [eq] at sides <;>
      dsimp only at sides <;> rcases sides with a|a <;> have v:=inner a <;> dsimp at v <;> omega

private theorem DiamondAxialTransferFacts.noChildInterior (h : Chamber) (d : ℤ) (p : Point) (inner : sideInside (2*h.seed.H) p) :
    p∉vertices (run (h.child d) 0).edges := by
  intro old
  obtain ⟨e,wall,endp⟩:=Finset.mem_biUnion.mp old
  have ends:=sideEnds wall
  rcases Finset.mem_insert.mp endp with a|a
  · exact offWall inner (a ▸ ends.1)
  · exact offWall inner ((Finset.mem_singleton.mp a) ▸ ends.2)

private theorem DiamondAxialTransferFacts.ready (h : Chamber) (d : ℤ) : Fits (axisInterior h.seed d) (axisWatch h.seed d)
    (run (h.outer d) h.start) (run (h.child d) 0) := by
  constructor
  · intro e w; exact iff_of_false (fun seen=>noOldWatched h d seen w) w.2.1
  · intro p i; exact iff_of_false (localVacant h d p i.1) (noChildInterior h d p i.1)
  · intro p u i
    apply iff_of_false _ (Finset.notMem_empty _)
    intro live
    rcases tipOld d _ ((localTip h d _ p u).mp live) with o|o
    · exact localVacant h d p i.1 ((localSeen h d _ p).mpr o)
    · exact offSeeds (above h i.1) o

private theorem DiamondAxialTransferFacts.wallCross (h : Chamber) (d : ℤ) (wide : 4≤d) (t : ℕ) {e : Edge}
    (watched : axisWatch h.seed d e)
    (add : e∈accepted (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t)))
    (diag : isDiag e=true) : oppDiag e∉(h.child d).walls := by
  obtain ⟨p,u,q,tip,dir,rfl⟩:=outerOrigin h d _ (Mirror.acceptedOffer add)
  have adj:=shortTurn h d _ tip dir
  have elig:=(axialWatchShape watched adj).1
  have physical:=(localAdds h d _ _).mp add; rw [Chamber.downMk] at physical
  rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at diag
  rw [opp_mk]
  intro rim
  have shape:=geometricWall rim ⟨diag.1,diag.2.symm⟩
  exact axialOpposing h.seed h.scale d wide _ p q elig shape diag physical

set_option maxHeartbeats 1800000 in
theorem axialEvidence (h : Chamber) (d : ℤ) (wide : 4≤d) (t : ℕ) :
    Evidence (axisInterior h.seed d) (axisWatch h.seed d) (h.outer d) (h.child d) (h.start+t+1) (t+1)
      (run (h.outer d) (h.start+t)) (run (h.child d) t) where
  allow i := gateInside h d _ i
  allowEdge _ := rfl
  shadow w dg := watchShadow w dg
  barriers := by
    induction t with
    | zero => exact fun _ mem=>mem
    | succ t ih => exact fun _ mem=>Finset.mem_union_left _ (ih mem)
  noWallCross w add dg := DiamondAxialTransferFacts.wallCross h d wide t w add dg
  parentAccepts _ f := parentAcceptsFree h d _ f
  emit _ j := localInletOffers h d wide t j
  enter w ad := DiamondAxialTransferFacts.outerTracked h d wide t w ad
  localize _ off := DiamondAxialTransferFacts.childTracked h d t off
  watchedOuter i f add hit := DiamondAxialTransferFacts.outerArrival h d wide t i f add hit
  watchedLocal i f add hit := DiamondAxialTransferFacts.childArrival h d t i f add hit

/-- Every directed fresh record strictly inside an actual eastern dyadic
chamber is exactly the canonical axial process with both physical far caps. -/
theorem axialLive (h : Chamber) (d : ℤ) (wide : 4≤d) (t : ℕ) (p u : Point)
    (inside : axisInterior h.seed d p) :
    (h.place p,h.place u)∈(run (diamond d) (h.start+t)).live ↔ (p,u)∈(run (h.child d) t).live := by
  obtain ⟨_,_,tips⟩:=runFits (h.outer d) (h.child d) h.start (DiamondAxialTransferFacts.ready h d) (axialEvidence h d wide) t
  exact (localTip h d _ p u).symm.trans (tips inside)

end ToothpickGrowth.DiamondPortal.East
end

section

namespace ToothpickGrowth.DiamondPortal

/-- Global origin of an axial hole of half-width h in the east Pascal gasket. -/
def baseX (I J h : ℤ) := 2*(I+J+h)-4
def cap (d I J h : ℤ) := d-3*I-J-h+2
/-- The one admissible strictly partial cut comes from an odd multiple of
the scale. The other possibilities leave the entire triangle or remove it. -/
theorem cutTypes {d I J h : ℤ} (hp : 0<h) (hd : 2*h∣d) (ih : 2*h∣I) (jh : 2*h∣J) :
    cap d I J h≤2-h ∨ cap d I J h=h+2 ∨ 3*h+2≤cap d I J h := by
  obtain ⟨rd,rfl⟩:=hd
  obtain ⟨ri,rfl⟩:=ih
  obtain ⟨rj,rfl⟩:=jh
  let m:=rd-3*ri-rj
  have rep : cap (2*h*rd) (2*h*ri) (2*h*rj) h=(2*m-1)*h+2 := by unfold cap m; ring
  rw [rep]
  rcases lt_trichotomy m 1 with low|mid|hi
  · left
    have := mul_le_mul_of_nonneg_right (show 2*m-1≤ -1 by omega) hp.le
    linarith
  · right;left;rw [mid];ring
  · right;right
    have := mul_le_mul_of_nonneg_right (show 3≤2*m-1 by omega) hp.le
    linarith
/-- Deadline when a full axial room takes at most twice its half-width. -/
theorem fullDeadline {d I J h : ℤ} (a : 3*h+2≤cap d I J h) (b : 3*h+2≤cap d J I h) :
    baseX I J h + 2*h ≤ d-4 := by unfold baseX cap at *; omega
end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal.East
namespace EastCutsFacts
end EastCutsFacts
open EastCutsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

abbrev room (h : ℕ) (P : Point→Bool) := withCuts (Frozen.axial h).walls (axialJets h) P

def upperMask (c : ℤ) (p : Point) := decide (p.1+p.2<c)
def lowerMask (h : ℕ) (c : ℤ) (p : Point) := decide (p.1+2*(h:ℤ)-p.2<c)

theorem allRoom (h : ℕ) : room h (fun _=>true)=Frozen.axial h := by
  unfold room withCuts Frozen.axial; congr 1; funext t; simp

private theorem EastCutsFacts.stateEquals {a b : State} (e : a.edges=b.edges) (t : a.live=b.live) : a=b := by
  cases a; cases b; simp_all

private theorem EastCutsFacts.jetsEq {w : ℕ} {P Q : Point→Bool}
    (agree : ∀ n p u, (p,u)∈axialJets w n → P p=Q p) (t : ℕ) :
    (room w P).jetsAt t=(room w Q).jetsAt t := by
  apply congrArg unoriented
  ext z
  rcases z with ⟨p,u⟩
  simp only [Finset.mem_filter]
  exact ⟨fun m=>⟨m.1,(agree t p u m.1) ▸ m.2⟩,fun m=>⟨m.1,(agree t p u m.1).symm ▸ m.2⟩⟩

/-- Changing a crop outside the strict chamber and nozzle sources preserves
the entire run, including dormant edges that end beyond the crop. -/
theorem axialCropAgreement (w : ℕ) (wp : 0 < w) (P Q : Point→Bool)
    (cells : ∀ p, sideInside (2*w) p → P p=Q p)
    (nozzles : ∀ n p u, (p,u)∈axialJets w n → P p=Q p) (t : ℕ) :
    run (room w P) t=run (room w Q) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have raw : offers (room w P) (t+1) (run (room w P) t)=
        offers (room w Q) (t+1) (run (room w Q) t) := by
      unfold offers; rw [ih,jetsEq nozzles]
    have freeEq : free (room w P) (t+1) (run (room w P) t)=
        free (room w Q) (t+1) (run (room w Q) t) := by
      unfold free; rw [raw,ih]; rfl
    have add : accepted (room w P) (t+1) (run (room w P) t)=
        accepted (room w Q) (t+1) (run (room w Q) t) := by
      unfold accepted; rw [freeEq]
    apply stateEquals
    · change _∪_=_∪_; rw [add,ih]
    · ext z; obtain ⟨p,u⟩:=z
      by_cases inRoom : sideInside (2*w) p
      · change (p,u)∈arrivals _ _ _ ↔ (p,u)∈arrivals _ _ _
        rw [memArrivals,memArrivals,add,ih]
        change (_ ∧ P p=true ∧ _) ↔ (_ ∧ Q p=true ∧ _)
        rw [cells p inRoom]
      · exact iff_of_false (fun tip=>inRoom (Oblique.capturedAxial w wp P (t+1) p u tip).1)
          (fun tip=>inRoom (Oblique.capturedAxial w wp Q (t+1) p u tip).1)


theorem capData (h : Chamber) (d : ℤ) (p : Point) :
    h.keep d p=true ↔ p.1+p.2<cap d h.seed.U h.seed.V h.seed.H ∧
      p.1+2*(h.seed.H:ℤ)-p.2<cap d h.seed.V h.seed.U h.seed.H := by
  simp only [Chamber.keep,decide_eq_true_eq]
  dsimp [Chamber.place,axialChart,Seed.r,Seed.y,cap]; push_cast
  rw [abs_eq_max_neg]; omega

private theorem EastCutsFacts.jetBounds (h n : ℕ) (p u : Point) (mem : (p,u)∈axialJets h n) :
    3 ≤ p.1 ∧ 0 < p.2 ∧ p.2<2*(h:ℤ) ∧ p.1+p.2<3*h+2 ∧ p.1+2*(h:ℤ)-p.2<3*h+2 ∧
    (2*(h:ℤ)+2 ≤ p.1+p.2 ∨ 2*(h:ℤ)+2 ≤ p.1+2*(h:ℤ)-p.2) := by
  unfold axialJets at mem; split at mem
  next c =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
  next => simp at mem

private theorem EastCutsFacts.cellBounds (h : ℕ) (p : Point) (geo : sideInside (2*h) p) :
    p.1+p.2<3*(h:ℤ)+2 ∧ p.1+2*(h:ℤ)-p.2<3*h+2 := by
  dsimp [sideInside] at geo; omega

theorem bothFull (h : Chamber) (d : ℤ)
    (a : 3*(h.seed.H:ℤ)+2≤cap d h.seed.U h.seed.V h.seed.H)
    (b : 3*(h.seed.H:ℤ)+2≤cap d h.seed.V h.seed.U h.seed.H) (t : ℕ) :
    run (h.child d) t=run (Frozen.axial h.seed.H) t := by
  rw [←allRoom]; apply axialCropAgreement _ (by have:=h.size; omega)
  · intro p i; apply (capData h d p).mpr; have:=cellBounds _ _ i; omega
  · intro n p u j; apply (capData h d p).mpr; have:=jetBounds _ _ _ _ j; omega

theorem lowerFull (h : Chamber) (d : ℤ) (c : ℤ)
    (a : cap d h.seed.U h.seed.V h.seed.H=c)
    (b : 3*(h.seed.H:ℤ)+2≤cap d h.seed.V h.seed.U h.seed.H) (t : ℕ) :
    run (h.child d) t=run (room h.seed.H (upperMask c)) t := by
  apply axialCropAgreement _ (by have:=h.size; omega)
  · intro p i; apply Bool.eq_iff_iff.mpr; rw [capData,a]; simp only [upperMask,decide_eq_true_eq]; have:=cellBounds _ _ i; omega
  · intro n p u j; apply Bool.eq_iff_iff.mpr; rw [capData,a]; simp only [upperMask,decide_eq_true_eq]; have:=jetBounds _ _ _ _ j; omega

theorem upperFull (h : Chamber) (d : ℤ) (c : ℤ)
    (a : 3*(h.seed.H:ℤ)+2≤cap d h.seed.U h.seed.V h.seed.H)
    (b : cap d h.seed.V h.seed.U h.seed.H=c) (t : ℕ) :
    run (h.child d) t=run (room h.seed.H (lowerMask h.seed.H c)) t := by
  apply axialCropAgreement _ (by have:=h.size; omega)
  · intro p i; apply Bool.eq_iff_iff.mpr; rw [capData,b]; simp only [lowerMask,decide_eq_true_eq]; have:=cellBounds _ _ i; omega
  · intro n p u j; apply Bool.eq_iff_iff.mpr; rw [capData,b]; simp only [lowerMask,decide_eq_true_eq]; have:=jetBounds _ _ _ _ j; omega

theorem inert (h : Chamber) (d : ℤ) (off : ∀ n p u, (p,u)∈axialJets h.seed.H n → h.keep d p≠true)
    (t : ℕ) : (run (h.child d) t).live=∅ := by
  apply noReturnOfNoJets (t:=0) (s:=h.child d) rfl _ t (Nat.zero_le t)
  intro n _
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e hit
  obtain ⟨⟨p,u⟩,valid,_⟩:=Finset.mem_image.mp hit
  obtain ⟨jet,yes⟩:=Finset.mem_filter.mp valid
  exact off _ _ _ jet yes

theorem noIntake (h : Chamber) (d : ℤ)
    (off : cap d h.seed.U h.seed.V h.seed.H ≤ 2 ∨ cap d h.seed.V h.seed.U h.seed.H ≤ 2 ∨
      (cap d h.seed.U h.seed.V h.seed.H ≤ (h.seed.H:ℤ)+4 ∧
       cap d h.seed.V h.seed.U h.seed.H ≤ (h.seed.H:ℤ)+4)) (t : ℕ) : (run (h.child d) t).live=∅ := by
  apply inert; intro n p u jet yes
  have far:=(capData h d p).mp yes
  have ht:=jetBounds _ _ _ _ jet; have sz:=h.size; omega

theorem silentAfter (h : ℕ) (P : Point→Bool) (empty : (run (room h P) (2*h)).live=∅)
    (t : ℕ) (later : 2*h≤t) : (run (room h P) t).live=∅ := by
  apply noReturnOfNoJets empty _ t later
  intro n hn
  have outside : ¬(4≤n ∧ n≤2*h ∧ n%2=0) := by omega
  simp [room,withCuts,axialJets,outside,unoriented]

end ToothpickGrowth.DiamondPortal.East
end

section

namespace ToothpickGrowth.DiamondPortal.East
namespace EastBudgetFacts
end EastBudgetFacts
open EastBudgetFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem EastBudgetFacts.grid (s : Seed) : 2*s.H∣s.U ∧ 2*s.H∣s.V := by
  constructor
  · refine ⟨s.u,?_⟩; dsimp [Seed.H,Seed.U]; rw [pow_succ]; ring
  · refine ⟨s.v,?_⟩; dsimp [Seed.H,Seed.V]; rw [pow_succ]; ring

theorem looseBudget (h : Chamber) (k : ℕ) (d : ℤ) (loose : 3*(2*(2^k:ℤ))+3 ≤ d)
    (tau : ℕ) (time : h.start+tau=2*2^k-2) (aged : h.start+4≤2*2^k-2) :
    2*h.seed.H ≤ tau ∧ h.seed.h < k ∧
    3*(h.seed.H:ℤ)+2 ≤ cap d h.seed.U h.seed.V h.seed.H ∧
    3*(h.seed.H:ℤ)+2 ≤ cap d h.seed.V h.seed.U h.seed.H := by
  have grids:=grid h.seed
  have age:=properTime h
  dsimp [Seed.r] at age; push_cast at age
  have bounds : h.seed.U+h.seed.V+h.seed.H<2^k := by omega
  have gap:=AxialMidpoint.dyadicGap grids.1 grids.2 bounds
  change h.seed.U+h.seed.V+2*h.seed.H≤2^k at gap
  have width : h.seed.h<k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show h.seed.H<2^k by omega)
  have L : 0<(2:ℕ)^k := by positivity
  have Lz : ((2:ℕ)^k:ℤ)=(2:ℤ)^k := by simp
  dsimp [cap]; omega

def bonus (delta : ℤ) : ℕ := if delta=0 then 2 else 3
end ToothpickGrowth.DiamondPortal.East
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def Hole.localPoint (h : Hole) (p : Point) : Point := (p.1-2*h.a-h.row,p.2-1-h.a-2*h.row+h.w)

@[simp] theorem Hole.placeLocal (h : Hole) (p : Point) : h.place (h.localPoint p)=p := by
  dsimp [Hole.place,Hole.localPoint,slantChart]; apply Prod.ext <;> dsimp <;> ring

@[simp] theorem Hole.localPlace (h : Hole) (p : Point) : h.localPoint (h.place p)=p := by
  dsimp [Hole.place,Hole.localPoint,slantChart]; apply Prod.ext <;> dsimp <;> ring

theorem belowAfter {d : ℤ} {t : ℕ} {p q : Point} (off : ¬onUpper t p)
    (tip : (q,p)∈(run (diamond d) (t+1)).live) : ¬onUpper (t+1) q := by
  intro boosted
  obtain ⟨u,live,_⟩:=diamondParent d t tip
  have bound:=(allDiamondTips d t live).1.2.1
  exact off (upperArrow (by unfold Diamond.supportSum; omega) (allDiamondTips d (t+1) tip).2.1 boosted).1

/-- Every actual descendant of a delayed signed-hole inlet remains on the
same side of its advancing roofs and in its original strict chamber. -/
theorem descendantStays (h : Hole) (d : ℤ) (wide : 4≤d) {start t : ℕ} {root p : Point}
    (init : h.inside d (h.localPoint root)) (delayed : ¬onUpper start root)
    (desc : Descends d start root t p) :
    h.inside d (h.localPoint p) ∧ ¬onUpper t p := by
  induction desc with
  | self => exact ⟨init,delayed⟩
  | @next t p q prev tip ih =>
    obtain ⟨prior,off⟩:=ih
    have below:=belowAfter off tip
    refine ⟨?_,below⟩
    have gateQ : h.gate d (h.localPoint q) := by
      have g:=diamondRecords tip
      change admitted d (h.place (h.localPoint q)); rw [Hole.placeLocal]; exact ⟨g.2.1,g.2.2.1⟩
    refine ⟨?_,gateQ⟩
    by_contra outside
    have dir:=(allDiamondTips d (t+1) tip).2.1
    have adj : Adjacent (h.localPoint q) (h.localPoint p) := by
      unfold AxialChamber.heading at dir; split at dir <;> dsimp [Adjacent,Hole.localPoint]; all_goals omega
    have cap:=(obBarrier (by have:=h.size; exact_mod_cast (by omega : 0 < h.w)) prior.1 outside adj)
    rcases cap with wall|⟨xx,yy,lips⟩
    · have seen:=signedWallFirst d wide h.a h.row h.w (by have:=h.size; omega) h.after h.before h.past h.fill (h.localPoint q) wall gateQ
      change FirstLine d (h.place (h.localPoint q)) at seen; rw [Hole.placeLocal] at seen
      exact below (liveOnFirstLine tip seen)
    · have blk:=opposingRoof h d wide t (h.localPoint q) (h.localPoint p) (Or.inl ⟨gateQ,prior.2⟩) lips ⟨xx,yy⟩
      rw [Hole.placeLocal,Hole.placeLocal] at blk
      have neighbor:=(memArrivals.mp tip).2.2.2
      exact blk ((neighbor_mk (fun _ => acceptedCanon) _ _).mp neighbor)

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal.East
namespace EastAddressedFacts
end EastAddressedFacts
open EastAddressedFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem EastAddressedFacts.valueOfTip (d : ℤ) (wide : 4≤d) (t : ℕ) {p u : Point}
    (tip : (p,u)∈(run (diamond d) t).live) (east : p.1=t) : pascal ((t+1)/2+1) p.2≠0 := by
  have yes : eastTip d t p.2 := ⟨u,by simpa only [←east,Prod.mk.eta] using tip⟩
  have form:=physicalEastClosed d wide t p.2
  rw [truth,if_pos yes] at form
  split at form
  · rw [←form]; decide
  · exact False.elim (one_ne_zero form)

structure Port (t : ℕ) (p q : Point) where
  chamber : Chamber
  age : ℕ
  fromSite : Point
  toSite : Point
  time : chamber.start+age=t
  placeFrom : chamber.place fromSite=p
  placeTo : chamber.place toSite=q
  jet : (fromSite,toSite)∈axialJets chamber.seed.H (age+1)
  within : sideInside (2*chamber.seed.H) toSite

/-- An eastern departure turning upward belongs to the actual lower nozzle
of a uniquely scaled Pascal chamber, unless it stays on the upper face. -/
theorem risingPort (d : ℤ) (wide : 4≤d) (t : ℕ) (p u q : Point)
    (tip : (p,u)∈(run (diamond d) t).live) (east : p.1=t) (odd : t%2=1)
    (motion : q=(p.1,p.2+1))
    (dir : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2))
    (behind : ¬onHull (t+1) q) : Nonempty (Port t p q) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have head:=eastArrival d n tip (by omega)
  rw [if_neg (by omega)] at head
  have up : p.2=u.2+1 := by
    have dx : p.1-u.1=1 := by omega
    have dy : p.2-u.2≠0 := by omega
    rw [motion,dx] at dir; simp [branchDirs,dy] at dir; omega
  obtain ⟨v,old,_⟩:=diamondParent d n tip
  have now:=valueOfTip d wide (n+1) tip east
  have oldValue:=valueOfTip d wide n old head.1
  let r:=(n+1+1)/2+1
  have before : pascal (r-1) (p.2-1)≠0 := by
    rw [show r-1=(n+1)/2+1 by dsimp [r]; omega,show p.2-1=u.2 by omega]; exact oldValue
  rcases address (r:=r) (z:=p.2) (by dsimp [r]; omega) now before with wing|⟨i,j,ij,diff,⟨mark⟩⟩
  · exfalso; apply behind; right; left
    rw [motion]; dsimp [Diamond.supportSum,r] at *; omega
  let seed : Seed:=⟨mark.h,mark.u,mark.v,mark.seed⟩
  have width : seed.H=2^mark.h := rfl
  have data:=mark.inner
  have U : seed.U=mark.u*2*seed.H := by dsimp [Seed.U,seed,Seed.H]; rw [pow_succ]; ring
  have V : seed.V=mark.v*2*seed.H := by dsimp [Seed.V,seed,Seed.H]; rw [pow_succ]; ring
  have iU : i=seed.U+mark.d := by rw [U]; exact mark.horizontal
  have jV : j=seed.V+seed.H := by rw [V]; change j=mark.v*2*2^mark.h+2^mark.h; exact mark.vertical.trans (by ring)
  let h : Chamber:=⟨seed,by omega⟩
  let age:=2*mark.d+1
  let a : Point:=(age,mark.d)
  let b : Point:=(age,(mark.d:ℤ)+1)
  have scale : 2 ≤ seed.r := h.scale
  have clock : h.start+age=n+1 := by
    dsimp [Chamber.start,axialStart,age,h]; dsimp [Seed.r] at *; dsimp [r] at ij; omega
  have y : seed.y+(mark.d:ℤ)=p.2 := by dsimp [Seed.y]; omega
  have x : (2*(seed.r:ℤ)-4)+(age:ℤ)=p.1 := by have stamp:=properTime h; change (h.start:ℤ)=2*(seed.r:ℤ)-4 at stamp; omega
  refine ⟨⟨h,age,a,b,clock,?_,?_,?_,?_⟩⟩
  · exact Prod.ext x y
  · rw [motion]; apply Prod.ext; exact x; dsimp [Chamber.place,axialChart,b,h]; omega
  · change (a,b)∈axialJets seed.H (age+1)
    rw [axialJets,if_pos (by dsimp [age]; omega)]
    apply Finset.mem_insert.mpr; left; dsimp [a,b,age]; apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
  · change sideInside (2*seed.H) b
    dsimp [sideInside,b,age]; omega

end ToothpickGrowth.DiamondPortal.East
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondAgreementFacts
end DiamondAgreementFacts
open DiamondAgreementFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
open AcceptedReplay
open Diamond (supportSum)

private theorem DiamondAgreementFacts.earlierShort (d : ℤ) (t : ℕ) {e : Edge} (edge : e∈(run (diamond d) t).edges) :
    Adjacent e.1 e.2 := by
  induction t with
  | zero =>
    have small : ∀ e∈oldCross, Adjacent e.1 e.2 := by unfold Adjacent; decide +kernel
    exact small e edge
  | succ t ih =>
    rcases Finset.mem_union.mp edge with old|added
    · exact ih old
    · obtain ⟨p,u,q,live,trek,rfl⟩:=offersDiamond.mp (Mirror.acceptedOffer added)
      have shape:=AxialChamber.nextDirection (allDiamondTips d t live).2.1 trek
      rcases mk_cases p q with eq|eq <;> rw [eq] <;> unfold AxialChamber.heading at shape <;>
        split at shape <;> dsimp [Adjacent] <;> omega

private theorem DiamondAgreementFacts.pastSupport (h : Hole) (p : Point) (high : h.w ≤ p.1+p.2) :
    supportSum h.start ≤ (h.place p).1+(h.place p).2 := by
  have late:=h.after; dsimp [Hole.place,Hole.start,slantChart,supportSum]; omega

private theorem DiamondAgreementFacts.noOldWatched (h : Hole) (d : ℤ) {e : Edge}
    (seen : e∈(run (h.outer d) h.start).edges) : ¬h.tracks d e := by
  intro watch
  have canon:=watch.1
  let a:=e.1; let b:=e.2
  change mkEdge a b=e at canon
  have old:=(localOld h d _ e).mp seen
  rw [←canon,Hole.downMk] at old
  have short:=earlierShort d h.start old
  have near : Adjacent a b := by
    rcases mk_cases (h.place a) (h.place b) with eq|eq <;> rw [eq] at short <;>
      dsimp [Hole.place,slantChart,Adjacent] at * <;> omega
  have absent (largeA : h.w ≤ a.1+a.2) (largeB : h.w ≤ b.1+b.2) : False := by
    let t:=h.start-1
    have phase : h.start=t+1 := by have:=h.after; have:=h.size; dsimp [t,Hole.start]; omega
    have l:=pastSupport h a largeA; have r:=pastSupport h b largeB
    rw [phase] at old l r
    exact beforePlateau d t l r old
  rcases watch.2.2 with direct|shadow
  · have flags : obInside h.w a ∨ obInside h.w b := direct.2.2.imp And.left And.left
    rcases flags with i|i
    · have seenA : h.place a∈vertices (run (diamond d) h.start).edges := by
        apply Finset.mem_biUnion.mpr
        refine ⟨_,old,?_⟩; rcases mk_cases (h.place a) (h.place b) with m|m <;> rw [m] <;> simp
      exact vacantAtStart h d a i seenA
    · have seenB : h.place b∈vertices (run (diamond d) h.start).edges := by
        apply Finset.mem_biUnion.mpr
        refine ⟨_,old,?_⟩; rcases mk_cases (h.place a) (h.place b) with m|m <;> rw [m] <;> simp
      exact vacantAtStart h d b i seenB
  · have corner:=shadow.2.2.2
    rw [←canon,opp_mk] at corner
    rcases mk_cases (a.1,b.2) (b.1,a.2) with eq|eq <;> rw [eq] at corner <;>
      dsimp [Hole.inside,obInside] at corner <;> dsimp [Adjacent] at near <;> apply absent <;> omega

private theorem DiamondAgreementFacts.noOldInterior (h : Hole) (d : ℤ) (p : Point) (inside : h.inside d p) :
    p∉vertices (run (h.child d) 0).edges := by
  intro mem
  obtain ⟨e,wall,ends⟩:=Finset.mem_biUnion.mp mem
  have exclude {p : Point} (sit : obInside h.w p) (w : obVertex h.w p) : False := by
    dsimp [obInside,obVertex,obRim,Prod.swap] at *; omega
  have endsWall:=staticEndpoints h.w wall
  rcases Finset.mem_insert.mp ends with l|r
  · exact exclude inside.1 (l ▸ endsWall.1)
  · exact exclude inside.1 ((Finset.mem_singleton.mp r) ▸ endsWall.2)

theorem ready (h : Hole) (d : ℤ) : Fits (h.inside d) (h.tracks d) (run (h.outer d) h.start) (run (h.child d) 0) := by
  constructor
  · intro e watched
    exact iff_of_false (fun seen=>noOldWatched h d seen watched) watched.2.1
  · intro p i
    exact iff_of_false (fun seen=>vacantAtStart h d p i.1 ((localSeen h d _ p).mp seen)) (noOldInterior h d p i)
  · intro p u i
    apply iff_of_false _ (Finset.notMem_empty _)
    intro live
    exact vacantAtStart h d p i.1 ((localSeen h d _ p).mp (tipSeen (traceStarts h) live))

private theorem DiamondAgreementFacts.wallCross (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) {e : Edge}
    (watched : h.tracks d e)
    (add : e∈accepted (h.outer d) (h.start+t+1) (run (h.outer d) (h.start+t)))
    (diag : isDiag e=true) : oppDiag e∉(h.child d).walls := by
  obtain ⟨p,u,q,tip,dir,rfl⟩:=outerOrigin h d _ (Mirror.acceptedOffer add)
  have adj:=shortTurn h d _ tip dir
  have elig:=(watchShape watched adj).1
  have added:=(localAdds h d _ _).mp add; rw [Hole.downMk] at added
  rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at diag
  rw [opp_mk]
  intro blocked
  have shape:=wallDiagonalPair blocked ⟨diag.1,diag.2.symm⟩
  exact opposingRoof h d wide _ p q elig shape diag added

theorem signedEvidence (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) :
    Evidence (h.inside d) (h.tracks d) (h.outer d) (h.child d) (h.start+t+1) (t+1)
      (run (h.outer d) (h.start+t)) (run (h.child d) t) where
  allow i := interiorAllow h d _ i.1 i.2
  allowEdge _ := rfl
  shadow w dg := watchShadow w dg
  barriers := by
    induction t with
    | zero => exact fun _ mem=>mem
    | succ t ih => exact fun _ mem=>Finset.mem_union_left _ (ih mem)
  noWallCross w add dg := wallCross h d wide t w add dg
  parentAccepts _ f := parentAcceptsFree h d _ f
  emit _ j := localInletOffers h d wide t j
  enter w ad := outerTracked h d wide t w ad
  localize _ off := childTracked h d t off
  watchedOuter i f add hit := outerArrival h d t i f add hit
  watchedLocal i f add hit := childArrival h d t i f add hit

/-- Full dynamic calibration, with both caps. The real physical diamond and
the isolated oblique chamber have the same directed tip, at every admitted
strict interior point and all clocks measured from the addressed run's start. -/
theorem signedLive (h : Hole) (d : ℤ) (wide : 4≤d) (t : ℕ) (p u : Point)
    (inside : h.inside d p) :
    (h.place p,h.place u)∈(run (diamond d) (h.start+t)).live ↔ (p,u)∈(run (h.child d) t).live := by
  obtain ⟨_,_,tips⟩:=runFits (h.outer d) (h.child d) h.start (ready h d) (signedEvidence h d wide) t
  exact (localTip h d _ p u).symm.trans (tips inside)

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Room.Primary

structure SignedRun (i q : ℤ) where
  start : ℤ
  width : ℕ
  contains : start < i ∧ i < start+width
  leftZero : planar (start-1) q=0
  rightZero : planar (start+width) q=0
  filled : ∀ j, start ≤ j → j < start+width → planar j q=1

/-- Any adjacent occupied pair in a higher even row has one of the
coarse ordinary addresses, including pairs at signed left-fringe columns. -/
theorem blockAddress (h v : ℕ) (i : ℤ) (wide : 2 ≤ 2^h)
    (lit : planar i (2*((2*v+1)*2^h):ℕ)=1)
    (prev : planar (i-1) (2*((2*v+1)*2^h):ℕ)=1) :
    ∃ u : ℕ, cell u v=1 ∧
      ∃ c : SignedRun i (2*((2*v+1)*2^h):ℕ),
        c.start=(4*2^h*u:ℕ)-1 ∧ c.width=2*2^h-2 ∧ (c.width:ℤ) ≤ c.start+(2*((2*v+1)*2^h):ℕ) := by
  let H : ℕ:=2^h
  change 2 ≤ H at wide
  let n:=(i+3).toNat
  let u:=n/(4*H)
  let r:=n%(4*H)
  have lower : -2 ≤ i := by
    by_contra! bad
    have z:=outsideQuadrant (i-1) (2*((2*v+1)*2^h):ℕ) (Or.inl (by omega))
    rw [z] at prev; exact zero_ne_one prev
  have nc : (n:ℤ)=i+3 := by dsimp [n]; omega
  have hp : 0 < 4*H := by omega
  have rr : r < 4*H := Nat.mod_lt _ hp
  have nr : 4*H*u+r=n := Nat.div_add_mod n (4*H)
  have atCol : i+3=((4*H*u+r:ℕ):ℤ) := by rw [nr,nc]
  have curr:=signedDecorated h u v r i wide rr atCol
  have nonzero : 0 < r := by
    by_contra! zero
    obtain rz : r=0 := by omega
    have up : 0 < u := by
      apply Nat.pos_of_ne_zero
      intro eq
      rw [rz,eq] at atCol; simp at atCol; omega
    let j:=u-1
    have uj : u=j+1 := by dsimp [j]; omega
    have mult : 4*H*u=4*H*j+4*H := by rw [uj,Nat.mul_add,Nat.mul_one]
    have tail : i-1+3=((4*H*j+(4*H-1):ℕ):ℤ) := by
      rw [rz,mult] at atCol; omega
    have endRow:=signedDecorated h j v (4*H-1) (i-1) wide (by change 4*H-1 < 4*H; omega) tail
    rw [if_neg (by change ¬ (4*H-1=0 ∨ (2 ≤ 4*H-1 ∧ 4*H-1 < 2*H) ∨ 4*H-1=2*H+1); omega),prev] at endRow
    exact one_ne_zero endRow
  have previous : i-1+3=((4*H*u+(r-1):ℕ):ℤ) := by omega
  have old:=signedDecorated h u v (r-1) (i-1) wide (by change r-1 < 4*H; omega) previous
  have A : r=0 ∨ (2 ≤ r ∧ r < 2*H) ∨ r=2*H+1 := by
    by_contra not
    rw [if_neg not,lit] at curr
    exact one_ne_zero curr
  have B : r-1=0 ∨ (2 ≤ r-1 ∧ r-1 < 2*H) ∨ r-1=2*H+1 := by
    by_contra not
    rw [if_neg not,prev] at old
    exact one_ne_zero old
  have inside : 3 ≤ r ∧ r < 2*H := by omega
  have seed : cell u v=1 := by rw [if_pos A] at curr; exact curr.symm.trans lit
  let a:ℤ:=((4*H*u:ℕ):ℤ)-1
  let w:=2*H-2
  have wc : (w:ℤ)=2*(H:ℤ)-2 := by dsimp [w]; omega
  have wall (j : ℤ) (s : ℕ) (sj : s < 4*H) (eq : j+3=((4*H*u+s:ℕ):ℤ)) :=
    signedDecorated h u v s j wide sj eq
  have first : planar (a-1) (2*((2*v+1)*2^h):ℕ)=0 := by
    have g:=wall (a-1) 1 (by omega) (by dsimp [a]; push_cast; omega)
    rw [if_neg (by change ¬ (1=0 ∨ (2 ≤ 1 ∧ 1 < 2*H) ∨ 1=2*H+1); omega)] at g
    exact g
  have last : planar (a+w) (2*((2*v+1)*2^h):ℕ)=0 := by
    have g:=wall (a+w) (2*H) (by omega) (by dsimp [a]; push_cast; omega)
    rw [if_neg (by change ¬ (2*H=0 ∨ (2 ≤ 2*H ∧ 2*H < 2*H) ∨ 2*H=2*H+1); omega)] at g
    exact g
  have fill (j : ℤ) (lo : a ≤ j) (hi : j < a+w) : planar j (2*((2*v+1)*2^h):ℕ)=1 := by
    let s:=(j-a+2).toNat
    have sc : (s:ℤ)=j-a+2 := by dsimp [s]; omega
    have span : 2 ≤ s ∧ s < 2*H := by omega
    have g:=wall j s (by omega) (by dsimp [a] at sc; push_cast; omega)
    rw [if_pos (Or.inr (Or.inl span)),seed] at g
    exact g
  have inc : a < i ∧ i < a+w := by dsimp [a]; push_cast at atCol ⊢; omega
  refine ⟨u,seed,⟨a,w,inc,first,last,fill⟩,rfl,rfl,?_⟩
  have high : H ≤ (2*v+1)*H := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right H (show 1 ≤ 2*v+1 by omega)
  have az : -1 ≤ a := by
    have nn : (0:ℤ) ≤ ((4*H*u:ℕ):ℤ) := Nat.cast_nonneg _
    change -1 ≤ ((4*H*u:ℕ):ℤ)-1
    omega
  have hz : (H:ℤ) ≤ (((2*v+1)*H:ℕ):ℤ) := by exact_mod_cast high
  change (w:ℤ) ≤ a+((2*((2*v+1)*H):ℕ):ℤ)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans (by omega : (w:ℤ) ≤ a+2*(H:ℤ))
  exact add_le_add_right (mul_le_mul_of_nonneg_left hz (by decide : (0:ℤ)≤2)) a

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace ShortRunAddressFacts
end ShortRunAddressFacts
open ShortRunAddressFacts
open ToothpickGrowth.Room.Primary

private theorem ShortRunAddressFacts.oddSigned (q : ℕ) :
    ∃ c : ℤ, 0 ≤ c ∧ c < 4 ∧ ∀ i : ℤ, i%4=c → planar i (2*q+1:ℕ)=0 := by
  by_cases odd : q%2=1
  · refine ⟨0,by decide,by decide,?_⟩
    intro i mod
    by_cases neg : i < 0
    · exact outsideQuadrant _ _ (Or.inl (by omega))
    · let a:=i.toNat/4
      let b:=q/2
      have eq : i=((2*(2*a):ℕ):ℤ) := by dsimp [a]; omega
      have eq' : q=2*b+1 := by dsimp [b]; omega
      rw [eq,(parityLookup (2*a) q).2.2.1,eq',oddOdd]
  · refine ⟨3,by decide,by decide,?_⟩
    intro i mod
    by_cases zero : q=0
    · subst q
      change planar i 1=0
      by_cases neg : i < 0
      · by_cases far : i < -3
        · exact outsideQuadrant _ _ (Or.inl far)
        · have eq : i= -1 := by omega
          rw [eq]; decide
      · let p:=i.toNat/2
        have eq : i=((2*p+1:ℕ):ℤ) := by dsimp [p]; omega
        rw [eq]; exact firstRowOdd p
    · let b:=(q-2)/2
      have eq' : q=(2*b+1)+1 := by dsimp [b]; omega
      by_cases neg : i < 0
      · by_cases far : i < -3
        · exact outsideQuadrant _ _ (Or.inl far)
        · have eq : i= -1 := by omega
          have fr:=leftFringe 2 (4*b+2) (by decide)
          have addr : ((4*b+2:ℕ):ℤ)+3=((2*q+1:ℕ):ℤ) := by omega
          rw [addr] at fr
          have row : 4*b+2=2*(2*b+1) := by omega
          rw [row,evenEven 1 (2*b+1),oddOdd 0 b] at fr
          exact eq ▸ fr
      · let a:=i.toNat/4
        have eq : i=((2*(2*a+1)+1:ℕ):ℤ) := by dsimp [a]; omega
        rw [eq,eq',(parityLookup (2*a+1) (2*b+1)).2.2.2,
          show 2*a+1+2=2*(a+1)+1 by omega,oddOdd]

private theorem ShortRunAddressFacts.twiceOddSigned (m : ℕ) :
    ∀ i : ℤ, i%4=2 → planar i (2*(2*m+1):ℕ)=0 := by
  intro i mod
  by_cases neg : i < 0
  · by_cases far : i < -3
    · exact outsideQuadrant _ _ (Or.inl far)
    · have eq : i= -2 := by omega
      rw [eq]
      cases m with
      | zero => decide
      | succ n =>
        have fr:=leftFringe 1 (4*n+3) (by decide)
        have addr : ((4*n+3:ℕ):ℤ)+3=((2*(2*(n+1)+1):ℕ):ℤ) := by omega
        rw [addr,show 4*n+3=2*(2*n+1)+1 by omega,oddOdd 0 (2*n+1)] at fr
        exact fr
  · have eq : (i.toNat:ℤ)=i := by omega
    rw [←eq]
    exact twiceOddRow (2*m+1) i.toNat (by omega) (by omega)

private theorem ShortRunAddressFacts.binaryValue (x : ZMod 2) (dark : x≠1) : x=0 := by
  fin_cases x <;> first | rfl | contradiction

private theorem ShortRunAddressFacts.shortRun {q i c : ℤ} (lo : 0 ≤ c) (hi : c < 4) (dark : ∀ k : ℤ, k%4=c → planar k q=0)
    (lit : planar i q=1) (prev : planar (i-1) q=1) : ∃ r : SignedRun i q, r.width ≤ 3 := by
  have four (a : ℤ) (p0 : planar a q=1) (p1 : planar (a+1) q=1)
      (p2 : planar (a+2) q=1) (p3 : planar (a+3) q=1) : False := by
    have order : a%4=c ∨ (a+1)%4=c ∨ (a+2)%4=c ∨ (a+3)%4=c := by omega
    rcases order with h|h|h|h
    · exact one_ne_zero (p0.symm.trans (dark _ h))
    · exact one_ne_zero (p1.symm.trans (dark _ h))
    · exact one_ne_zero (p2.symm.trans (dark _ h))
    · exact one_ne_zero (p3.symm.trans (dark _ h))
  by_cases left : planar (i-2) q=1
  · have before : planar (i-3) q=0 := by
      apply binaryValue; intro on
      exact four (i-3) on (by simpa only [show i-3+1=i-2 by omega] using left) (by simpa only [show i-3+2=i-1 by omega] using prev) (by simpa only [show i-3+3=i by omega] using lit)
    have after : planar (i+1) q=0 := by
      apply binaryValue; intro on
      exact four (i-2) left (by simpa only [show i-2+1=i-1 by omega] using prev) (by simpa only [show i-2+2=i by omega] using lit) (by simpa only [show i-2+3=i+1 by omega] using on)
    refine ⟨⟨i-2,3,by omega,?_,?_,?_⟩,by change 3 ≤ 3; decide⟩
    · simpa only [show i-2-1=i-3 by omega] using before
    · simpa only [show i-2+(3:ℕ)=i+1 by omega] using after
    · intro a low high
      rcases (show a=i-2 ∨ a=i-1 ∨ a=i by omega) with rfl|rfl|rfl <;> assumption
  · have prior:=binaryValue _ left
    by_cases right : planar (i+1) q=1
    · have after : planar (i+2) q=0 := by
        apply binaryValue; intro on
        exact four (i-1) prev (by simpa only [show i-1+1=i by omega] using lit) (by simpa only [show i-1+2=i+1 by omega] using right) (by simpa only [show i-1+3=i+2 by omega] using on)
      refine ⟨⟨i-1,3,by omega,?_,?_,?_⟩,by change 3 ≤ 3; decide⟩
      · simpa only [show i-1-1=i-2 by omega] using prior
      · simpa only [show i-1+(3:ℕ)=i+2 by omega] using after
      · intro a low high
        rcases (show a=i-1 ∨ a=i ∨ a=i+1 by omega) with rfl|rfl|rfl <;> assumption
    · have after:=binaryValue _ right
      refine ⟨⟨i-1,2,by omega,?_,?_,?_⟩,by change 2 ≤ 3; decide⟩
      · simpa only [show i-1-1=i-2 by omega] using prior
      · simpa only [show i-1+(2:ℕ)=i+1 by omega] using after
      · intro a low high
        rcases (show a=i-1 ∨ a=i by omega) with rfl|rfl <;> assumption

theorem oddAddress (q : ℕ) (i : ℤ) (lit : planar i (2*q+1:ℕ)=1)
    (prev : planar (i-1) (2*q+1:ℕ)=1) :
    ∃ r : SignedRun i (2*q+1:ℕ), r.width ≤ 3 := by
  obtain ⟨k,lo,hi,gap⟩:=oddSigned q
  exact shortRun lo hi gap lit prev

theorem twiceOddAddress (m : ℕ) (i : ℤ) (lit : planar i (2*(2*m+1):ℕ)=1)
    (prev : planar (i-1) (2*(2*m+1):ℕ)=1) :
    ∃ r : SignedRun i (2*(2*m+1):ℕ), r.width ≤ 3 :=
  shortRun (c:=2) (by decide) (by decide) (twiceOddSigned m) lit prev

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace SignedAddressFacts
end SignedAddressFacts
open SignedAddressFacts
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem SignedAddressFacts.earlyList :
    ∀ A∈Finset.range 7, ∀ q∈Finset.range 6, ∀ w∈Finset.range 4,
      let a:ℤ:=(A:ℤ)-3
      0 < q → 2 ≤ w → a+q < w →
      planar (a-1) q=0 → planar (a+w) q=0 →
      (∀ k∈Finset.range w, planar (a+k) q=1) →
      q=3 ∧ a= -3 ∧ w=3 := by decide +kernel

/-- The only short run whose putative rear precedes clock zero has width
three in row three at column −3. Its transposed departures go straight
to or beyond the physical mirror. -/
theorem onlyEarly {i : ℤ} {q : ℕ} (qp : 0 < q) (r : SignedRun i q) (short : r.width ≤ 3) :
    (r.width:ℤ) ≤ r.start+q ∨ (q=3 ∧ r.start= -3 ∧ r.width=3) := by
  by_cases time : (r.width:ℤ) ≤ r.start+q
  · exact Or.inl time
  right
  have span:=r.contains
  have left : -3 ≤ r.start := by
    by_contra! before
    have z:=outsideQuadrant r.start q (Or.inl before)
    have on:=r.filled r.start le_rfl (by omega)
    exact zero_ne_one (z.symm.trans on)
  let A:=(r.start+3).toNat
  have ac : (A:ℤ)-3=r.start := by dsimp [A]; omega
  have inside (k : ℕ) (kw : k∈Finset.range r.width) : planar (r.start+k) q=1 :=
    r.filled _ (by omega) (by have:=Finset.mem_range.mp kw; omega)
  have census:=earlyList A (Finset.mem_range.mpr (by omega)) q (Finset.mem_range.mpr (by omega))
    r.width (Finset.mem_range.mpr (by omega))
  dsimp only at census
  rw [ac] at census
  exact census qp (by omega) (by omega) r.leftZero r.rightZero inside

/-- Addresses every pair of adjacent nonzero signed cells in a positive
row. The large alternative gives its physical dyadic scale, both coarse
prefixes, original cell and width. -/
theorem signedAddress (q : ℕ) (qp : 0 < q) (i : ℤ) (lit : planar i q=1) (prev : planar (i-1) q=1) :
    ∃ c : SignedRun i q,
      ((c.width ≤ 3 ∧ ((c.width:ℤ) ≤ c.start+q ∨ (q=3 ∧ c.start= -3 ∧ c.width=3))) ∨
      (∃ h u v : ℕ, 2 ≤ 2^h ∧ q=2*((2*v+1)*2^h) ∧ cell u v=1 ∧
        c.start=(4*2^h*u:ℕ)-1 ∧ c.width=2*2^h-2 ∧ (c.width:ℤ) ≤ c.start+q)) := by
  have small (run : ∃ c : SignedRun i q, c.width ≤ 3) :
      ∃ c : SignedRun i q, c.width ≤ 3 ∧ ((c.width:ℤ) ≤ c.start+q ∨ (q=3 ∧ c.start= -3 ∧ c.width=3)) := by
    obtain ⟨c,ck⟩:=run
    exact ⟨c,ck,onlyEarly qp c ck⟩
  have restore (n row : ℕ) (e : n=row)
      (res : ∃ r : SignedRun i row, r.width ≤ 3) : ∃ r : SignedRun i n, r.width ≤ 3 := by
    cases e; exact res
  by_cases odd : q%2=1
  · have eq : q=2*(q/2)+1 := by omega
    obtain ⟨c,h⟩:=small (restore _ _ eq (oddAddress (q/2) i (eq ▸ lit) (eq ▸ prev)))
    exact ⟨c,Or.inl h⟩
  let Q:=q/2
  have eq : q=2*Q := by dsimp [Q]; omega
  have pos : 0 < Q := by omega
  let h:=padicValNat 2 Q
  let v:=Q.divMaxPow 2/2
  have split : Q=(2*v+1)*2^h := by
    have oddQ:=Nat.not_dvd_divMaxPow (p:=2) (n:=Q) (by decide) pos.ne'
    rw [←Nat.divMaxPow_mul_pow_padicValNat 2 Q]
    congr 1
    dsimp [v]; omega
  by_cases hn : h=0
  · have literal : q=2*(2*v+1) := by rw [eq,split,hn,pow_zero,Nat.mul_one]
    obtain ⟨c,hc⟩:=small (restore _ _ literal (twiceOddAddress v i (literal ▸ lit) (literal ▸ prev)))
    exact ⟨c,Or.inl hc⟩
  · have hp : 2 ≤ 2^h := Nat.le_self_pow (by omega) 2
    have literal : q=2*((2*v+1)*2^h) := eq.trans (congrArg (fun z => 2*z) split)
    have finish (n hh vv : ℕ) (e : n=2*((2*vv+1)*2^hh)) (size : 2 ≤ 2^hh)
        (one : planar i n=1) (two : planar (i-1) n=1) :
        ∃ c : SignedRun i n, ∃ u : ℕ, cell u vv=1 ∧ c.start=(4*2^hh*u:ℕ)-1 ∧
          c.width=2*2^hh-2 ∧ (c.width:ℤ) ≤ c.start+n := by
      subst n
      obtain ⟨u,seed,c,ast,width,after⟩:=blockAddress hh vv i size one two
      exact ⟨c,u,seed,ast,width,after⟩
    obtain ⟨c,u,seed,ast,width,after⟩:=finish q h v literal hp lit prev
    exact ⟨c,Or.inr ⟨h,u,v,hp,literal,seed,ast,width,after⟩⟩

/-- A physical off-face NW turn belonging to the pre-initial exceptional
transposed run would land on or outside X−Y=−4 and can never be a new tip. -/
theorem exceptionalNoBirth (d : ℤ) (t : ℕ) (i : ℤ) (inRun : -3 < i ∧ i < 0) (u : Point) :
    let p:=upperPt 0 (i+3)
    ((p.1-1,p.2+1),u)∉(run (diamond d) (t+1)).live := by
  dsimp only
  intro tip
  have bound:=(diamondRecords tip).2.2.1
  dsimp [upperPt] at bound
  omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondAddressedFacts
end DiamondAddressedFacts
open DiamondAddressedFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

/-- The only nonconstant family of signed rooms. Its dyadic scale 2^k
and both coarse occupied-cell coordinates determine the two intercepts. -/
def Indexed (h : Hole) : Prop :=
  h.w ≤ 3 ∨ ∃ k u v : ℕ, 2 ≤ 2^k ∧ cell u v=1 ∧
    h.a=4*(2^k:ℤ)*u-1 ∧ h.row=2*(2*(v:ℤ)+1)*2^k ∧ (h.w:ℤ)=2*2^k-2

private theorem DiamondAddressedFacts.indexedDual (h : Hole) (id : Indexed h) : Indexed h.dual := by
  rcases id with sm|⟨k,u,v,hp,seed,ax,qx,ww⟩
  · exact Or.inl sm
  right
  have comm : cell v u=1 := by
    rw [cellSwap]; exact seed
  refine ⟨k,v,u,hp,comm,?_,?_,ww⟩
  · change h.row-h.w-3=_; rw [qx,ww]; ring
  · change h.a+h.w+3=_; rw [ax,ww]; ring

private theorem DiamondAddressedFacts.indexedRun (i j : ℤ) (pos : 0 < j) (lit : planar i j=1) (prev : planar (i-1) j=1) :
    (j=3 ∧ -3 < i ∧ i < 0) ∨
      ∃ h : Hole, Indexed h ∧ h.row=j ∧ h.a < i ∧ i < h.a+h.w := by
  let q:=j.toNat
  have qj : (q:ℤ)=j := by dsimp [q]; omega
  obtain ⟨c,info⟩:=signedAddress q (by omega) i (qj ▸ lit) (qj ▸ prev)
  have range:=c.contains
  let mk (after : (c.width:ℤ) ≤ c.start+q) : Hole :=
    ⟨c.start,q,c.width,by omega,after,c.leftZero,c.rightZero,c.filled⟩
  rcases info with ⟨sm,after|exc⟩|⟨k,u,v,hp,bq,cell,ba,bw,after⟩
  · exact Or.inr ⟨mk after,Or.inl sm,qj,range⟩
  · left; omega
  · right; refine ⟨mk after,Or.inr ⟨k,u,v,hp,cell,?_,?_,?_⟩,qj,range⟩
    · change c.start=_; rw [ba]; push_cast; ring
    · change (q:ℤ)=_; rw [bq]; push_cast; ring
    · change (c.width:ℤ)=_; have nz : 2 ≤ 2*2^k := by omega
      rw [bw,Nat.cast_sub nz]; push_cast; ring

structure Port (p q : Point) (t : ℕ) where
  hole : Hole
  indexed : Indexed hole
  clock : ℕ
  source : Point
  target : Point
  time : hole.start+clock=t
  origin : hole.place source=p
  land : hole.place target=q
  port : (source,target)∈obJets hole.w (clock+1)

private theorem DiamondAddressedFacts.upperPort (h : Hole) (i : ℤ) (low : h.a < i) (high : i < h.a+h.w) (id : Indexed h) :
    let p:=upperPt i h.row
    Nonempty (Port p (p.1+1,p.2-1) (2*(i+h.row).toNat)) := by
  dsimp only
  let s:=(i-h.a).toNat
  have sc : (s:ℤ)=i-h.a := by dsimp [s]; omega
  let A : Point := (2*(s:ℤ),(h.w:ℤ)+s)
  let B : Point := (A.1+1,A.2-1)
  refine ⟨⟨h,id,2*s,A,B,?_,?_,?_,?_⟩⟩
  · have pos:=h.after; dsimp [Hole.start]; omega
  · dsimp [A,Hole.place,slantChart,upperPt]; apply Prod.ext <;> dsimp <;> omega
  · dsimp [A,B,Hole.place,slantChart,upperPt]; apply Prod.ext <;> dsimp <;> omega
  · have src : obLip h.w (2*s)=A := by
      dsimp [obLip,A]; apply Prod.ext <;> dsimp <;> omega
    rw [obJets,if_pos (by omega : 3 ≤ 2*s+1 ∧ 2*s+1 ≤ 2*h.w ∧ (2*s+1)%2=1),
      Nat.add_sub_cancel,src]
    exact Finset.mem_insert_self _ _

private theorem DiamondAddressedFacts.lowerPort (h : Hole) (i : ℤ) (low : h.a < i) (high : i < h.a+h.w) (id : Indexed h) :
    let p:=upperPt (h.row-3) (i+3)
    Nonempty (Port p (p.1-1,p.2+1) (2*(i+h.row).toNat)) := by
  dsimp only
  let s:=(i-h.a).toNat
  have sc : (s:ℤ)=i-h.a := by dsimp [s]; omega
  have info:=h.dualPort s (by omega) (by omega)
  rw [show h.a+s+3=i+3 by omega] at info
  refine ⟨⟨h.dual,indexedDual h id,2*s,_,_,?_,info.1,info.2.1,info.2.2⟩⟩
  rw [Hole.dualStart]; have pos:=h.after; dsimp [Hole.start]; omega

/-- Every actual inward departure from the upper oblique hull, whose next
tip is genuinely delayed, begins at an explicitly addressed source. -/
theorem upperAddress (d : ℤ) (wide : 4 ≤ d) (t : ℕ) (p u q : Point)
    (top : onUpper t p) (even : t%2=0)
    (physical : (p,u)∈(run (diamond d) t).live)
    (next : (q,p)∈(run (diamond d) (t+1)).live)
    (delay : ¬onHull (t+1) q)
    (inward : q=(p.1+1,p.2-1) ∨ q=(p.1-1,p.2+1)) : Nonempty (Port p q t) := by
  obtain ⟨_,_,turn⟩:=diamondParent d t next
  -- Fetch the turn at this directed predecessor via the unique input of p.
  have turnFrom : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) := by
    obtain ⟨v,prior,arrow⟩:=diamondParent d t next
    by_cases early : t=0
    · subst t; change (p,u)∈diamondSeeds at physical; change (p,v)∈diamondSeeds at prior
      simp only [diamondSeeds,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at physical prior
      rcases physical with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
    · obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero early
      have p1:=(memArrivals.mp physical)
      have p2:=(memArrivals.mp prior).2.2.2
      obtain ⟨z,only⟩:=Finset.card_eq_one.mp p1.2.2.1
      have p3:=p1.2.2.2; rw [only,Finset.mem_singleton] at p2 p3
      rwa [p3.trans p2.symm]
  have late : 0 < t := by
    by_contra! early
    have z : t=0 := by omega
    subst t; change (p,u)∈diamondSeeds at physical
    simp only [diamondSeeds,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at physical
    rcases physical with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [branchDirs] at turnFrom <;>
      apply delay <;> left <;> dsimp at turnFrom ⊢ <;> omega
  let r:=t/2-1
  have tt : t=2*(r+1) := by dsimp [r]; omega
  let i:=p.1-(r+1)
  let j:=(r+1:ℤ)-i
  have sj : i+j=(r:ℤ)+1 := by dsimp [j]; ring
  have site : upperPt i j=p := by
    unfold onUpper Diamond.supportSum at top
    dsimp [upperPt,i,j]; apply Prod.ext <;> dsimp <;> omega
  have gate : admitted d p := by
    obtain ⟨n,nk⟩:=Nat.exists_eq_succ_of_ne_zero late.ne'
    rw [nk] at physical; have g:=diamondRecords physical; exact ⟨g.2.1,g.2.2.1⟩
  have gg:=gate; rw [←site] at gg; dsimp [admitted,upperPt] at gg
  have specs:=signedEmitters d wide r i j sj (by omega) (by omega)
  rw [site,←tt] at specs
  have head:=upperHeading physical top
  rw [if_pos even] at head
  have tk : 2*(i+j).toNat=t := by omega
  rcases head with e|n
  · have fstEq : p.1=u.1+1 := by have m:=congrArg Prod.fst e; exact m
    have sndEq : p.2=u.2 := by have m:=congrArg Prod.snd e; exact m
    have ud : u=(p.1-1,p.2) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    have bits:=specs.1.mp (ud ▸ physical)
    have dest : q=(p.1+1,p.2-1) := by
      simp [branchDirs,show p.1-u.1=1 by omega,show p.2-u.2=0 by omega] at turnFrom
      rcases inward with h|h; exact h
      rw [h] at turnFrom; dsimp at turnFrom; omega
    have jp : 0 < j := by
      by_contra! no
      by_cases early : j<0
      · exact zero_ne_one ((outsideQuadrant i j (Or.inr early)).symm.trans bits.1)
      · apply delay; left; rw [dest,←site]; dsimp [upperPt]; omega
    rcases indexedRun i j jp bits.1 bits.2 with exc|⟨h,id,row,lo,hi⟩
    · omega
    · have hit:=upperPort h i lo hi id
      dsimp only at hit; rw [row,tk,site,←dest] at hit; exact hit
  · have fstEq : p.1=u.1 := by have m:=congrArg Prod.fst n; exact m
    have sndEq : p.2=u.2+1 := by have m:=congrArg Prod.snd n; exact m
    have ud : u=(p.1,p.2-1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    have bits:=specs.2.mp (ud ▸ physical)
    have dest : q=(p.1-1,p.2+1) := by
      simp [branchDirs,show p.1-u.1=0 by omega,show p.2-u.2=1 by omega] at turnFrom
      rcases inward with h|h
      · rw [h] at turnFrom; dsimp at turnFrom; omega
      · exact h
    have jp : 0 ≤ j := by
      by_contra! no
      exact zero_ne_one ((outsideQuadrant i j (Or.inr no)).symm.trans bits.1)
    have l : planar (j-3) (i+3)=1 := (planarMirror i j).trans bits.1
    have pr : planar (j-3-1) (i+3)=1 := by
      rw [show j-3-1=j-1-3 by ring,planarMirror]; exact bits.2
    rcases indexedRun (j-3) (i+3) (by omega) l pr with exc|⟨h,id,row,lo,hi⟩
    · have ii : i=0 := by omega
      have qq : q=( (upperPt 0 (j-3+3)).1-1,(upperPt 0 (j-3+3)).2+1) := by
        rw [show j-3+3=j by ring,←ii,site]; exact dest
      exact False.elim (exceptionalNoBirth d t (j-3) (by omega) p (qq ▸ next))
    · have hit:=lowerPort h (j-3) lo hi id
      dsimp only at hit
      rw [row,show i+3-3=i by ring,show j-3+3=j by ring,show j-3+(i+3)=i+j by ring,tk,site,←dest] at hit
      exact hit

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondCutsFacts
end DiamondCutsFacts
open DiamondCutsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def Hole.cap (h : Hole) (d : ℤ) : ℤ := d-3-3*(h.a+h.row)+h.w
def Hole.slit (h : Hole) : ℤ := h.row-h.a-h.w-3

theorem translatedGate (h : Hole) (d : ℤ) (p : Point) :
    admitted d (h.place p) ↔ p.1+p.2<h.cap d ∧ h.slit<p.1-p.2 := by
  dsimp [admitted,Hole.place,slantChart,Hole.cap,Hole.slit]; omega

def longitudinal (C : ℤ) (p : Point) : Bool := decide (p.1+p.2<C)

private theorem DiamondCutsFacts.stateEquals {a b : State} (e : a.edges=b.edges) (t : a.live=b.live) : a=b := by
  cases a; cases b; simp_all

private theorem DiamondCutsFacts.scriptEquals {a b : Script} (w : a.walls=b.walls) (j : a.jetsAt=b.jetsAt)
    (s : a.seeds=b.seeds) (p : a.allowed=b.allowed) (g : a.allowsEdge=b.allowsEdge) : a=b := by
  cases a; cases b; simp_all

private theorem DiamondCutsFacts.jetsEq {w : ℕ} {P Q : Point→Bool}
    (agree : ∀ n p u, (p,u)∈obJets w n → P p=Q p) (t : ℕ) :
    (Mirror.cutRoom w P).jetsAt t=(Mirror.cutRoom w Q).jetsAt t := by
  apply congrArg unoriented
  ext z
  rcases z with ⟨p,u⟩
  simp only [Finset.mem_filter]
  exact ⟨fun m=>⟨m.1,(agree t p u m.1) ▸ m.2⟩,fun m=>⟨m.1,(agree t p u m.1).symm ▸ m.2⟩⟩

/-- Changing a crop outside the strict chamber and nozzle sources preserves
the entire run, including dormant edges that end beyond the crop. -/
theorem cropAgreement (w : ℕ) (wp : 0 < w) (P Q : Point→Bool)
    (cells : ∀ p, obInside w p → P p=Q p)
    (nozzles : ∀ n p u, (p,u)∈obJets w n → P p=Q p) (t : ℕ) :
    run (Mirror.cutRoom w P) t=run (Mirror.cutRoom w Q) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have raw : offers (Mirror.cutRoom w P) (t+1) (run (Mirror.cutRoom w P) t)=
        offers (Mirror.cutRoom w Q) (t+1) (run (Mirror.cutRoom w Q) t) := by
      unfold offers; rw [ih,jetsEq nozzles]
    have freeEq : free (Mirror.cutRoom w P) (t+1) (run (Mirror.cutRoom w P) t)=
        free (Mirror.cutRoom w Q) (t+1) (run (Mirror.cutRoom w Q) t) := by
      unfold free; rw [raw,ih]; rfl
    have add : accepted (Mirror.cutRoom w P) (t+1) (run (Mirror.cutRoom w P) t)=
        accepted (Mirror.cutRoom w Q) (t+1) (run (Mirror.cutRoom w Q) t) := by
      unfold accepted; rw [freeEq]
    apply stateEquals
    · change _∪_=_∪_; rw [add,ih]
    · ext z; obtain ⟨p,u⟩:=z
      by_cases inRoom : obInside w p
      · change (p,u)∈arrivals _ _ _ ↔ (p,u)∈arrivals _ _ _
        rw [memArrivals,memArrivals,add,ih]
        change (_ ∧ P p=true ∧ _) ↔ (_ ∧ Q p=true ∧ _)
        rw [cells p inRoom]
      · exact iff_of_false (fun tip=>inRoom (cutConfined w wp P (t+1) tip).1)
          (fun tip=>inRoom (cutConfined w wp Q (t+1) tip).1)

private theorem DiamondCutsFacts.nozzleBounds {w n : ℕ} {p u : Point} (jet : (p,u)∈obJets w n) :
    -(w:ℤ) ≤ p.1-p.2 ∧ p.1-p.2 ≤ w ∧ p.1+p.2 < 4*w := by
  unfold obJets at jet; split at jet
  next active =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip] <;> omega
  next => simp at jet

theorem fullTransverse (h : Hole) (d : ℤ) (full : h.slit < -(h.w:ℤ)) (t : ℕ) :
    run (h.child d) t=run (Mirror.cutRoom h.w (longitudinal (h.cap d))) t := by
  apply cropAgreement _ (by have:=h.size; omega)
  · intro p loc
    apply Bool.eq_iff_iff.mpr
    simp only [longitudinal,decide_eq_true_eq,translatedGate]
    dsimp [obInside] at loc; omega
  · intro n p u j
    have bound:=nozzleBounds j
    apply Bool.eq_iff_iff.mpr; simp only [longitudinal,decide_eq_true_eq,translatedGate]; omega

theorem fullLongitudinal (w : ℕ) (wp : 0 < w) (C : ℤ) (far : 4*(w:ℤ) ≤ C) (t : ℕ) :
    run (Mirror.cutRoom w (longitudinal C)) t=run (Mirror.cutRoom w (fun _=>true)) t := by
  apply cropAgreement _ wp
  · intro p loc; dsimp [obInside] at loc; simp [longitudinal]; omega
  · intro n p u j; have bound:=nozzleBounds j; simp [longitudinal]; omega

private theorem DiamondCutsFacts.centralRoom (h : Hole) (d : ℤ) (slit : h.slit=0) :
    h.child d=Mirror.half (Mirror.cutRoom h.w (longitudinal (h.cap d))) := by
  let P:=longitudinal (h.cap d)
  have symm : ∀ p, P p.swap=P p := by intro p; simp [P,longitudinal,add_comm]
  have eq (p : Point) : decide (admitted d (h.place p))=(P p && decide (p.2<p.1)) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Bool.and_eq_true,P,longitudinal,translatedGate,slit]; omega
  have jets (n : ℕ) : (h.child d).jetsAt n=(Mirror.half (Mirror.cutRoom h.w P)).jetsAt n := by
    have hk:=(Mirror.obliqueInlets h.w n).keep P symm
    rw [Mirror.half]
    change unoriented _=(unoriented _).filter Mirror.Visible
    rw [Mirror.Inlets.directedHalf hk]; apply congrArg unoriented
    ext z; rcases z with ⟨p,u⟩
    simp only [Finset.mem_filter,eq,Bool.and_eq_true,decide_eq_true_eq]; tauto
  apply scriptEquals
  · rfl
  · funext n; exact jets n
  · rfl
  · funext p; exact eq p
  · rfl

theorem centralLive (h : Hole) (d : ℤ) (slit : h.slit=0) (t : ℕ) (p u : Point) :
    (p,u)∈(run (h.child d) t).live ↔ p.2<p.1 ∧
      (p,u)∈(run (Mirror.cutRoom h.w (longitudinal (h.cap d))) t).live := by
  rw [centralRoom h d slit]
  exact ((Mirror.halfOblique h.w (longitudinal (h.cap d)) (by
    intro p; simp [longitudinal,add_comm]) t).2.live p u)

theorem noneTransverse (h : Hole) (d : ℤ) (empty : (h.w:ℤ) < h.slit) (t : ℕ) :
    (run (h.child d) t).live=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ tip
  have pair:=cutConfined h.w (by have:=h.size; omega) _ t tip
  have gate:=(translatedGate h d p).mp (of_decide_eq_true pair.2)
  have loc:=pair.1
  dsimp [obInside] at loc
  omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondBudgetFacts
end DiamondBudgetFacts
open DiamondBudgetFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem DiamondBudgetFacts.longSym (C : ℤ) (p : Point) : longitudinal C p.swap=longitudinal C p := by
  simp [longitudinal,add_comm]

theorem inheritsDeath (h : Hole) (d : ℤ) (t : ℕ)
    (dead : (run (Mirror.cutRoom h.w (longitudinal (h.cap d))) t).live=∅) :
    (run (h.child d) t).live=∅ := by
  have choice:=transverseTrichotomy h.a h.row h.w h.after h.before h.past h.fill
  change h.slit < -(h.w:ℤ) ∨ h.slit=0 ∨ (h.w:ℤ)<h.slit at choice
  rcases choice with full|cen|off
  · rw [fullTransverse h d full]; exact dead
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨p,u⟩ hit
    have whole:=((centralLive h d cen t p u).mp hit).2
    simpa [dead] using whole
  · exact noneTransverse h d off t

theorem smallRetires (h : Hole) (d : ℤ) (small : h.w≤3) (t : ℕ) :
    (run (h.child d) t).live=∅ := by
  exact inheritsDeath h d t (interstitialSilent h.w small _ (longSym _) t)

/-- A dyadic scale and an offset-0 or offset-2 ambient bound. For a nonempty
chamber, its longitudinal crop is exactly its standard exceptional intercept,
or all of the strictly occupied room is clear. -/
theorem dyadicBudget (h : Hole) (n k u v : ℕ) (delta : ℤ) (off : delta=0 ∨ delta=2)
    (size : (2:ℕ) ≤ 2^k) (aa : h.a=4*(2^k:ℤ)*u-1)
    (qy : h.row=2*(2*(v:ℤ)+1)*2^k) (we : (h.w:ℤ)=2*2^k-2)
    (nonempty : (h.w:ℤ) < h.cap ((2^n:ℤ)+delta)) :
    (h.cap ((2^n:ℤ)+delta)=2*h.w+2+delta ∨
      4*(h.w:ℤ) ≤ h.cap ((2^n:ℤ)+delta)) ∧
      (h.start:ℤ)+2*h.w ≤ (2^n:ℤ)-6 ∧ 4*(2^k:ℤ) ≤ (2^n:ℤ) := by
  let H:ℤ:=2^k
  have hp : 2 ≤ H := by dsimp [H]; exact_mod_cast size
  have coords : h.a+h.row=4*H*((u:ℤ)+v)+2*H-1 := by rw [aa,qy]; dsimp [H]; ring
  have cap : h.cap ((2^n:ℤ)+delta)=(2^n:ℤ)-12*H*((u:ℤ)+v)-4*H-2+delta := by
    dsimp [Hole.cap]; rw [coords,we]; dsimp [H]; ring
  have pos:=h.after
  have clock : (h.start:ℤ)=8*H*((u:ℤ)+v)+4*H-2 := by
    dsimp [Hole.start]; rw [Int.toNat_of_nonneg (by omega),coords]; ring
  have base : 0 ≤ H*((u:ℤ)+v) := by positivity
  have need : 4*H ≤ (2^n:ℤ) := by rw [cap,we] at nonempty; change 2*H-2 < _ at nonempty; rcases off with rfl|rfl <;> linarith
  have kn : k+2 ≤ n := by
    by_contra! no
    have lt:=pow_lt_pow_right₀ (by decide : (1:ℤ)<2) no
    rw [pow_add] at lt; change (2^n:ℤ)<H*4 at lt; linarith
  let K:ℤ:=2^(n-(k+2))
  have divide : (2^n:ℤ)=4*H*K := by
    dsimp [K,H]
    calc
      (2:ℤ)^n=2^((k+2)+(n-(k+2))) := congrArg (fun q : ℕ => (2:ℤ)^q) (by omega)
      _ = _ := by rw [pow_add,pow_add]; ring
  let c:=K-3*((u:ℤ)+v)-1
  have intercept : h.cap ((2^n:ℤ)+delta)=4*H*c-2+delta := by rw [cap,divide]; dsimp [c]; ring
  have cp : 1 ≤ c := by
    by_contra! no
    have z:=mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4*H) (by omega : c ≤ 0)
    rw [intercept] at nonempty; rcases off with rfl|rfl <;> omega
  have coarse : 12*H*((u:ℤ)+v)+8*H ≤ (2^n:ℤ) := by
    have t:=mul_le_mul_of_nonneg_left cp (by linarith : 0 ≤ 4*H)
    rw [divide]; dsimp [c] at t; linarith
  refine ⟨?_,?_,need⟩
  · by_cases one : c=1
    · left; rw [intercept,one,we]; dsimp [H]; ring
    · right
      have capLow:=mul_le_mul_of_nonneg_left (by omega : (2:ℤ)≤c) (by linarith : 0≤4*H)
      rw [intercept,we]; change 4*(2*H-2) ≤ _; rcases off with rfl|rfl <;> linarith
  · rw [clock,we]; change 8*H*((u:ℤ)+v)+4*H-2+2*(2*H-2) ≤ _; linarith

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace SignedRetirementFacts
end SignedRetirementFacts
open SignedRetirementFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

theorem noCrop (w : ℕ) : Mirror.cutRoom w (fun _=>true)=oblique w := by
  unfold Mirror.cutRoom oblique
  congr 1; funext t; simp

/-- A child clock of length 2w is past all scheduled nozzles. -/
theorem afterLast (w : ℕ) (P : Point→Bool) (dead : (run (Mirror.cutRoom w P) (2*w)).live=∅)
    (t : ℕ) (later : 2*w ≤ t) : (run (Mirror.cutRoom w P) t).live=∅ := by
  induction t,later using Nat.le_induction with
  | base => exact dead
  | succ n hn ih =>
    have noJet : (Mirror.cutRoom w P).jetsAt (n+1)=∅ := by
      have beyond : ¬(3≤n+1 ∧ n+1≤2*w ∧ (n+1)%2=1) := by omega
      simp only [Mirror.cutRoom,obJets,if_neg beyond,Finset.filter_empty,unoriented,Finset.image_empty]
    have noRaw : offers (Mirror.cutRoom w P) (n+1) (run (Mirror.cutRoom w P) n)=∅ := by
      simp [offers,ih,noJet]
    have noAdd : accepted (Mirror.cutRoom w P) (n+1) (run (Mirror.cutRoom w P) n)=∅ := by
      simp [accepted,free,noRaw]
    simp [run,advance,noAdd,arrivals,vertices]

/-- The two smaller oblique families used by a physical signed sector with
ambient L+delta. The first crop is the ordinary unrestricted room. -/
structure Subrooms (L : ℕ) (delta : ℤ) : Prop where
  full (k w : ℕ) (scale : 2 ≤ 2^k) (width : w=2*2^k-2) (smaller : 4*2^k ≤ L) :
    (run (Mirror.cutRoom w (fun _=>true)) (2*w)).live=∅
  clipped (k w : ℕ) (scale : 2 ≤ 2^k) (width : w=2*2^k-2) (smaller : 4*2^k ≤ L) :
    (run (Mirror.cutRoom w (longitudinal (2*(w:ℤ)+2+delta))) (2*w)).live=∅

theorem addressedDeath (h : Hole) (n : ℕ) (delta : ℤ) (off : delta=0 ∨ delta=2)
    (id : Indexed h) (resolved : Subrooms (2^n) delta) (t : ℕ)
    (late : (2^n:ℤ)-6 ≤ (h.start:ℤ)+t)
    (withinRegion : (h.w:ℤ)<h.cap ((2^n:ℤ)+delta)) :
    (run (h.child ((2^n:ℤ)+delta)) t).live=∅ := by
  rcases id with small|⟨k,u,v,hp,_,ap,qp,wp⟩
  · exact smallRetires h _ small t
  have data:=dyadicBudget h n k u v delta off hp ap qp wp withinRegion
  have large : 4*2^k ≤ 2^n := by exact_mod_cast data.2.2
  have ww : h.w=2*2^k-2 := by
    have hpos : 2 ≤ 2*2^k := by omega
    exact_mod_cast (show (h.w:ℤ)=((2*2^k-2:ℕ):ℤ) by rw [Nat.cast_sub hpos]; push_cast; exact wp)
  have later : 2*h.w ≤ t := by omega
  apply inheritsDeath
  rcases data.1 with narrow|clear
  · rw [narrow]; exact afterLast h.w _ (resolved.clipped k h.w hp ww large) t later
  · rw [fullLongitudinal h.w (by have:=h.size; omega) _ clear t]
    exact afterLast h.w _ (resolved.full k h.w hp ww large) t later

private theorem SignedRetirementFacts.portEnds (h : Hole) (z b : Point) (t : ℕ) (port : (z,b)∈obJets h.w t) :
    obInside h.w b ∨ obVertex h.w b := by
  unfold obJets at port; split at port
  next cond =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at port
    rcases port with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,obInside,obVertex,obRim,Prod.swap] <;> omega
  next => simp at port

/-- Extract the exact canonical child and its local clock from a live physical
descendant of a genuinely delayed upper-slant event. In particular the
physical chamber was already at least three ticks old at the initial event. -/
private theorem SignedRetirementFacts.lineageClock {d a b p q} (h : Descends d a p b q) : a ≤ b := by
  induction h with
  | self => exact Nat.le_refl _
  | next _ _ ih => exact Nat.le_step ih

theorem upperChamber (d : ℤ) (wide : 4≤d) (s t : ℕ) (p u q z prev : Point)
    (source : (p,u)∈(run (diamond d) s).live)
    (onFace : onUpper s p) (even : s%2=0)
    (turn : q=(p.1+1,p.2-1) ∨ q=(p.1-1,p.2+1))
    (first : (q,p)∈(run (diamond d) (s+1)).live)
    (delayed : ¬onHull (s+1) q) (chain : Descends d (s+1) q t z)
    (tip : (z,prev)∈(run (diamond d) t).live) :
    ∃ h : Hole, ∃ tau : ℕ, Indexed h ∧ h.start+tau=t ∧ h.start+3 ≤ t ∧
      (h.w:ℤ) < h.cap d ∧
      ((h.localPoint z,h.localPoint prev)∈(run (h.child d) tau).live) := by
  obtain ⟨port⟩:=upperAddress d wide s p u q onFace even source first delayed turn
  let h:=port.hole
  have gp : h.gate d port.target := by
    have whereAt:=diamondRecords first
    change admitted d (port.hole.place port.target); rw [port.land]; exact ⟨whereAt.2.1,whereAt.2.2.1⟩
  have noMax : ¬onUpper (s+1) q := fun hit=>delayed (Or.inr (Or.inl hit))
  have enter : obInside h.w port.target := by
    rcases portEnds h port.source port.target _ port.port with interior|wall
    · exact interior
    · have birth:=signedWallFirst d wide h.a h.row h.w (by have:=h.size; omega)
        h.after h.before h.past h.fill port.target wall gp
      change FirstLine d (port.hole.place port.target) at birth; rw [port.land] at birth
      exact False.elim (noMax (liveOnFirstLine first birth))
  have initial : h.inside d (h.localPoint q) := by
    rw [←port.land]; change h.inside d (h.localPoint (h.place port.target)); rw [Hole.localPlace]; exact ⟨enter,gp⟩
  have still:=(descendantStays h d wide initial noMax chain).1
  have lt : s+1 ≤ t := lineageClock chain
  let tau:=t-h.start
  have time : h.start+tau=t := by dsimp [tau,h]; have:=port.time; omega
  have real : (h.place (h.localPoint z),h.place (h.localPoint prev))∈(run (diamond d) (h.start+tau)).live := by
    rw [Hole.placeLocal,Hole.placeLocal,time]; exact tip
  have localSite:=(signedLive h d wide tau (h.localPoint z) (h.localPoint prev) still).mp real
  have on : 3 ≤ port.clock+1 := by
    have m:=port.port
    unfold obJets at m; split at m
    next active => exact active.1
    next => simp at m
  have age : h.start+3 ≤ t := by have src:=port.time; change h.start+port.clock=s at src; omega
  have permitted : (h.w:ℤ)<h.cap d := by
    have ok:=(translatedGate h d _).mp still.2
    have geom:=still.1.1; omega
  exact ⟨h,tau,port.indexed,time,age,permitted,localSite⟩

/-- Any actual delayed lineage born on the upper slant front is retired by
L−6, conditional only on the two actual smaller oblique room families.
This includes the D(L) case and the acute D(L+2) case. -/
theorem upperSectorDone (n : ℕ) (delta : ℤ) (off : delta=0 ∨ delta=2)
    (wide : 4≤(2^n:ℤ)+delta) (resolved : Subrooms (2^n) delta)
    (s t : ℕ) (p u q z prev : Point)
    (source : (p,u)∈(run (diamond ((2^n:ℤ)+delta)) s).live)
    (onFace : onUpper s p) (even : s%2=0)
    (turn : q=(p.1+1,p.2-1) ∨ q=(p.1-1,p.2+1))
    (first : (q,p)∈(run (diamond ((2^n:ℤ)+delta)) (s+1)).live)
    (delayed : ¬onHull (s+1) q) (chain : Descends ((2^n:ℤ)+delta) (s+1) q t z)
    (tip : (z,prev)∈(run (diamond ((2^n:ℤ)+delta)) t).live) :
    (t:ℤ)<(2^n:ℤ)-6 := by
  let d:ℤ:=(2^n:ℤ)+delta
  obtain ⟨h,tau,idx,time,_,permitted,localSite⟩:=upperChamber d wide s t p u q z prev source
    onFace even turn first delayed chain tip
  by_contra! late
  have dead:=addressedDeath h n delta off idx resolved tau (by omega) permitted
  change (run (h.child d) tau).live=∅ at dead
  rw [dead] at localSite; exact Finset.notMem_empty _ localSite

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal.East
namespace EastLineageFacts
end EastLineageFacts
open EastLineageFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

def Chamber.localPoint (h : Chamber) (p : Point) := Shift.put h.offset p

@[simp] theorem Chamber.placeLocal (h : Chamber) (p : Point) : h.place (h.localPoint p)=p := by
  rw [←Chamber.lift]; exact Shift.pullPut _ _
@[simp] theorem Chamber.localPlace (h : Chamber) (p : Point) : h.localPoint (h.place p)=p := h.project p

private theorem EastLineageFacts.staysBehind {d : ℤ} {t : ℕ} {p q : Point} (below : p.1 < (t:ℤ))
    (tip : (q,p)∈(run (diamond d) (t+1)).live) : q.1 < ((t+1:ℕ):ℤ) := by
  have shape:=(allDiamondTips d (t+1) tip).2.1
  unfold AxialChamber.heading at shape; split at shape <;> omega

private theorem EastLineageFacts.keepLive {d : ℤ} {t : ℕ} {p q : Point} (tip : (q,p)∈(run (diamond d) (t+1)).live) :
    axialGate d q := by
  have valid:=diamondRecords tip; dsimp [axialGate]; rw [abs_eq_max_neg]; omega

theorem descendantInside (h : Chamber) (d : ℤ) (wide : 4≤d) {s t : ℕ} {a p : Point}
    (initial : axisInterior h.seed d (h.localPoint a)) (below : a.1 < (s:ℤ))
    (chain : Descends d s a t p) : axisInterior h.seed d (h.localPoint p) ∧ p.1 < (t:ℤ) := by
  induction chain with
  | self => exact ⟨initial,below⟩
  | @next t p q prev tip ih =>
    have behind:=staysBehind ih.2 tip
    have g : axisEligible h.seed d (h.localPoint q) := by
      change axialGate d (h.place (h.localPoint q)); rw [Chamber.placeLocal]; exact keepLive tip
    refine ⟨⟨?_,g⟩,behind⟩
    by_contra outside
    have head:=(allDiamondTips d (t+1) tip).2.1
    have ad : Adjacent (h.localPoint q) (h.localPoint p) := by
      unfold AxialChamber.heading at head; split at head <;> dsimp [Adjacent,Chamber.localPoint,Shift.put] <;> omega
    rcases sideBarrier (by omega) ih.1.1 outside ad with wall|⟨x,y,seam⟩
    · have birth:=firstAxialWall wide h.seed h.scale _ wall g
      change FirstColumn d (h.place (h.localPoint q)) at birth; rw [Chamber.placeLocal] at birth
      exact behind.ne (liveAtColumn tip birth)
    · have blk:=axialOpposing h.seed h.scale d wide t (h.localPoint q) (h.localPoint p) (Or.inl ⟨g,ih.1.2⟩) seam ⟨x,y⟩
      change mkEdge (h.place (h.localPoint q)) (h.place (h.localPoint p))∉_ at blk
      rw [Chamber.placeLocal,Chamber.placeLocal] at blk
      exact blk ((neighbor_mk (fun _=>acceptedCanon) _ _).mp (memArrivals.mp tip).2.2.2)

private theorem EastLineageFacts.timeOrder {d a b p q} (hist : Descends d a p b q) : a≤b := by
  induction hist with
  | self => exact Nat.le_refl _
  | next _ _ ih => exact Nat.le_succ_of_le ih

theorem risingChamber (d : ℤ) (wide : 4≤d) (s t : ℕ) (p u q z prev : Point)
    (source : (p,u)∈(run (diamond d) s).live) (east : p.1=s) (odd : s%2=1)
    (up : q=(p.1,p.2+1)) (dir : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2))
    (first : (q,p)∈(run (diamond d) (s+1)).live) (delayed : ¬onHull (s+1) q)
    (chain : Descends d (s+1) q t z) (tip : (z,prev)∈(run (diamond d) t).live) :
    ∃ h : Chamber, ∃ tau : ℕ, h.start+tau=t ∧ h.start+4≤t ∧
      ((h.localPoint z,h.localPoint prev)∈(run (h.child d) tau).live) := by
  obtain ⟨m⟩:=risingPort d wide s p u q source east odd up dir delayed
  let h:=m.chamber
  have seed : axisInterior h.seed d (h.localPoint q) := by
    constructor
    · rw [←m.placeTo]; change sideInside (2*h.seed.H) (h.localPoint (h.place m.toSite)); rw [Chamber.localPlace]; exact m.within
    · change axialGate d (h.place (h.localPoint q)); rw [Chamber.placeLocal]; exact keepLive first
  have stay:=(descendantInside h d wide seed (by rw [up]; dsimp; omega) chain).1
  have lower:=timeOrder chain
  let tau:=t-h.start
  have time:=m.time
  change h.start+m.age=s at time
  have endt : h.start+tau=t := by dsimp [tau]; omega
  have age : 4 ≤ m.age+1 := by
    have ok:=m.jet; unfold axialJets at ok; split at ok
    next on => exact on.1
    next => simp at ok
  refine ⟨h,tau,endt,by omega,(axialLive h d wide tau _ _ stay).mp ?_⟩
  rw [Chamber.placeLocal,Chamber.placeLocal,endt]; exact tip

end ToothpickGrowth.DiamondPortal.East

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen

theorem reflectHistory {d s t p q} (chain : Descends d s p t q) :
    Descends d s (Horizontal.point 0 p) t (Horizontal.point 0 q) := by
  induction chain with
  | self => exact Descends.self _ _
  | next earlier tip ih => exact ih.next (((diamondReflection _ _).2 _ _).mpr tip)

theorem reflectHull {t : ℕ} {p : Point} : onHull t (Horizontal.point 0 p) ↔ onHull t p := by
  dsimp [onHull,Horizontal.point]; constructor <;> rintro (e|s|b) <;> first | exact Or.inl e | right; omega

theorem reflectMove {p q u : Point}
    (move : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) :
    ((Horizontal.point 0 q).1-(Horizontal.point 0 p).1,(Horizontal.point 0 q).2-(Horizontal.point 0 p).2)∈
      branchDirs ((Horizontal.point 0 p).1-(Horizontal.point 0 u).1,(Horizontal.point 0 p).2-(Horizontal.point 0 u).2) := by
  dsimp [Horizontal.point]
  by_cases x : p.1-u.1=0 <;> by_cases y : p.2-u.2=0
  all_goals have neg : (-p.2+u.2=0) ↔ p.2-u.2=0 := by omega
  all_goals simp [branchDirs,x,y,neg] at move ⊢ <;> omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

/-- Midpoint age test on an actual signed run. A nonempty chamber has an
inlet at least three physical ticks after the run start; this rules out
the dyadic central newborn without any special finite replay. -/
theorem signedMidClock (h : Hole) (k j u v : ℕ)
    (aa : h.a=4*(2^j:ℤ)*u-1) (qy : h.row=2*(2*(v:ℤ)+1)*2^j)
    (we : (h.w:ℤ)=2*2^j-2) (t : ℕ) (time : t=2*2^k-2) (old : h.start+3 ≤ t) :
    h.start+2*h.w ≤ t ∧ 2*2^j < 2^k := by
  let U:=2*2^j*u
  let V:=2*2^j*v
  have uu : (U:ℤ)=2*(2^j:ℤ)*u := by dsimp [U]
  have vv : (V:ℤ)=2*(2^j:ℤ)*v := by dsimp [V]
  have base : ((h.start:ℕ):ℤ)=4*((U:ℤ)+V+2^j)-2 := by
    dsimp [Hole.start]; rw [Int.toNat_of_nonneg (by have:=h.after; omega),aa,qy,uu,vv]; ring
  have align : h.start+2=4*(U+V+2^j) := by
    exact_mod_cast (show (h.start:ℤ)+2=4*((U:ℤ)+V+2^j) by omega)
  have pos : 0 < 2^j := Nat.two_pow_pos j
  have size : h.w=2*2^j-2 := by
    have ok : 2 ≤ 2*2^j := by omega
    exact_mod_cast (show (h.w:ℤ)=((2*2^j-2:ℕ):ℤ) by rw [Nat.cast_sub ok]; push_cast; exact we)
  have limit:=AxialMidpoint.signedCloses (j:=j) (k:=k) (U:=U) (V:=V)
    (show 2*2^j∣U from ⟨u,rfl⟩) (show 2*2^j∣V from ⟨v,rfl⟩) (by omega)
  exact ⟨by omega,limit.2⟩

theorem looseClears (h : Hole) (k : ℕ) (d : ℤ) (clear : 3*(2*(2^k:ℤ))+3 ≤ d)
    (young : h.start ≤ 2*2^k-2) : 4*(h.w:ℤ) ≤ h.cap d := by
  have pos:=h.after
  have stamp : (h.start:ℤ)=2*(h.a+h.row) := by
    dsimp [Hole.start]; rw [Int.toNat_of_nonneg (by omega)]
  have Hpos : 0 < 2^k := Nat.two_pow_pos k
  have bound : (h.start:ℤ) ≤ 2*(2^k:ℤ)-2 := by
    have z : 2 ≤ 2*2^k := by omega
    have cast : (h.start:ℤ) ≤ ((2*2^k-2:ℕ):ℤ) := by exact_mod_cast young
    simpa only [Nat.cast_sub z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using cast
  dsimp [Hole.cap]; omega

/-- At the V-room midpoint H−2 every delayed upper signed lineage in a
sufficiently loose diamond is absent. Only ordinary full oblique children
with strictly smaller dyadic scale are assumed extinct. -/
theorem upperMidpointDone (k : ℕ) (d : ℤ) (wide : 4≤d) (loose : 3*(2*(2^k:ℤ))+3≤d)
    (full : ∀ j w : ℕ, 2 ≤ 2^j → w=2*2^j-2 → 2*2^j < 2^k →
      (run (Mirror.cutRoom w (fun _=>true)) (2*w)).live=∅)
    (s : ℕ) (p u q z prev : Point)
    (source : (p,u)∈(run (diamond d) s).live) (onFace : onUpper s p) (even : s%2=0)
    (turn : q=(p.1+1,p.2-1) ∨ q=(p.1-1,p.2+1))
    (first : (q,p)∈(run (diamond d) (s+1)).live)
    (delayed : ¬onHull (s+1) q) (chain : Descends d (s+1) q (2*2^k-2) z) :
    (z,prev)∉(run (diamond d) (2*2^k-2)).live := by
  intro tip
  obtain ⟨h,tau,id,time,aged,_,inside⟩:=upperChamber d wide _ _ _ _ _ _ _ source onFace even turn first delayed chain tip
  have dead : (run (h.child d) tau).live=∅ := by
    rcases id with sm|⟨j,U,V,jp,_,aa,qy,ww⟩
    · exact smallRetires h d sm tau
    have lifetime:=signedMidClock h k j U V aa qy ww (2*2^k-2) rfl aged
    have bound:=looseClears h k d loose (by omega)
    have size : h.w=2*2^j-2 := by
      have ok : 2 ≤ 2*2^j := by omega
      exact_mod_cast (show (h.w:ℤ)=((2*2^j-2:ℕ):ℤ) by rw [Nat.cast_sub ok]; push_cast; exact ww)
    apply inheritsDeath
    rw [fullLongitudinal h.w (by have:=h.size; omega) _ bound tau]
    exact afterLast h.w _ (full j h.w jp size lifetime.2) tau (by omega)
  rw [dead] at inside; exact Finset.notMem_empty _ inside

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen

def EastClosed (d : ℤ) (t : ℕ) := ∀ (h : East.Chamber) (tau : ℕ), h.start+tau=t → h.start+4≤t →
  (run (h.child d) tau).live=∅

def UpperClosed (d : ℤ) (t : ℕ) := ∀ (s : ℕ) (p u q z prev : Point),
  (p,u)∈(run (diamond d) s).live → onUpper s p → s%2=0 →
  (q=(p.1+1,p.2-1) ∨ q=(p.1-1,p.2+1)) →
  (q,p)∈(run (diamond d) (s+1)).live → ¬onHull (s+1) q →
  Descends d (s+1) q t z → (z,prev)∉(run (diamond d) t).live

/-- Whole-pulse census. Every late record away from the three maximal
faces would have a first off-face move. Reflection covers the two lower
orientations using precisely the same local hypotheses. -/
theorem allOnFaces (d : ℤ) (wide : 4≤d) (t : ℕ) (eastDone : EastClosed d t) (upperDone : UpperClosed d t)
    (z prev : Point) (tip : (z,prev)∈(run (diamond d) t).live) : onHull t z := by
  by_contra behind
  obtain ⟨s,_,p,u,q,source,upper,first,delay,move,tail⟩:=firstDeparture tip behind
  have rising {P U Q Z V : Point} (old : (P,U)∈(run (diamond d) s).live)
      (atEast : P.1=s) (odd : s%2=1) (up : Q=(P.1,P.2+1))
      (choose : (Q.1-P.1,Q.2-P.2)∈branchDirs (P.1-U.1,P.2-U.2))
      (born : (Q,P)∈(run (diamond d) (s+1)).live) (lag : ¬onHull (s+1) Q)
      (chain : Descends d (s+1) Q t Z) (hot : (Z,V)∈(run (diamond d) t).live) : False := by
    obtain ⟨h,tau,clk,age,localTip⟩:=East.risingChamber d wide s t P U Q Z V old atEast odd up choose born lag chain hot
    have quiet:=eastDone h tau clk age
    rw [quiet] at localTip; exact Finset.notMem_empty _ localTip
  rcases departureType source upper move delay with ⟨e,odd,x,down|up⟩|⟨uFace,ev,turn⟩|⟨lFace,ev,turn⟩
  · apply rising (((diamondReflection _ _).2 _ _).mpr source) e odd _ (reflectMove move)
      (((diamondReflection _ _).2 _ _).mpr first) (fun hit=>delay (reflectHull.mp hit)) (reflectHistory tail)
      (((diamondReflection _ _).2 _ _).mpr tip)
    apply Prod.ext; exact x; dsimp [Horizontal.point]; omega
  · exact rising source e odd (Prod.ext x up) move first delay tail tip
  · exact upperDone s p u q z prev source uFace ev turn first delay tail tip
  · let f:=Horizontal.point 0
    have roof : onUpper s (f p) := by dsimp [onUpper,f,Horizontal.point]; omega
    have reflected : f q=((f p).1+1,(f p).2-1) ∨ f q=((f p).1-1,(f p).2+1) := by
      rcases turn with rfl|rfl
      · left; apply Prod.ext <;> dsimp [f,Horizontal.point] <;> omega
      · right; apply Prod.ext <;> dsimp [f,Horizontal.point] <;> omega
    exact upperDone s (f p) (f u) (f q) (f z) (f prev) (((diamondReflection _ _).2 _ _).mpr source)
      roof ev reflected (((diamondReflection _ _).2 _ _).mpr first) (fun hit=>delay (reflectHull.mp hit))
      (reflectHistory tail) (((diamondReflection _ _).2 _ _).mpr tip)

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
namespace DiamondLastFrontFacts
end DiamondLastFrontFacts
open DiamondLastFrontFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen

private theorem DiamondLastFrontFacts.dyadicMissing (k : ℕ) (large : 2 ≤ (2:ℕ)^k) (y : ℤ) (small : |y|<2) :
    pascal (2^k) y=0 := by
  by_contra live
  have nonzero : pascal (1*2^k) y≠0 := by simpa using live
  obtain ⟨z,pos⟩:=Diamond.scaledSupport k 1 y nonzero
  have rz : (2:ℤ)≤2^k := by exact_mod_cast large
  have zero : z=0 := by
    rcases lt_trichotomy z 0 with neg|eq|positive
    · have mz:=mul_le_mul_of_nonneg_left (show z≤ -1 by omega) (show 0≤(2:ℤ)^k by omega)
      rw [abs_eq_max_neg] at small; simp only [mul_neg_one] at mz; omega
    · exact eq
    · have mz:=mul_le_mul_of_nonneg_left (show 1≤z by omega) (show 0≤(2:ℤ)^k by omega)
      rw [abs_eq_max_neg] at small; simp only [mul_one] at mz; omega
  rw [pos,Diamond.scaledAt,zero] at nonzero; exact nonzero (by decide)

theorem facesGone (n : ℕ) (large : 4 ≤ (2:ℕ)^n) (delta : ℤ) (off : delta=0 ∨ delta=2)
    (p u : Point) (tip : (p,u)∈(run (diamond ((2^n:ℤ)+delta)) (2^n-2)).live) :
    ¬onHull (2^n-2) p := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by rintro rfl; norm_num at large : n≠0)
  have clk : 2^k.succ-2=(2^k.succ-3)+1 := by omega
  have physical:=tip; rw [clk] at physical
  have lim:=diamondRecords physical
  have scale : 2 ≤ (2:ℕ)^k := by rw [pow_succ] at large; omega
  have same : ((2:ℕ)^k:ℤ)=(2:ℤ)^k := by simp
  have cc : ((2^k.succ-2:ℕ):ℤ)=2*(2:ℤ)^k-2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_pow]; simp only [Nat.cast_ofNat,pow_succ]; ring
  rintro (east|upper|lower)
  · have yes : eastTip ((2^k.succ:ℤ)+delta) (2^k.succ-2) p.2 := ⟨u,by simpa only [←east,Prod.mk.eta] using tip⟩
    have wide : 4≤(2:ℤ)^k.succ+delta := by rw [pow_succ]; omega
    have value:=physicalEastClosed _ wide (2^k.succ-2) p.2
    rw [truth,if_pos yes] at value
    have row : (2^k.succ-2+1)/2+1=2^k := by rw [pow_succ]; omega
    have cap : |p.2|<2 := by rw [abs_eq_max_neg]; rw [pow_succ] at lim; omega
    rw [row,dyadicMissing k scale _ cap] at value; split at value <;> exact one_ne_zero value
  · dsimp [Diamond.supportSum] at upper; rw [pow_succ] at lim; rw [pow_succ] at upper; omega
  · dsimp [Diamond.supportSum] at lower; rw [pow_succ] at lim; rw [pow_succ] at lower; omega

end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen

/-- At H−2 in a loose diamond there are no delayed records anywhere.
Here H=2·2^k. The hypotheses are only earlier ordinary axial and oblique
families; the physical chamber address supplies the strict size bounds. -/
theorem looseTerminal (k : ℕ) (d : ℤ) (wide : 4≤d) (loose : 3*(2*(2^k:ℤ))+3≤d)
    (ax : ∀ j : ℕ, 2≤2^j → j<k → (run (Frozen.axial (2^j)) (2*2^j)).live=∅)
    (ob : ∀ j w : ℕ, 2≤2^j → w=2*2^j-2 → 2*2^j<2^k → (run (oblique w) (2*w)).live=∅)
    (z u : Point) (tip : (z,u)∈(run (diamond d) (2*2^k-2)).live) : onHull (2*2^k-2) z := by
  apply allOnFaces d wide _ _ _ z u tip
  · intro h tau clk age
    obtain ⟨late,small,a,b⟩:=East.looseBudget h k d loose tau clk age
    rw [East.bothFull h d a b tau,←East.allRoom]
    apply East.silentAfter _ _ _ tau late
    rw [East.allRoom]; exact ax h.seed.h h.size small
  · apply upperMidpointDone k d wide loose
    intro j w hp ww small; rw [noCrop]; exact ob j w hp ww small
end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueBirthCoverageFacts
end ObliqueBirthCoverageFacts
open ObliqueBirthCoverageFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Frozen.Mirror
private theorem ObliqueBirthCoverageFacts.jetOffAxis {H t : ℕ} {p q} (m : (p,q)∈obJets H t) : p.1≠p.2 := by
  unfold obJets at m
  split at m
  next clock =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip] <;> omega
  next=>simp at m

/-- A newborn site's first incident spoke may still be a multiple
arrival. Its source is upper and permitted even in that case. -/
theorem originOfUnoccupied {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    {p q : Point} (hi : q.1<q.2) (new : q∉vertices (run (limited H rear A) t).edges)
    (field : Edges (run (limited H rear A) t).edges)
    (sterile : NoAxis (run (limited H rear A) t).live)
    (add : mkEdge p q∈accepted (limited H rear A) (t+1) (run (limited H rear A) t)) :
    p.1<p.2 ∧ A (p.1+p.2)=true := by
  have fam:=limitedFamily H rear A
  obtain ⟨a,b,eq,older,permission,origin⟩:=actualOrigin rear A add
  rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have off : a.1≠a.2 := by
      rcases origin with jet|⟨u,hot,_⟩
      · exact jetOffAxis jet
      · exact sterile _ _ hot
    obtain ⟨v,w,m,_,_,phase,_⟩:=acceptedSource fam (runInvariant fam t) add
    have near : Adjacent a b := by
      have step:=phase.1
      rcases in_mk_edge m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [Adjacent] at step ⊢ <;> omega
    refine ⟨?_,permission⟩
    by_contra lose
    have swap : b=a.swap := by apply Prod.ext <;> dsimp [Adjacent] at near ⊢ <;> omega
    exact new (swap ▸ (field.vertex _).mpr older)
  · exact (new older).elim

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Mirror
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem canonicalRear (w : ℕ) : Edges (obRear w) := by
  constructor <;> intro e m <;> obtain ⟨i,hi,edge⟩:=Finset.mem_biUnion.mp m
  · rcases Finset.mem_insert.mp edge with eq|eq
    · subst e; exact canon_mk _ _
    · obtain rfl:=Finset.mem_singleton.mp eq; exact canon_mk _ _
  · let j:=w-1-i
    have bound:=Finset.mem_range.mp hi
    have jc : (j:ℤ)=(w:ℤ)-1-i := by dsimp [j]; omega
    have jj : (w:ℤ)-1-j=i := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),?_⟩
    rcases Finset.mem_insert.mp edge with eq|eq
    · rw [eq,flipMk]
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.swap_prod_mk]
      right; rw [jj,jc]
    · rw [Finset.mem_singleton.mp eq,flipMk]
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.swap_prod_mk]
      left; rw [jj,jc]

theorem canonicalRoofs (w : ℕ) : Edges (obRoofs w) := by
  constructor <;> intro e m <;> obtain ⟨i,hi,edge⟩:=Finset.mem_biUnion.mp m
  · rcases Finset.mem_insert.mp edge with eq|eq
    · subst e; exact canon_mk _ _
    · obtain rfl:=Finset.mem_singleton.mp eq; exact canon_mk _ _
  · apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,?_⟩
    rcases Finset.mem_insert.mp edge with eq|eq
    · rw [eq,flipMk]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    · rw [Finset.mem_singleton.mp eq,flipMk]
      exact Finset.mem_insert_self _ _
end ToothpickGrowth.Room.Frozen.Mirror
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Frozen.Mirror

/-- The physical axial mirror facts for an oblique room are independent
of which symmetric fixed rear is used. In particular they apply to both
the original cardinal rear and the inherited square rear. -/
theorem mirrorData {H : ℕ} (rear : Finset Edge) (A : ℤ→Bool) (walls : Edges rear) (t : ℕ) :
    Edges (run (limited H rear A) t).edges ∧ NoAxis (run (limited H rear A) t).live := by
  let P:Point→Bool:=fun p=>A (p.1+p.2)
  have paired : ∀ p : Point,P p.swap=P p := by intro p;dsimp [P];rw [add_comm]
  let sc:=limited H rear A
  have inlet (n : ℕ) := (obliqueInlets H n).keep P paired
  have spec : Symmetric sc :=
    ⟨walls.union (canonicalRoofs H),fun n=>(inlet n).edges,
      by intro p u m;simp [sc,limited,withCuts] at m,paired,by intros;rfl⟩
  have clean : CleanScript sc :=
    ⟨by intro p u m;simp [sc,limited,withCuts] at m,fun n=>(inlet n).noLoops⟩
  have start : NoAxis sc.seeds := by intro p u m;simp [sc,limited,withCuts] at m
  exact ⟨(cleanRun spec clean t).edges,axisSterile spec clean start (fun n=>(inlet n).noLine) t⟩

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.DiamondPortal

theorem nozzleSum {H t : ℕ} {p q : Point} (j : (p,q)∈obJets H (t+1)) :
    (H:ℤ)<p.1+p.2 := by
  unfold obJets at j
  split at j
  next clock =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at j
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,Prod.swap] <;> omega
  next => simp at j

theorem obEmitSum {H t : ℕ} (hp : 0<H) (A : ℤ→Bool) {p q : Point} (origin :
    (p,q)∈obJets H (t+1) ∨ ∃ u,(p,u)∈(run (limited H (obRear H) A) t).live ∧
      (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : (H:ℤ)<p.1+p.2 := by
  rcases origin with j|⟨u,l,_⟩
  · exact nozzleSum j
  · exact (nativeEnclosure hp A _ _ _ l).1

/-- Every accepted arrival to a previously unoccupied watched site is
represented in the edge scope, including simultaneous multiple hits. -/
theorem nativeArrival {H t : ℕ} (big : 0<H) (A : ℤ→Bool) {e p} (inside : domain H p)
    (fresh : p∉vertices (run (limited H (obRear H) A) t).edges)
    (add : e∈accepted (limited H (obRear H) A) (t+1) (run (limited H (obRear H) A) t)) (endpt : touches e p) :
    tracked H e := by
  obtain ⟨a,b,rfl,old,_,origin⟩:=actualOrigin (obRear H) A add
  have mir:=mirrorData (H:=H) (obRear H) A (Mirror.canonicalRear H) t
  have ends : a=p ∨ b=p := by
    rcases mk_cases a b with e|e <;> rw [e] at endpt <;> dsimp [touches] at endpt <;> tauto
  obtain rfl : b=p := ends.resolve_left (fun eq=>fresh (eq ▸ old))
  have up:= (originOfUnoccupied (obRear H) A inside.1.2 fresh mir.1 mir.2 add).1
  have ga:openGate H a:= ⟨obEmitSum big A origin,up⟩
  apply trackArrival inside endpt (canon_mk _ _)
  rcases mk_cases a b with eq|eq <;> rw [eq]
  · exact ⟨ga,inside.1⟩
  · exact ⟨inside.1,ga⟩

/-- The two extra diamond seeds satisfy both gate inequalities, just
like every eventual dynamic emitter. -/
theorem diamondEmitGate {H t : ℕ} (big : 4≤H) {a b : Point} (live : (a,b)∈(run (diamond ((H:ℤ)+2)) t).live) :
    -4<a.1+a.2 ∧ a.1-a.2<(H:ℤ) := by
  cases t with
  | zero=>change (a,b)∈diamondSeeds at live;simp [diamondSeeds] at live;rcases live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
  | succ t=>have h:=diamondRecords live;exact ⟨h.1,by have z:=h.2.2.2.1;omega⟩

/-- A source selected in the original oblique upper half cannot be lower
than the mirror when the accepted edge is watched. -/
theorem emittingUpper {H : ℕ} {p q : Point} (adj : Adjacent p q) (off : p.1≠p.2) (w : tracked H (mkEdge p q)) : p.1<p.2 := by
  rcases w.2.2 with direct|⟨_,s⟩
  · rcases mk_cases p q with eq|eq <;> rw [eq] at direct
    · exact direct.1.2
    · exact direct.2.1.2
  · rw [opp_mk] at s
    rcases mk_cases (p.1,q.2) (q.1,p.2) with eq|eq <;> rw [eq] at s <;>
      have a:=s.1.2 <;> have b:=s.2.1.2 <;> dsimp [Adjacent] at * <;> omega

theorem trackedMinX {H : ℕ} {p q : Point} (w : tracked H (mkEdge p q)) : 1≤p.1 ∨ 1≤q.1 := by
  rcases w.2.2 with d|⟨_,d⟩
  · rcases mk_cases p q with eq|eq <;> rw [eq] at d <;> rcases d.2.2 with i|i <;> have h:=i.2.1 <;> dsimp at h <;> omega
  · rw [opp_mk] at d
    rcases mk_cases (p.1,q.2) (q.1,p.2) with eq|eq <;> rw [eq] at d <;> rcases d.2.2 with i|i <;> have h:=i.2.1 <;> dsimp at h <;> omega

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.DiamondPortal

theorem hereDomain {H : ℕ} {p : Point} (i : domain H p) : interior H (Shift.pull (origin H) p) := by
  have a:=i.1;have b:=i.2.2
  dsimp [interior,gate,wing,Shift.pull,openGate,rank,origin] at *;omega
theorem placedRecord {H t : ℕ} {p u : Point} :
    (p,u)∈(run (placedDiamond H) t).live ↔
      (Shift.pull (origin H) p,Shift.pull (origin H) u)∈(run (diamond ((H:ℤ)+2)) t).live := by
  rw [placedDiamond,Shift.runImage]
  change (p,u)∈Shift.edges _ (run _ t).live ↔ _
  rw [←Shift.edgeDown (origin H) (p,u),Shift.memEdges];rfl

theorem placedGate {H t : ℕ} (big : 4≤H) {p u} (l : (p,u)∈(run (placedDiamond H) t).live) : openGate H p := by
  have h:=diamondEmitGate big (placedRecord.mp l)
  dsimp [openGate,Shift.pull,origin] at h ⊢;omega

theorem placedOffers {H t : ℕ} {e} (off : e∈offers (placedDiamond H) (t+1) (run (placedDiamond H) t)) :
    ∃ p u q : Point, (p,u)∈(run (placedDiamond H) t).live ∧ (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q=e := by
  rcases Finset.mem_union.mp off with endogenous|nozzle
  · obtain ⟨⟨p,u⟩,l,add⟩:=Finset.mem_biUnion.mp endogenous
    obtain ⟨v,turn,whereAt⟩:=Finset.mem_image.mp add
    refine ⟨p,u,(p.1+v.1,p.2+v.2),l,?_,whereAt⟩;simpa using List.mem_toFinset.mp turn
  · simp [placedDiamond,Shift.script,diamond,Shift.edges] at nozzle

theorem placedOriginOld {H t : ℕ} {p u} (l : (p,u)∈(run (placedDiamond H) t).live) :
    p∈vertices (run (placedDiamond H) t).edges ∨ Shift.pull (origin H) p∈oldSites := by
  rcases tipOld _ t (placedRecord.mp l) with old|static
  · left;rw [placedDiamond,Shift.runImage];change p∈vertices (Shift.edges (origin H) (run _ t).edges)
    simpa using (Shift.occupied (origin H) _ _).mpr old
  · exact Or.inr static

theorem diamondArrival {H t : ℕ} (big : 4≤H) {e p} (inside : domain H p)
    (fresh : p∉vertices (run (placedDiamond H) t).edges)
    (add : e∈accepted (placedDiamond H) (t+1) (run (placedDiamond H) t)) (endpt : touches e p) : tracked H e := by
  obtain ⟨a,u,b,live,_,rfl⟩:=placedOffers (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
  have other : a≠p := by
    rintro rfl
    rcases placedOriginOld live with seen|stub
    · exact fresh seen
    · have allowed:=allowDiamond (by omega : 2≤H) (hereDomain inside)
      change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at allowed
      exact (of_decide_eq_true allowed).2.2.2.2 stub
  obtain rfl:b=p := by rcases mk_cases a b with s|s <;> rw [s] at endpt <;> dsimp [touches] at endpt <;> tauto
  have ga:=placedGate big live
  apply trackArrival inside endpt (canon_mk _ _)
  rcases mk_cases a b with l|l <;> rw [l]
  · exact ⟨ga,inside.1⟩
  · exact ⟨inside.1,ga⟩

theorem placedAccepts {H t : ℕ} {e} (f : e∈free (placedDiamond H) (t+1) (run (placedDiamond H) t)) :
    e∈accepted (placedDiamond H) (t+1) (run (placedDiamond H) t) := by
  obtain ⟨g,rfl⟩: ∃g,Shift.edge (origin H) g=e := ⟨_,Shift.edgeDown _ _⟩
  rw [placedDiamond,Shift.runImage,Shift.freeIff] at f
  rw [placedDiamond,Shift.runImage,Shift.acceptedIff]
  apply Finset.mem_filter.mpr;refine ⟨f,?_⟩
  rintro ⟨dia,opp⟩
  exact neverSimultaneous (Finset.mem_filter.mp f).1 dia (Finset.mem_filter.mp opp).1

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWingEntryFacts
end ObliqueWingEntryFacts
open ObliqueWingEntryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (fromRoom)

private theorem ObliqueWingEntryFacts.monotone (s : Script) {a b : ℕ} (h : a≤b) : (run s a).edges⊆(run s b).edges := by
  induction b,h using Nat.le_induction with
  | base=>exact fun _ x=>x
  | succ _ _ ih=>exact ih.trans Finset.subset_union_left

private theorem ObliqueWingEntryFacts.undo (H : ℕ) (p : Point) : fromRoom H (fromRoom H p)=p := by apply Prod.ext <;> dsimp [fromRoom] <;> omega

/-- A physical oblique tip on the outer lip can emit only at its own
column clock, since the advancing extremal Pascal bit already marked it. -/
theorem wingLipTime {H t : ℕ} (A : ℤ→Bool) (down : ∀ {x y:ℤ},x≤y→A y=true→A x=true)
    {p u : Point} (pos : 1≤p.1) (lip : onLip (fromRoom H p)) (vp : Visible A p)
    (time : t≤2*H) (live : (p,u)∈(run (limited H (obRear H) A) t).live) : p.1=(t:ℤ) := by
  let fam:=limitedFamily H (obRear H) A
  have causal:=((runInvariant fam t).active _ _ live).early
  have hi:=vp.1
  have early : p.1≤(t:ℤ) := by dsimp [within] at causal;omega
  have seen:=lipMarked (obRear H) A down (fun _ h=>staticRear h) (fromRoom H p) lip pos (by dsimp [fromRoom];omega) (by rwa [undo])
  rw [undo] at seen
  cases t with
  | zero=>omega
  | succ t=>
    by_contra fail
    obtain ⟨e,old,s⟩:=Finset.mem_biUnion.mp seen
    have le : (fromRoom H p).1.toNat≤t := by dsimp [fromRoom];omega
    exact (memArrivals.mp live).1 (Finset.mem_biUnion.mpr ⟨e,monotone _ le old,s⟩)
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.Room.Oblique (fromRoom)

theorem boundaryTurn {H n : ℕ} {p q u : Point} (lo : 2≤p.1) (lip : onLip (fromRoom H p))
    (wing : 0≤rank H q) (tm : p.1=n) (near : Adjacent p u)
    (head : p.1-u.1=1) (ev : n%2=0 → p.2-u.2=0) (odd : n%2=1 → p.2-u.2≠0)
    (turn : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) :
    ∃ r : ℕ,1≤r ∧ n=2*r+1 ∧ p=(2*(r:ℤ)+1,(H:ℤ)+1-r) ∧ q=(p.1,p.2-1) := by
  rw [head] at turn
  have dir : n%2=1 ∧ q.1=p.1 ∧ q.2=p.2-1 := by
    by_cases y : p.2-u.2=0
    · simp [branchDirs,y] at turn;dsimp [onLip,fromRoom,rank,Adjacent] at *;omega
    · simp [branchDirs,y] at turn;dsimp [onLip,fromRoom,rank,Adjacent] at *;omega
  let r:=n/2
  refine ⟨r,by dsimp [r];omega,by dsimp [r];omega,Prod.ext (by dsimp [r];omega) ?_,Prod.ext dir.2.1 dir.2.2⟩
  dsimp [r,onLip,fromRoom] at lip ⊢;omega

theorem giveBranch {z : State} {I : Point→Prop} {p q u : Point} (inn : I p) (lit : (p,u)∈z.live)
    (turn : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : fromInside I z (mkEdge p q) := by
  refine ⟨p,u,inn,lit,Finset.mem_image.mpr ⟨(q.1-p.1,q.2-p.2),List.mem_toFinset.mpr turn,?_⟩⟩
  congr 1;apply Prod.ext <;> dsimp <;> omega

theorem obNozzleOutside {H t : ℕ} {p q : Point} (up : p.1<p.2) (j : (p,q)∈obJets H (t+1)) :
    rank H p<0 ∧ rank H q<0 := by
  unfold obJets at j;split at j
  next clock =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at j
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,rank,Prod.swap] at * <;> omega
  next => simp at j

theorem obTurnAfterLip {H n : ℕ} (hp : 0<H) (A : ℤ→Bool)
    (down : ∀ {x y :ℤ},x≤y→A y=true→A x=true) {p q u : Point} (time : n≤2*H)
    (live : (p,u)∈(run (limited H (obRear H) A) n).live) (outer : rank H p<0)
    (upper : p.1<p.2) (can : A (p.1+p.2)=true) (lip : onLip (fromRoom H p)) (wing : 0≤rank H q)
    (turn : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) :
    ∃ r : ℕ,1≤r ∧ n=2*r+1 ∧ p=(2*(r:ℤ)+1,(H:ℤ)+1-r) ∧ q=(p.1,p.2-1) := by
  have inner:=nativeEnclosure hp A n p u live
  have lo : 2≤p.1 := by dsimp [obInside,rank] at inner outer;omega
  have clock:=wingLipTime A down (by omega) lip ⟨upper,can⟩ time live
  have real:=headed (limitedFamily H (obRear H) A) live clock upper
  exact boundaryTurn lo lip wing clock ((runInvariant (limitedFamily H (obRear H) A) n).active _ _ live).timed.1 real.1 real.2.1 real.2.2 turn

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
namespace ObliqueWingDiamondTurnFacts
end ObliqueWingDiamondTurnFacts
open ObliqueWingDiamondTurnFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.Room.Oblique (fromRoom)
open ToothpickGrowth.DiamondPortal

private theorem ObliqueWingDiamondTurnFacts.oriented {H t : ℕ} {p u} (lit : (p,u)∈(run (placedDiamond H) t).live) :
    AxialChamber.heading t (p.1-u.1) (p.2-u.2) := by
  have h:=(allDiamondTips _ t (placedRecord.mp lit)).2.1
  simpa [Shift.pull,sub_sub_sub_cancel_right] using h

theorem diamondMoveUnit {H t : ℕ} {p u q : Point} (lit : (p,u)∈(run (placedDiamond H) t).live)
    (turn : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) : Adjacent p q := by
  have nt:=AxialChamber.nextDirection (oriented lit) turn
  dsimp [AxialChamber.heading,Adjacent] at nt ⊢;omega

theorem placedBody {H t : ℕ} (big : 4≤H) {p u} (lit : (p,u)∈(run (placedDiamond H) t).live)
    (wing : 0≤rank H p) : domain H p := by
  have g:=placedGate big lit
  refine ⟨g,?_,wing⟩
  by_contra left
  have x : p.1=0 := by dsimp [openGate,rank] at g wing;omega
  have y : p.2=(H:ℤ)+1 := by dsimp [openGate,rank] at g wing;omega
  have ghost : Shift.pull (origin H) p=(-2,-1) := Prod.ext (by dsimp [origin,Shift.pull];omega) (by dsimp [origin,Shift.pull];omega)
  have orig:=placedRecord.mp lit;rw [ghost] at orig;exact diamondGhost _ _ _ orig

theorem diamondTurnAfterLip {H t : ℕ} (big : 4≤H) {p u q : Point}
    (lit : (p,u)∈(run (placedDiamond H) t).live) (lip : onLip (fromRoom H p)) (wing : 0≤rank H q)
    (track : tracked H (mkEdge p q)) (turn : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) :
    ∃ r : ℕ,1≤r ∧ t+2=2*r+1 ∧ p=(2*(r:ℤ)+1,(H:ℤ)+1-r) ∧ q=(p.1,p.2-1) := by
  have liveD:=placedRecord.mp lit
  have gt:=placedGate big lit
  have adj:=diamondMoveUnit lit turn
  have lo : 2≤p.1 := by
    by_contra tooFar
    have maxX:=trackedMinX track
    have stub : Shift.pull (origin H) p=(-2,0) ∨ Shift.pull (origin H) p=(-1,-1) := by
      by_cases p.1=0 <;> first | left;apply Prod.ext <;> dsimp [onLip,fromRoom,Shift.pull,origin,Adjacent] at * <;> omega |
        right;apply Prod.ext <;> dsimp [onLip,fromRoom,Shift.pull,origin,Adjacent] at * <;> omega
    cases t with
    | zero => change (_,_)∈diamondSeeds at liveD;simp [diamondSeeds] at liveD
              rcases liveD with ⟨l,_⟩|⟨l,_⟩ <;> rw [l] at stub <;> norm_num at stub
    | succ n => have old:=(diamondRecords liveD).2.2.2.2;rcases stub with eq|eq <;> rw [eq] at old <;> exact old (by decide)
  have tc:=diamondRimTime big liveD (by dsimp [origin,Shift.pull];omega)
    (by dsimp [onLip,fromRoom,Shift.pull,origin] at lip ⊢;omega) (by dsimp [openGate,Shift.pull,origin] at gt ⊢;omega)
  have clock : p.1=(t+2:ℕ) := by dsimp [origin,Shift.pull] at tc;omega
  have orient:=oriented lit
  have near : Adjacent p u := by dsimp [Adjacent,AxialChamber.heading] at orient ⊢;omega
  have head : p.1-u.1=1 ∧ ((t+2)%2=0 → p.2-u.2=0) := by
    cases t with
    | zero =>
      change (_,_)∈diamondSeeds at liveD;simp [diamondSeeds] at liveD
      rcases liveD with ⟨aa,bb⟩|⟨aa,bb⟩ <;> have x:=congrArg Prod.fst bb <;> have y:=congrArg Prod.snd bb <;>
        have z:=congrArg Prod.snd aa <;> dsimp [Shift.pull,origin] at * <;> omega
    | succ t =>
      have h:=eastArrival _ t liveD (by omega)
      dsimp [origin,Shift.pull] at h tc
      refine ⟨by omega,?_⟩
      intro ev;rw [if_pos (by omega : (t+1)%2=0)] at h;omega
  have odd : (t+2)%2=1 → p.2-u.2≠0 := by
    intro o
    have part:=orient.2.2.2.2;rw [if_neg (by omega : ¬t%2=0)] at part;exact part.2
  exact boundaryTurn lo lip wing clock near head.1 head.2 odd turn

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute
namespace ObliqueWingInitialFacts
end ObliqueWingInitialFacts
open ObliqueWingInitialFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.DiamondPortal

/-- Up to the first diamond snapshot, the empty native room has retained
only its two fixed boundary parts. The diamond is displaced two clocks. -/
theorem twoState {H : ℕ} (A : ℤ→Bool) : run (limited H (obRear H) A) 2 = initial (limited H (obRear H) A) := by
  simp [run,initial,advance,limited,withCuts,accepted,free,offers,arrivals,vertices,unoriented,obJets]

private theorem ObliqueWingInitialFacts.downDomain {H : ℕ} {p : Point} (ip : domain H p) : interior H (Shift.pull (origin H) p) := by
  have x:=ip.1;have y:=ip.2.2
  dsimp [interior,gate,wing,Shift.pull,origin,openGate,rank] at *;omega

private theorem ObliqueWingInitialFacts.doesNotTouch {H : ℕ} {e : Edge} (w : tracked H e)
    (never : ∀ p, touches e p → ¬domain H p) :
    isDiag e=true ∧ Direct (domain H) (openGate H) (oppDiag e) := by
  rcases w.2.2 with d|s
  · rcases d.2.2 with l|r
    · exact (never e.1 (Or.inl rfl) l).elim
    · exact (never e.2 (Or.inr rfl) r).elim
  · exact s

private theorem ObliqueWingInitialFacts.fromEnds {H : ℕ} {p q : Point} (direct : Direct (domain H) (openGate H) (mkEdge p q)) :
    domain H p ∨ domain H q := by
  rcases mk_cases p q with ord|ord <;> rw [ord] at direct
  · exact direct.2.2
  · exact direct.2.2.symm

private theorem ObliqueWingInitialFacts.farCorner {H : ℕ} (hi : 4≤H) (i : ℕ) (below : i<2*H)
    (swap : Bool) (a b : Point)
    (ends : if swap then a=(obLip H i).swap ∧ b=(obLip H (i+1)).swap
       else a=obLip H i ∧ b=obLip H (i+1))
    (dg : isDiag (mkEdge a b)=true)
    (pt : domain H (a.1,b.2) ∨ domain H (b.1,a.2)) :
    a=(0,(H:ℤ)) ∧ b=(1,(H:ℤ)+1) := by
  cases swap <;> dsimp at ends <;> obtain ⟨rfl,rfl⟩:=ends <;>
    rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at dg <;>
    dsimp [obLip,Prod.swap,domain,openGate,rank] at dg pt ⊢ <;> simp only [Prod.mk.injEq] <;> omega

theorem initialHistory {H : ℕ} (hp : 4≤H) {e : Edge} (w : tracked H e) :
    e∈obRear H∪obRoofs H ↔ e∈Shift.edges (origin H) oldCross := by
  have wallNo {p} (ip : domain H p) : p∉vertices (obRear H∪obRoofs H) := by
    have h:=parentInitiallyVacant (by omega : 2≤H) (downDomain ip)
    simpa [place,Shift.putPull] using h
  have dNo {p} (ip : domain H p) : p∉vertices (Shift.edges (origin H) oldCross) := by
    have h:=(diamondInitiallyVacant (downDomain ip)).1
    have idx:=Shift.occupied (origin H) oldCross (Shift.pull (origin H) p)
    rw [Shift.putPull] at idx
    exact fun old=>h (idx.mp old)
  have endSite {S : Finset Edge} {p} (here : e∈S) (ep : touches e p) : p∈vertices S := by
    apply Finset.mem_biUnion.mpr;refine ⟨e,here,?_⟩;rcases ep with eq|eq <;> simp [←eq]
  constructor
  · intro hit
    obtain ⟨dg,wat⟩:=doesNotTouch w (fun _ atP ip=>wallNo ip (endSite hit atP))
    rcases Finset.mem_union.mp hit with back|roof
    · obtain ⟨i,_,mem⟩:=Finset.mem_biUnion.mp back
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl <;> simp [diag_mk] at dg
    · obtain ⟨i,inRange,mem⟩:=Finset.mem_biUnion.mp roof
      have cap:=Finset.mem_range.mp inRange
      have select {a b : Point} (eq : mkEdge a b=e) (flip : Bool) (way :
          if flip then a=(obLip H i).swap ∧ b=(obLip H (i+1)).swap else a=obLip H i ∧ b=obLip H (i+1)) :
          e∈Shift.edges (origin H) oldCross := by
        rw [←eq,opp_mk] at wat
        obtain ⟨aa,bb⟩:=farCorner hp i cap flip a b way (eq ▸ dg) (fromEnds wat)
        have stored : mkEdge (-2,-2) (-1,-1)∈oldCross := by decide
        have hd:=(Shift.memEdges (origin H) _ oldCross).mpr stored
        rw [Shift.edgeMk] at hd
        convert hd using 1
        rw [←eq,aa,bb];congr 1 <;> apply Prod.ext <;> dsimp [origin,Shift.put] <;> omega
      rcases Finset.mem_insert.mp mem with h|h
      · exact select h.symm false ⟨rfl,rfl⟩
      · exact select (Finset.mem_singleton.mp h).symm true ⟨rfl,rfl⟩
  · intro hit
    obtain ⟨_,wat⟩:=doesNotTouch w (fun _ atP ip=>dNo ip (endSite hit atP))
    obtain ⟨f,old,rfl⟩:=Finset.mem_image.mp hit
    obtain ⟨z,zB,es⟩:=Finset.mem_biUnion.mp old
    simp only [Finset.mem_insert,Finset.mem_singleton] at es zB
    have common : mkEdge (obLip H 0) (obLip H 1)∈obRear H∪obRoofs H :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩)
    rcases zB with rfl|rfl <;> rcases es with rfl|rfl|rfl <;> rw [Shift.edgeMk,opp_mk] at wat <;>
      have pts:=fromEnds wat
    all_goals first | (exfalso;dsimp [domain,openGate,rank,Shift.put,origin] at pts;omega) |
      (rw [Shift.edgeMk];convert common using 1;congr 1 <;> apply Prod.ext <;> dsimp [origin,Shift.put,obLip] <;> omega)

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Acute.Range
namespace ObliqueWingRangeFacts
end ObliqueWingRangeFacts
open ObliqueWingRangeFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.DiamondPortal

/-- This inequality is equivalent to x ≤ H+2+floor((H+1)/3).
It is the largest emitting-source sum that can affect the acute wing. -/
def Covered (H : ℕ) (A : ℤ→Bool) : Prop := ∀ x : ℤ,3*(x-H-2)≤(H:ℤ)+1 → A x=true
theorem clippedCovered {H : ℕ} {c : ℤ} (wide : (H:ℤ)+7<3*(c-H)) :
    Covered H (fun x=>decide (x<c)) := by
  intro x bound;apply decide_eq_true;omega

theorem allowParent {H : ℕ} (hp : 2≤H) {A : ℤ→Bool} (enough : Covered H A)
    {p : Point} (inn : interior H p) : A ((place H p).1+(place H p).2)=true := by
  dsimp [interior,gate,wing] at inn
  apply enough;dsimp [place,Shift.put,origin];omega

private theorem ObliqueWingRangeFacts.extreme (s : ℕ) : pascal s (-(s:ℤ))≠0 := by
  have outside : ∀ n : ℕ, ∀ i : ℤ, i< -(n:ℤ) → pascal n i=0 := by
    intro n;induction n with
    | zero=>intro i h;change (if i=0 then (1:ZMod 2) else 0)=0;exact if_neg (by omega)
    | succ n ih=>intro i h;change pascal n (i-1)+pascal n (i+1)=0;rw [ih _ (by omega),ih _ (by omega),add_zero]
  induction s with
  | zero=>decide
  | succ s ih=>
    change pascal s (-((s+1:ℕ):ℤ)-1)+pascal s (-((s+1:ℕ):ℤ)+1)≠0
    rw [outside _ _ (by omega),zero_add,show -((s+1:ℕ):ℤ)+1= -(s:ℤ) by omega];exact ih

/-- The same outer staircase diagonal occurs in both physical histories,
with their clocks displaced by two. It may cross the far mask at its
endpoint. Only its lower-column emitter is required to be admitted. -/
theorem bothRims {H : ℕ} (large : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A) {p q : Point}
    (on : rank H p= -2) (dest : q=(p.1+1,p.2-1)) (left : 2≤p.1) (vis : p.1<p.2) :
    ∃ t : ℕ, mkEdge p q∈(run (limited H (obRear H) A) (t+2)).edges ∧
      mkEdge p q∈(run (placedDiamond H) t).edges := by
  let r:=(p.1/2).toNat
  have ic : (r:ℤ)=p.1/2 := Int.toNat_of_nonneg (by omega)
  have xx : p.1=2*(r:ℤ) := by dsimp [rank] at on;omega
  have yy : p.2=(H:ℤ)+2-r := by dsimp [rank] at on;omega
  have pos : 1≤r := by omega
  have clock : 2*r+1≤2*H := by omega
  let j:=2*r-2
  have jt : (j:ℤ)=2*(r:ℤ)-2 := by dsimp [j];omega
  have pk : p=(2*(r:ℤ),(H:ℤ)+2-r) := Prod.ext xx yy
  have qk : q=(2*(r:ℤ)+1,(H:ℤ)+2-r-1) := by rw [dest,xx,yy]
  have whole:=bothDiagonals (obRear H) A down (fun _ h=>staticRear h) pos clock (p.2) (p.2-1)
    (by omega) (Or.inl rfl) (enough _ (by omega))
    (by rw [show p.2-(H:ℤ)-1= -((r-1:ℕ):ℤ) by omega];exact extreme _)
  have dye:=eastDiagonals (d:=(H:ℤ)+2) (t:=j) (y:= -(r:ℤ)) (Y:= -(r:ℤ)-1) (by omega)
    (by dsimp [j];omega) (by rw [abs_neg,abs_of_nonneg (by positivity : 0≤(r:ℤ))];omega)
    (by rw [show (j+1)/2+1=r by dsimp [j];omega];exact extreme _) (Or.inl rfl)
  refine ⟨j+1,?_,?_⟩
  · rw [show j+1+2=2*r+1 by dsimp [j];omega,dest,xx]
    have idP : (2*(r:ℤ),p.2)=p := Prod.ext xx.symm rfl
    have neat : mkEdge (2*(r:ℤ),p.2) (2*(r:ℤ)+1,p.2-1)∈(run (limited H (obRear H) A) (2*r+1)).edges := by simpa using whole
    rwa [idP] at neat
  · rw [placedDiamond,Shift.runImage];change mkEdge p q∈Shift.edges (origin H) (run (diamond ((H:ℤ)+2)) (j+1)).edges
    have aa : p=Shift.put (origin H) ((j:ℤ),-(r:ℤ)) := Prod.ext (by dsimp [Shift.put,origin];omega) (by dsimp [Shift.put,origin];omega)
    have bb : q=Shift.put (origin H) ((j:ℤ)+1,-(r:ℤ)-1) := by rw [qk];apply Prod.ext <;> dsimp [Shift.put,origin] <;> omega
    rw [aa,bb,←Shift.edgeMk,Shift.memEdges];exact Finset.mem_union_right _ dye

/-- Each permitted common vertical input is a real proposal on both
sides of the translation. Its destination need not itself be admitted. -/
theorem pairedPorts {H r : ℕ} (size : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A)
    (pos : 1≤r) (perm : 3*r<H) :
    let n:=2*r-1
    let p : Point:=(2*(r:ℤ)+1,(H:ℤ)+1-r)
    let q : Point:=(p.1,p.2-1)
    mkEdge p q∈offers (limited H (obRear H) A) (n+2+1) (run (limited H (obRear H) A) (n+2)) ∧
      mkEdge p q∈offers (placedDiamond H) (n+1) (run (placedDiamond H) n) := by
  let n:=2*r-1
  let p:Point:=(2*(r:ℤ)+1,(H:ℤ)+1-r)
  let q:Point:=(p.1,p.2-1)
  let u:Point:=(2*(r:ℤ),p.2+1)
  have ct : n+2=2*r+1 := by dsimp [n];omega
  have clock : 2*r+1≤2*H := by omega
  have active : (p,u)∈(run (limited H (obRear H) A) (2*r+1)).live := by
    simpa [p,u] using exteriorRecord (obRear H) A down (fun _ w=>staticRear w) pos clock perm (enough _ (by omega))
  constructor
  · change mkEdge p q∈offers _ (n+2+1) (run _ (n+2));rw [ct]
    apply Finset.mem_union_left;apply Finset.mem_biUnion.mpr;refine ⟨(p,u),active,?_⟩
    apply Finset.mem_image.mpr;refine ⟨(0,-1),List.mem_toFinset.mpr ?_,?_⟩
    · have x : p.1-u.1=1 := by dsimp [p,u];omega
      have y : p.2-u.2= -1 := by dsimp [p,u];omega
      simp [branchDirs,x,y]
    · congr 1
  · let s:=r-1
    let a:Point:=(2*(s:ℤ)+1,-(s:ℤ)-2)
    let b:Point:=(a.1,a.2-1)
    have switch : n=2*s+1 := by dsimp [n,s];omega
    have real:= (lowerRimTurns ((H:ℤ)+2) (by omega) s (by dsimp [s];omega)).2
    have off : mkEdge a b∈offers (diamond ((H:ℤ)+2)) (n+1) (run (diamond ((H:ℤ)+2)) n) := by
      rw [switch];exact Mirror.acceptedOffer real
    have ep : p=Shift.put (origin H) a := by apply Prod.ext <;> dsimp [p,a,origin,Shift.put,s] <;> omega
    have eq : q=Shift.put (origin H) b := by apply Prod.ext <;> dsimp [p,q,a,b,origin,Shift.put,s] <;> omega
    change mkEdge p q∈offers (placedDiamond H) (n+1) (run (placedDiamond H) n)
    rw [ep,eq,←Shift.edgeMk,placedDiamond,Shift.runImage,Shift.offersIff];exact off

private theorem ObliqueWingRangeFacts.touchesEnds {H : ℕ} {p q : Point} (d : Direct (domain H) (openGate H) (mkEdge p q)) :
   openGate H p ∧ openGate H q ∧ (domain H p ∨ domain H q) := by
  rcases mk_cases p q with eq|eq <;> rw [eq] at d
  · exact d
  · exact ⟨d.2.1,d.1,d.2.2.symm⟩

theorem trackedRimBorn {H : ℕ} (size : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A)
    {e} (w : tracked H e) (rim : rimLink H (oppDiag e)) :
    ∃ t : ℕ, oppDiag e∈(run (limited H (obRear H) A) (t+2)).edges ∧
      oppDiag e∈(run (placedDiamond H) t).edges := by
  obtain ⟨a,b,rimEq,rnk,dest⟩:=rim
  have physical : e=mkEdge (a.1,b.2) (b.1,a.2) := by
    calc e = oppDiag (oppDiag e) := by rw [←w.1];rw [opp_mk,opp_mk]
         _ = _ := by rw [rimEq,opp_mk]
  have direct:=(w.2.2.resolve_right (by
    rintro ⟨_,d⟩
    rcases d.2.2 with l|r
    · exact not_lt_of_ge l.2.2 (rimOff ⟨a,b,rimEq,rnk,dest⟩ (Or.inl rfl))
    · exact not_lt_of_ge r.2.2 (rimOff ⟨a,b,rimEq,rnk,dest⟩ (Or.inr rfl))))
  rw [physical] at direct
  obtain ⟨lo,hi,pts⟩:=touchesEnds direct
  have enoughX : 2≤a.1 := by
    rw [dest] at pts;dsimp [rank,domain,openGate] at rnk pts;omega
  have isUpper : a.1<a.2 := by rw [dest] at lo;dsimp [openGate] at lo;omega
  rw [rimEq];exact bothRims size A down enough rnk dest enoughX isUpper

/-- A genuine caller on either side of the correspondence cannot cross a
future common lower-rim edge. This also excludes coincident candidates. -/
theorem noStaticShadow {H : ℕ} (size : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A)
    {t e} (w : tracked H e) (dg : isDiag e=true)
    (added : e∈accepted (limited H (obRear H) A) (t+1) (run (limited H (obRear H) A) t) ∨
      e∈accepted (placedDiamond H) (t+1) (run (placedDiamond H) t)) : tracked H (oppDiag e) := by
  rcases trackShadow w dg with track|rim
  · exact track
  obtain ⟨n,a,b⟩:=trackedRimBorn size A down enough w rim
  have can:=w.1
  have dg' : isDiag (mkEdge e.1 e.2)=true := by rwa [can]
  rcases added with yes|yes
  · have deny:=noFuture (k:=n+2) (show mkEdge e.1 e.2∈accepted (limited H (obRear H) A) _ _ by rwa [can]) dg'
    exact (deny (by rwa [can])).elim
  · have deny:=noFuture (k:=n) (show mkEdge e.1 e.2∈accepted (placedDiamond H) _ _ by rwa [can]) dg'
    exact (deny (by rwa [can])).elim

/-- Crossing from the far side of the staircase without using a lip
point gives exactly an edge whose shadow is that staircase. -/
theorem forcedLip {H t : ℕ} (size : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A)
    {p q : Point} (w : tracked H (mkEdge p q)) (adj : Adjacent p q)
    (out : rank H p<0) (inside : 0≤rank H q)
    (added : mkEdge p q∈accepted (limited H (obRear H) A) (t+1) (run (limited H (obRear H) A) t) ∨
      mkEdge p q∈accepted (placedDiamond H) (t+1) (run (placedDiamond H) t)) :
    onLip (ToothpickGrowth.Room.Oblique.fromRoom H p) := by
  rcases cutShape out inside adj with lip|⟨_,ends,rim⟩
  · exact lip
  have dg : isDiag (mkEdge p q)=true := by rw [ends];simp [diag_mk];omega
  exact ((noStaticShadow size A down enough w dg added).2.1 rim).elim

theorem allowBoth {H : ℕ} (hp : 4≤H) (A : ℤ→Bool) (enough : Covered H A) {p}
    (inn : domain H p) : (limited H (obRear H) A).allowed p=(placedDiamond H).allowed p := by
  have i:=hereDomain inn
  have left:=allowParent (by omega : 2≤H) enough i
  have right:=allowDiamond (by omega : 2≤H) i
  unfold place at left;rw [Shift.putPull] at left
  exact left.trans right.symm

private theorem ObliqueWingRangeFacts.nativeEntry {H t : ℕ} (big : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A)
    (clock : t+2≤2*H) {e} (watch : tracked H e)
    (add : e∈accepted (limited H (obRear H) A) (t+2+1) (run (limited H (obRear H) A) (t+2))) :
    e∈offers (placedDiamond H) (t+1) (run (placedDiamond H) t) ∨
      fromInside (domain H) (run (limited H (obRear H) A) (t+2)) e := by
  let R:=obRear H
  let fam:=limitedFamily H R A
  obtain ⟨p,q,rfl,_,can,orig⟩:=actualOrigin R A add
  obtain ⟨a,b,eq,_,_,phase,_⟩:=acceptedSource fam (runInvariant fam (t+2)) add
  have nearby : Adjacent p q := by rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    have z:=phase.1 <;> dsimp [Adjacent] at z ⊢ <;> omega
  have covered:=trackTouches nearby watch
  have sum:=obEmitSum (by omega : 0<H) A orig
  have off : p.1≠p.2 := by
    rcases orig with jet|⟨v,l,_⟩
    · unfold obJets at jet;split at jet
      next clock =>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
        rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,Prod.swap] <;> omega
      next => simp at jet
    · exact (mirrorData (H:=H) R A (Mirror.canonicalRear H) (t+2)).2 _ _ l
  have higher:=emittingUpper nearby off watch
  rcases orig with noz|⟨u,lit,turn⟩
  · have no:=obNozzleOutside higher noz;omega
  · by_cases body : 0≤rank H p
    · right
      have enclosure:=nativeEnclosure (by omega : 0<H) A _ _ _ lit
      have x : 1≤p.1 := by dsimp [obInside] at enclosure;omega
      exact giveBranch ⟨⟨sum,higher⟩,x,body⟩ lit turn
    · left
      have ins:=covered.resolve_left body
      have lip:=forcedLip big A down enough watch nearby (by omega) ins (Or.inl add)
      obtain ⟨r,pos,tm,atP,atQ⟩:=obTurnAfterLip (by omega : 0<H) A down clock lit (by omega) higher can lip ins turn
      have gate : 3*r<H := by rw [atP] at higher;dsimp at higher;omega
      have ticks : 2*r-1=t := by omega
      have supply:=(pairedPorts big A down enough pos gate).2
      dsimp only at supply;rw [ticks] at supply
      rw [atQ,atP];exact supply

private theorem ObliqueWingRangeFacts.diamondEntry {H t : ℕ} (big : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A)
    {e} (watch : tracked H e) (add : e∈accepted (placedDiamond H) (t+1) (run (placedDiamond H) t)) :
    e∈offers (limited H (obRear H) A) (t+2+1) (run (limited H (obRear H) A) (t+2)) ∨
      fromInside (domain H) (run (placedDiamond H) t) e := by
  obtain ⟨p,u,q,live,turn,rfl⟩:=placedOffers (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
  have adj:=diamondMoveUnit live turn
  have either:=trackTouches adj watch
  by_cases body : 0≤rank H p
  · exact Or.inr (giveBranch (placedBody big live body) live turn)
  left
  have inside:=either.resolve_left body
  have lip:=forcedLip big A down enough watch adj (by omega) inside (Or.inr add)
  obtain ⟨r,pos,tm,atP,atQ⟩:=diamondTurnAfterLip big live lip inside watch turn
  have g:=(placedGate big live).2
  have gate : 3*r<H := by rw [atP] at g;dsimp at g;omega
  have ticks : 2*r-1=t := by omega
  have supply:=(pairedPorts big A down enough pos gate).1
  dsimp only at supply;rw [ticks] at supply
  rw [atQ,atP];exact supply

private theorem ObliqueWingRangeFacts.starting {H : ℕ} (big : 4≤H) (A : ℤ→Bool) :
    Fits (domain H) (tracked H) (run (limited H (obRear H) A) 2) (run (placedDiamond H) 0) := by
  rw [twoState]
  constructor
  · intro e track;exact initialHistory big track
  · intro p inn
    have dp:=hereDomain inn
    have none:=parentInitiallyVacant (by omega : 2≤H) dp
    dsimp only [place] at none;rw [Shift.putPull] at none
    have vv:=(Shift.occupied (origin H) oldCross (Shift.pull (origin H) p))
    rw [Shift.putPull] at vv
    exact ⟨fun ed=>(none ed).elim,fun ed=>((diamondInitiallyVacant dp).1 (vv.mp ed)).elim⟩
  · intro p u inn
    have d:=hereDomain inn
    have nf:=(diamondInitiallyVacant d).2 (Shift.pull (origin H) u)
    change (p,u)∈(∅ : Finset (Point×Point)) ↔ (p,u)∈Shift.edges (origin H) diamondSeeds
    refine ⟨fun h=>False.elim (Finset.notMem_empty _ h),?_⟩
    intro h
    obtain ⟨a,sa,eq⟩:=Finset.mem_image.mp h
    have val:=congrArg (Shift.down (origin H)) eq
    rw [Shift.downEdge] at val
    rw [val] at sa
    exact (nf sa).elim

/-- The full acute exterior of the ordinary (possibly capped) oblique
room is the lower exterior of the two-seed diamond, with two clocks and
a translation separating the initial snapshots. -/
theorem physicalDiamond {H : ℕ} (big : 4≤H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) (enough : Covered H A)
    (t : ℕ) (endT : t+2≤2*H) : Fits (domain H) (tracked H)
      (run (limited H (obRear H) A) (t+2)) (run (placedDiamond H) t) := by
  induction t with
  | zero =>exact starting big A
  | succ t ih=>
    change Fits _ _ (advance _ (t+2+1) (run _ (t+2))) (advance _ (t+1) (run _ t))
    apply coupledStep (ih (by omega))
    constructor
    · intro p i;exact allowBoth big A enough i
    · intros;rfl
    · intro e _ f;apply (acceptance (limitedFamily H (obRear H) A)).mpr;exact Finset.mem_filter.mp f
    · intro e _ f;exact placedAccepts f
    · intro e watch add;exact nativeEntry big A down enough (by omega) watch add
    · intro e watch add;exact diamondEntry big A down enough watch add
    · intro e watch add dg;exact Or.inl (noStaticShadow big A down enough watch dg (Or.inl add))
    · intro e watch add dg;exact Or.inl (noStaticShadow big A down enough watch dg (Or.inr add))
    · intro p e ip old add atP;exact nativeArrival (by omega) A ip old add atP
    · intro p e ip old add atP;exact diamondArrival big ip old add atP

end ToothpickGrowth.Room.Frozen.Oblique.Acute.Range
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace MaskedReflectFacts
end MaskedReflectFacts
open MaskedReflectFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem MaskedReflectFacts.reflectedJet (h t : ℕ) (p q : Point) (yes : (p,q)∈axialJets h t) :
    (point h p,point h q)∈axialJets h t := by
  unfold axialJets at yes ⊢
  split at yes
  · rename_i on;rw [if_pos on]
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at yes ⊢
    rcases yes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right;constructor <;> apply Prod.ext <;> dsimp [point] <;> omega
    · left;constructor <;> apply Prod.ext <;> dsimp [point] <;> omega
  · simp at yes

theorem reflectedMask (h t : ℕ) (A B : Point→Bool)
    (mirror : ∀p,A (point h p)=B p) :
    RelLive h (run (withCuts (axial h).walls (axialJets h) A) t).live
      (run (withCuts (axial h).walls (axialJets h) B) t).live := by
  apply (crossRun h (withCuts (axial h).walls (axialJets h) A) (withCuts (axial h).walls (axialJets h) B) (standardSym h (rearSym h)).walls _ (by intro p u;simp [withCuts]) mirror (by intro e;rfl) t).2
  intro n e
  constructor
  · intro hits
    obtain ⟨⟨p,q⟩,pair,eq⟩:=Finset.mem_image.mp hits
    obtain ⟨j,a⟩:=Finset.mem_filter.mp pair
    apply Finset.mem_image.mpr
    refine ⟨(point h p,point h q),Finset.mem_filter.mpr ⟨reflectedJet h n p q j,?_⟩,?_⟩
    · simpa only [←mirror,point2] using a
    · change mkEdge (point h p) (point h q)=e
      change mkEdge p q=refl h e at eq
      rw [←reflMk,eq];simp
  · intro hits
    obtain ⟨⟨p,q⟩,pair,eq⟩:=Finset.mem_image.mp hits
    obtain ⟨j,b⟩:=Finset.mem_filter.mp pair
    apply Finset.mem_image.mpr
    refine ⟨(point h p,point h q),Finset.mem_filter.mpr ⟨reflectedJet h n p q j,?_⟩,?_⟩
    · change A (point h p)=true;rwa [mirror]
    · change mkEdge (point h p) (point h q)=refl h e
      change mkEdge p q=e at eq
      all_goals rw [←reflMk,eq]

theorem reflectedCutEmpty (h t : ℕ) (C : ℤ)
    (empty : (run (withCuts (axial h).walls (axialJets h) (fun p=>decide (p.1+p.2<C))) t).live=∅) :
    (run (withCuts (axial h).walls (axialJets h) (fun p=>decide (p.1+2*(h:ℤ)-p.2<C))) t).live=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ m
  have r:=(reflectedMask h t (fun p=>decide (p.1+p.2<C)) (fun p=>decide (p.1+2*(h:ℤ)-p.2<C))
    (by intro p;change decide (p.1+(2*(h:ℤ)-p.2)<C)=_;rw [←add_sub_assoc]) p u).mpr m
  rw [empty] at r;simp at r

end ToothpickGrowth.Room.Frozen.Horizontal
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace DiamondExteriorOnlyFacts
end DiamondExteriorOnlyFacts
open DiamondExteriorOnlyFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary ToothpickGrowth.DiamondPortal

private theorem DiamondExteriorOnlyFacts.eastCone (h : East.Chamber) (p : Point) (inner : sideInside (2*h.seed.H) p) :
    -4<(h.place p).1+2*(h.place p).2 ∧ -4<(h.place p).1-2*(h.place p).2 := by
  dsimp [East.Chamber.place,ToothpickGrowth.DiamondPortal.axialChart,Seed.r,Seed.y]
  dsimp [sideInside] at inner;omega

theorem exteriorOnHull (d : ℤ) (wide : 4≤d) (t : ℕ) (upperDone : UpperClosed d t)
    (z prev : Point) (wing : z.1+2*z.2≤ -4) (tip : (z,prev)∈(run (diamond d) t).live) : onHull t z := by
  by_contra behind
  obtain ⟨s,_,p,u,q,source,upper,first,delay,move,tail⟩:=firstDeparture tip behind
  have rising {P U Q Z V : Point} (old : (P,U)∈(run (diamond d) s).live)
      (atEast : P.1=s) (odd : s%2=1) (up : Q=(P.1,P.2+1))
      (choose : (Q.1-P.1,Q.2-P.2)∈branchDirs (P.1-U.1,P.2-U.2))
      (born : (Q,P)∈(run (diamond d) (s+1)).live) (lag : ¬onHull (s+1) Q)
      (chain : Descends d (s+1) Q t Z) (hot : (Z,V)∈(run (diamond d) t).live)
      (outside : Z.1+2*Z.2≤ -4 ∨ Z.1-2*Z.2≤ -4) : False := by
    obtain ⟨h,tau,clk,age,localTip⟩:=East.risingChamber d wide s t P U Q Z V old atEast odd up choose born lag chain hot
    have inner:=(Oblique.capturedAxial h.seed.H (by have:=h.size;omega) (h.keep d) tau _ _ localTip).1
    have inh:=eastCone h (h.localPoint Z) inner
    rw [East.Chamber.placeLocal] at inh;omega
  rcases departureType source upper move delay with ⟨e,odd,x,down|up⟩|⟨uFace,ev,turn⟩|⟨lFace,ev,turn⟩
  · apply rising (((diamondReflection _ _).2 _ _).mpr source) e odd _ (reflectMove move)
      (((diamondReflection _ _).2 _ _).mpr first) (fun hit=>delay (reflectHull.mp hit)) (reflectHistory tail)
      (((diamondReflection _ _).2 _ _).mpr tip) (by dsimp [Horizontal.point];omega)
    apply Prod.ext; exact x; dsimp [Horizontal.point]; omega
  · exact rising source e odd (Prod.ext x up) move first delay tail tip (Or.inl wing)
  · exact upperDone s p u q z prev source uFace ev turn first delay tail tip
  · let f:=Horizontal.point 0
    have roof : onUpper s (f p) := by dsimp [onUpper,f,Horizontal.point]; omega
    have reflected : f q=((f p).1+1,(f p).2-1) ∨ f q=((f p).1-1,(f p).2+1) := by
      rcases turn with rfl|rfl
      · left; apply Prod.ext <;> dsimp [f,Horizontal.point] <;> omega
      · right; apply Prod.ext <;> dsimp [f,Horizontal.point] <;> omega
    exact upperDone s (f p) (f u) (f q) (f z) (f prev) (((diamondReflection _ _).2 _ _).mpr source)
      roof ev reflected (((diamondReflection _ _).2 _ _).mpr first) (fun hit=>delay (reflectHull.mp hit))
      (reflectHistory tail) (((diamondReflection _ _).2 _ _).mpr tip)

private theorem DiamondExteriorOnlyFacts.noFurtherHull {d : ℤ} {n : ℕ}
    (done : ∀ p u,(p,u)∈(run (diamond d) n).live → ¬onHull n p) (t : ℕ) (late : n≤t)
    (p u : Point) (hot : (p,u)∈(run (diamond d) t).live) : ¬onHull t p := by
  induction t,late using Nat.le_induction generalizing p u with
  | base=>exact done _ _ hot
  | succ t _ ih=>
    obtain ⟨v,old,_⟩:=diamondParent d t hot
    intro front
    apply ih _ _ old
    rcases front with east|top|bottom
    · exact Or.inl (eastArrival d t hot (by omega)).1
    · exact Or.inr (Or.inl (by by_contra miss;exact belowAfter (show ¬onUpper t u from miss) hot top))
    · have refl:=((diamondReflection d (t+1)).2 p u).mpr hot
      have now : onUpper (t+1) (Horizontal.point 0 p) := by dsimp [onUpper,Horizontal.point];omega
      have prior : onUpper t (Horizontal.point 0 u) := by by_contra miss;exact belowAfter miss refl now
      exact Or.inr (Or.inr (by dsimp [onUpper,Horizontal.point] at prior;omega))

/-- The oblique exterior never meets an eastern diamond chamber. Its
retirement uses only the smaller signed oblique rooms. -/
theorem signedExterior (k t : ℕ) (big : 4≤(2:ℕ)^k) (delta : ℤ) (offset : delta=0 ∨ delta=2)
    (older : Subrooms (2^k) delta) (late : 2^k-2≤t) (q v : Point) (wing : q.1+2*q.2≤ -4) :
    (q,v)∉(run (diamond ((2:ℤ)^k+delta)) t).live := by
  intro hot
  have cg : ((2^k:ℕ):ℤ)=(2:ℤ)^k := by simp
  have wide : 4≤(2:ℤ)^k+delta := by omega
  apply noFurtherHull (facesGone k big delta offset) _ late _ _ hot
  apply exteriorOnHull _ wide t _ _ _ wing hot
  intro s p u q z prev src face even turn first delay chain tip
  have bad:=upperSectorDone k delta offset wide older s t p u q z prev src face even turn first delay chain tip
  omega

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber ToothpickGrowth.DiamondPortal
/-- The full and longitudinally clipped off-dyadic oblique rooms at
the same dyadic base. Every signed hole of a larger diamond invokes
precisely one of these three alternatives. -/
structure OffRooms (k : ℕ) : Prop where
  full : (run (oblique (2^k-2)) (2*(2^k-2))).live=∅
  cut (delta : ℤ) (off : delta=0 ∨ delta=2) :
    (run (obliqueCut (2^k-2) (obRear (2^k-2)) (2*((2^k-2:ℕ):ℤ)+2+delta)) (2*(2^k-2))).live=∅

theorem signedChildren {k : ℕ} {delta : ℤ} (off : delta=0 ∨ delta=2)
    (previous : ∀ j<k,4≤(2:ℕ)^j → OffRooms j) : Subrooms (2^k) delta := by
  have child {j : ℕ} (size : 2≤(2:ℕ)^j) (small : 4*2^j≤2^k) :
      OffRooms (j+1) := by
    have grow : (2:ℕ)^(j+1)=2*2^j := by rw [pow_succ']
    apply previous
    · apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp;omega
    · omega
  constructor
  · intro j w big width sm
    rw [noCrop,width,←pow_succ'];exact (child big sm).full
  · intro j w big width sm
    change (run (obliqueCut w (obRear w) _) (2*w)).live=∅
    rw [width,←pow_succ'];exact (child big sm).cut delta off

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section

namespace ToothpickGrowth.DiamondPortal.East.Alignment
namespace EastSharperFacts
end EastSharperFacts
open EastSharperFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

private theorem EastSharperFacts.grid (s : Seed) : 2*s.H∣s.U ∧ 2*s.H∣s.V := by
  constructor
  · refine ⟨s.u,?_⟩; dsimp [Seed.H,Seed.U]; rw [pow_succ]; ring
  · refine ⟨s.v,?_⟩; dsimp [Seed.H,Seed.V]; rw [pow_succ]; ring

private theorem EastSharperFacts.quietFrom (h n t : ℕ) (P : Point→Bool) (stop : 2*h≤n) (later : n≤t)
    (empty : (run (room h P) n).live=∅) : (run (room h P) t).live=∅ := by
  apply noReturnOfNoJets empty _ t later
  intro j hj
  have out : ¬(4≤j ∧ j≤2*h ∧ j%2=0) := by omega
  simp [room,withCuts,axialJets,out,unoriented]

structure Subrooms (L : ℕ) (delta : ℤ) : Prop where
  full (j : ℕ) (hp : 2≤2^j) (small : 4*2^j≤L) : (run (Frozen.axial (2^j)) (2*2^j)).live=∅
  upper (j : ℕ) (hp : 2≤2^j) (small : 8*2^j≤L) :
    (run (room (2^j) (upperMask ((2^j:ℤ)+2+delta))) (2*2^j+bonus delta)).live=∅
  lower (j : ℕ) (hp : 2≤2^j) (small : 8*2^j≤L) :
    (run (room (2^j) (lowerMask (2^j) ((2^j:ℤ)+2+delta))) (2*2^j+bonus delta)).live=∅

private theorem EastSharperFacts.properDeadline {L U V H : ℤ} (hp : 0<H) (gU : 2*H∣U) (gV : 2*H∣V)
    (nn : 0≤V) (proper : cap L U V H=H+2) (other : 3*H+2≤cap L V U H) : baseX U V H+2*H≤L-4 ∧ 8*H≤L := by
  have sep : V < U := by unfold cap at *; omega
  obtain ⟨u,gu⟩:=gU; obtain ⟨v,gv⟩:=gV
  have pos : 0<2*H := by omega
  have order : v<u := by
    by_contra! bad
    have le:=mul_le_mul_of_nonneg_left bad pos.le
    rw [gu,gv] at sep; omega
  have step:=mul_le_mul_of_nonneg_left (by omega : v+1≤u) pos.le
  rw [mul_add,mul_one] at step; unfold baseX cap at *; omega

private theorem EastSharperFacts.offsetCap (L o I J H : ℤ) : cap (L+o) I J H=cap L I J H+o := by dsimp [cap]; ring

theorem boundedDeath (h : Chamber) (n : ℕ) (delta : ℤ) (off : delta=0 ∨ delta=2)
    (all : Subrooms (2^n) delta) (tau : ℕ) (late : (2^n:ℤ)-4+(bonus delta:ℤ) ≤ (h.start:ℤ)+tau) :
    (run (h.child ((2^n:ℤ)+delta)) tau).live=∅ := by
  let L:ℤ:=2^n
  let d:=L+delta
  have sz : 2 ≤ h.seed.H:=h.size
  have pos : (0:ℤ)<h.seed.H := by omega
  have time : (h.start:ℤ)=baseX h.seed.U h.seed.V h.seed.H := by rw [properTime]; dsimp [baseX,Seed.r]
  have Lnat : (((2:ℕ)^n):ℤ)=L := by simp [L]
  have shape : h.seed.H=(2:ℕ)^h.seed.h := rfl
  have shp : (((2:ℕ)^h.seed.h):ℤ)=(2:ℤ)^h.seed.h := by simp
  have a:=offsetCap L delta h.seed.U h.seed.V h.seed.H
  have b:=offsetCap L delta h.seed.V h.seed.U h.seed.H
  change cap d h.seed.U h.seed.V h.seed.H=_ at a; change cap d h.seed.V h.seed.U h.seed.H=_ at b
  change (run (h.child d) tau).live=∅
  change L-4+(bonus delta:ℤ) ≤ (h.start:ℤ)+tau at late
  by_cases valid : 2*h.seed.H ≤ 2^n
  · have gd:=grid h.seed
    have grade : h.seed.h+1≤n := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (show 2^(h.seed.h+1)≤2^n by simpa [pow_succ',Seed.H] using valid)
    have dv : 2*h.seed.H∣2^n := by change 2*2^h.seed.h∣2^n; rw [←pow_succ']; exact pow_dvd_pow _ grade
    have gz : (2:ℤ)*h.seed.H∣L := by dsimp [L]; exact_mod_cast dv
    have gu : (2:ℤ)*h.seed.H∣h.seed.U := by exact_mod_cast gd.1
    have gv : (2:ℤ)*h.seed.H∣h.seed.V := by exact_mod_cast gd.2
    have small (full : 3*(h.seed.H:ℤ)+2≤cap L h.seed.U h.seed.V h.seed.H ∨ 3*(h.seed.H:ℤ)+2≤cap L h.seed.V h.seed.U h.seed.H) : 4*h.seed.H ≤ 2^n := by
      dsimp [cap,L] at full; exact_mod_cast (show (4:ℤ)*h.seed.H≤2^n by omega)
    have cutA:=cutTypes pos gz gu gv
    have cutB:=cutTypes pos gz gv gu
    rcases cutA with no|one|many
    · apply noIntake; exact Or.inl (by omega)
    · rcases cutB with no|two|far
      · apply noIntake; exact Or.inr (Or.inl (by omega))
      · apply noIntake; exact Or.inr (Or.inr ⟨by omega,by omega⟩)
      · have budget:=properDeadline pos gu gv (by positivity) one far
        have allowed:=all.upper h.seed.h sz (by change 8*h.seed.H ≤ 2^n; omega)
        have same : (h.seed.H:ℤ)=(2^h.seed.h:ℤ) := by simp [Seed.H]
        rw [lowerFull h d ((2^h.seed.h:ℤ)+2+delta) (by omega) (by omega)]
        apply quietFrom _ _ _ _ (by omega) (by omega) allowed
    · rcases cutB with no|one|far
      · apply noIntake; exact Or.inr (Or.inl (by omega))
      · have budget:=properDeadline pos gv gu (by positivity) one many
        have swap : baseX h.seed.V h.seed.U h.seed.H=baseX h.seed.U h.seed.V h.seed.H := by dsimp [baseX]; ring
        have allowed:=all.lower h.seed.h sz (by change 8*h.seed.H ≤ 2^n; omega)
        have same : (h.seed.H:ℤ)=(2^h.seed.h:ℤ) := by simp [Seed.H]
        rw [upperFull h d ((2^h.seed.h:ℤ)+2+delta) (by omega) (by omega)]
        apply quietFrom _ _ _ _ (by omega) (by omega) allowed
      · have budget:=fullDeadline many far
        rw [bothFull h d (by omega) (by omega),←allRoom]
        apply silentAfter
        · rw [allRoom]; exact all.full h.seed.h sz (small (Or.inl many))
        · omega
  · apply noIntake; right; right
    dsimp [cap,d]; omega


end ToothpickGrowth.DiamondPortal.East.Alignment

namespace ToothpickGrowth.DiamondPortal
namespace EastSharperFacts
end EastSharperFacts
open EastSharperFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen

private theorem EastSharperFacts.previousHull {d : ℤ} {t : ℕ} {p q : Point} (tip : (q,p)∈(run (diamond d) (t+1)).live)
    (front : onHull (t+1) q) : onHull t p := by
  rcases front with east|top|bottom
  · exact Or.inl (eastArrival d t tip (by omega)).1
  · exact Or.inr (Or.inl (by
      by_contra miss
      exact belowAfter (show ¬onUpper t p from miss) tip top))
  · have reflected:=((diamondReflection d (t+1)).2 q p).mpr tip
    have upper : onUpper (t+1) (Horizontal.point 0 q) := by dsimp [onUpper,Horizontal.point]; omega
    have prev : onUpper t (Horizontal.point 0 p) := by by_contra miss; exact belowAfter miss reflected upper
    exact Or.inr (Or.inr (by dsimp [onUpper,Horizontal.point] at prev; omega))

private theorem EastSharperFacts.noLaterFront {d : ℤ} {n : ℕ}
    (gone : ∀ p u, (p,u)∈(run (diamond d) n).live → ¬onHull n p)
    (t : ℕ) (later : n≤t) (p u : Point) (tip : (p,u)∈(run (diamond d) t).live) : ¬onHull t p := by
  induction t,later using Nat.le_induction generalizing p u with
  | base => exact gone p u tip
  | succ t _ ih =>
    obtain ⟨v,old,_⟩:=diamondParent d t tip
    exact fun cur=>ih u v old (previousHull tip cur)

/-- D(L) has retired by L−2, D(L+2) by L−1, for L=2^n≥4.
All hypotheses are local canonical subprocesses with explicit smaller
scales. The one additional tick accounts for the finite +4 eastern tip. -/
theorem boundedAligned (n : ℕ) (large : 4 ≤ (2:ℕ)^n) (delta : ℤ) (off : delta=0 ∨ delta=2)
    (ax : East.Alignment.Subrooms (2^n) delta) (ob : Subrooms (2^n) delta)
    (t : ℕ) (late : (2^n:ℤ)-4+(East.bonus delta:ℤ) ≤ (t:ℤ)) :
    (run (diamond ((2^n:ℤ)+delta)) t).live=∅ := by
  let d:ℤ:=(2^n:ℤ)+delta
  have aligned : (((2:ℕ)^n):ℤ)=(2:ℤ)^n := by simp
  have wide : 4≤d := by dsimp [d]; omega
  have a : EastClosed d t := by
    intro h tau clk _
    apply East.Alignment.boundedDeath h n delta off ax tau; omega
  have b : UpperClosed d t := by
    intro s p u q z prev src face even turn first delay chain tip
    have bad:=upperSectorDone n delta off wide ob s t p u q z prev src face even turn first delay chain tip
    omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ alive
  have top:=allOnFaces d wide t a b p u alive
  have afterStart : 2^n-2≤t := by
    rcases off with rfl|rfl <;> norm_num [East.bonus] at late <;> omega
  exact noLaterFront (d:=d) (n:=2^n-2) (facesGone n large delta off) t afterStart p u alive top


end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def actualSumCut (h : ℕ) (c : ℤ) := withCuts (axial h).walls (axialJets h) (insideCap c)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem smallEastHalf :
    (run (actualSumCut 2 4) 4).live=∅ ∧
    ((3,2),(3,1))∈(run (actualSumCut 2 6) 4).live ∧
    (run (actualSumCut 2 6) 7).live=∅ ∧
    (run (actualSumCut 4 6) 8).live=∅ ∧
    (run (actualSumCut 4 8) 8).live=∅ ∧
    (run (actualSumCut 8 10) 16).live=∅ ∧
    (run (actualSumCut 8 12) 16).live=∅ := by decide +kernel

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary
open ToothpickGrowth.DiamondPortal
end ToothpickGrowth.Room.Frozen.Oblique.Pockets

namespace ToothpickGrowth.DiamondPortal.East.Alignment
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.AxialChamber
open ToothpickGrowth.Room.Primary ToothpickGrowth.Room.Frozen.Oblique.Pockets
theorem eastSoft (L : ℕ)
    (ordinary : ∀ j : ℕ, 2≤2^j → 4*2^j≤L → (run (Frozen.axial (2^j)) (2*2^j)).live=∅)
    (two : ∀ j : ℕ, 8≤2^j → 8*2^j≤L → (run (oneSide (2^j) ((2:ℤ)^j+2)) (2*2^j-4)).live=∅) :
    Subrooms L 0 := by
  have upper (j : ℕ) (hp : 2≤(2:ℕ)^j) (small : 8*(2:ℕ)^j≤L) :
      (run (actualSumCut (2^j) ((2:ℤ)^j+2)) (2*2^j+2)).live=∅ := by
    by_cases big : 8≤(2:ℕ)^j
    · let h:=2^j
      have cast : (h:ℤ)=(2:ℤ)^j := by simp [h]
      rw [←cast]
      change (run (withCuts (Frozen.axial h).walls (axialJets h) (insideCap ((h:ℤ)+2))) (2*h+2)).live=∅
      rw [(oneSideWithRoof h ((h:ℤ)+2) (by change 8≤h at big;omega) (2*h+2)).2]
      have done:=two j big small
      rw [←cast] at done
      apply noReturnOfNoJets done _ _ (by omega)
      intro i hi
      change oneJet h i ((h:ℤ)+2)=∅
      change 8≤h at big
      change 2*h-4 < i at hi
      unfold oneJet;rw [if_neg (by omega)]
    · have short : j<3 := by by_contra! excess;exact big (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) excess)
      have endAt : (run (actualSumCut (2^j) ((2:ℤ)^j+2)) (2*2^j)).live=∅ := by
        interval_cases j
        · norm_num at hp
        · exact smallEastHalf.1
        · exact smallEastHalf.2.2.2.1
      apply noReturnOfNoJets endAt _ _ (by omega)
      intro n past;simp [actualSumCut,withCuts,axialJets,unoriented,show ¬n≤2*2^j by omega]
  have upEq (h : ℕ) (c : ℤ) : room h (upperMask c)=actualSumCut h c := rfl
  have downEq (h : ℕ) (c : ℤ) : room h (lowerMask h c)=withCuts (Frozen.axial h).walls (axialJets h)
      (fun p=>decide (p.1+2*(h:ℤ)-p.2<c)) := rfl
  refine ⟨ordinary,?_,?_⟩
  · intro j hp small;rw [upEq];simpa [bonus] using upper j hp small
  · intro j hp small
    have reflected:=Horizontal.reflectedCutEmpty (2^j) (2*2^j+2) ((2:ℤ)^j+2) (upper j hp small)
    rw [downEq];simpa [bonus] using reflected
end ToothpickGrowth.DiamondPortal.East.Alignment

namespace ToothpickGrowth.Room.Frozen.Global
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Horizontal AxialChamber
open ToothpickGrowth.DiamondPortal Oblique.Pockets
end ToothpickGrowth.Room.Frozen.Global
end

section

namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
namespace ChamberSnapshotsFacts
end ChamberSnapshotsFacts
open ChamberSnapshotsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- The literal lattice update used in the scale statements. -/
def evolve (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
  Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
    let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
    let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
    let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
    let a := f.filter (clear f)
    let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
    (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

def room (o:Bool) (h:ℕ) (c:ℤ) t :=
   let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
   let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
   let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
   let roof := (Finset.range (2*h)).biUnion fun i =>
     let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
   let back := (Finset.range h).biUnion fun i =>
     let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
     {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
   let jets (t:ℕ):Finset Edge :=
     if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
       let p:=lip (if o then t-1 else t-2)
       let q:=p+(if o then 1 else 0,if o then -1 else 1)
       {(p,q),(m p,m q)}
     else ∅
   (evolve (back∪roof) ∅ (fun t=>((jets t).filter fun z=>P z.1).image fun z=>mkEdge z.1 z.2) P t).2
private theorem ChamberSnapshotsFacts.stepTest (g : Finset Edge) (e : Edge) :
    (isDiag e=false ∨ oppDiag e∉g) ↔ ¬(isDiag e=true ∧ oppDiag e∈g) := by
  cases h : isDiag e <;> simp [h]

private def ChamberSnapshotsFacts.transition (jets : ℕ → Finset Edge) (allowed : Point → Bool)
    (n : ℕ) (z : Finset Edge × Finset Edge) : Finset Edge × Finset Edge :=
    let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
    let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
    let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
    let a := f.filter (clear f)
    let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
    (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

theorem scriptState (s : Script) (gate : s.allowsEdge=fun _=>true) (t : ℕ) :
    evolve s.walls s.seeds s.jetsAt s.allowed t=((run s t).edges,(run s t).live) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change transition s.jetsAt s.allowed t (evolve s.walls s.seeds s.jetsAt s.allowed t) = _
    rw [ih]
    simp only [transition,run,advance,accepted,free,offers,arrivals,
      ToothpickGrowth.Room.branches,gate,eq_self,true_and,stepTest]
    rfl

def lip (o : Bool) (h i : ℕ) : Point :=
  if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
def mirror (o : Bool) (h : ℕ) (p : Point) : Point :=
  if o then p.swap else (p.1,2*(h:ℤ)-p.2)
def nozzles (o : Bool) (h t : ℕ) : Finset Edge :=
  if 3≤t ∧ t≤2*h ∧ t%2=o.toNat then
    let p:=lip o h (if o then t-1 else t-2)
    let q:=p+(if o then 1 else 0,if o then -1 else 1)
    {(p,q),(mirror o h p,mirror o h q)}
  else ∅
def rear (o : Bool) (h : ℕ) : Finset Edge :=
  (Finset.range h).biUnion fun i =>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
    {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
def crown (o : Bool) (h : ℕ) : Finset Edge :=
  (Finset.range (2*h)).biUnion fun i =>
    let p:=lip o h i; let q:=lip o h (i+1)
    {mkEdge p q,mkEdge (mirror o h p) (mirror o h q)}

private theorem ChamberSnapshotsFacts.nozzlesAx (h t : ℕ) : nozzles false h t=axialJets h t := by
  by_cases fire : 4≤t ∧ t≤2*h ∧ t%2=0
  · have lower : 3≤t ∧ t≤2*h ∧ t%2=0 := by omega
    have pt : lip false h (t-2)=((t:ℤ)-1,(t:ℤ)/2-1) := by
      apply Prod.ext <;> dsimp [lip] <;> omega
    simp only [nozzles,Bool.toNat_false, if_pos lower, Bool.false_eq_true, if_false,
      pt,mirror,axialJets,if_pos fire,Prod.fst_add,Prod.snd_add,add_zero,sub_add_eq_sub_sub]
    <;> congr 2 <;> apply Prod.ext <;> dsimp <;> omega
  · have no : ¬ (3≤t ∧ t≤2*h ∧ t%2=0) := by omega
    simp [nozzles,axialJets,fire,no]

private theorem ChamberSnapshotsFacts.nozzlesOb (h t : ℕ) : nozzles true h t=obJets h t := by
  unfold nozzles obJets
  split <;> simp_all [lip,mirror,obLip,sub_eq_add_neg]

private theorem ChamberSnapshotsFacts.rearAx (h : ℕ) : rear false h=axialRear h := by
  unfold rear axialRear
  apply Finset.biUnion_congr rfl
  intro i _
  simp [sub_eq_add_neg]

private theorem ChamberSnapshotsFacts.rearOb (h : ℕ) : rear true h=obRear h := by
  unfold rear obRear
  apply Finset.biUnion_congr rfl
  intro i _
  simp

theorem calibrated (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) :
    room o h c t=(run (withCuts (rear o h∪crown o h) (nozzles o h)
      (fun p=>decide (c=0 ∨ p.1+p.2<c))) t).live := by
  exact congrArg Prod.snd (scriptState (withCuts (rear o h∪crown o h) (nozzles o h)
    (fun p=>decide (c=0 ∨ p.1+p.2<c))) rfl t)

theorem full (o : Bool) (h t : ℕ) :
    room o h 0 t=(run (if o then oblique h else axial h) t).live := by
  rw [calibrated]
  congr 2
  cases o
  · rw [rearAx,show nozzles false h=axialJets h from funext (nozzlesAx h)]
    change withCuts (axialRear h ∪ axialRoofs h) (axialJets h) _ = axial h
    simp [withCuts,axial,unoriented]
  · rw [rearOb,show nozzles true h=obJets h from funext (nozzlesOb h)]
    change withCuts (obRear h ∪ obRoofs h) (obJets h) _ = oblique h
    simp [withCuts,oblique,unoriented]

end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end

section


namespace ToothpickGrowth.NativeSplit.Signed
namespace SignedSourceFacts
end SignedSourceFacts
open SignedSourceFacts
open OMA.S_oeis_a194433 ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.DiamondPortal
end ToothpickGrowth.NativeSplit.Signed


namespace ToothpickGrowth.NativeSplit.Signed
namespace SignedSourceFacts
end SignedSourceFacts
open SignedSourceFacts
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.DiamondPortal
private theorem SignedSourceFacts.croppedWing {k : ℕ} {e : ℤ} (large : 4≤(2:ℕ)^k) (off : e=0 ∨ e=2)
    (signed : Subrooms (2^k) e) {h : ℕ} (width : h=2^k-2+e.toNat)
    (big : 4≤h) (c : ℤ) (far : (h:ℤ)+7<3*(c-h)) (p u : Point)
    (upper : p.1<p.2) (wing : p.1≤2*((h:ℤ)+1-p.2)) :
    (p,u)∉(run (Mirror.cutRoom h (longitudinal c)) (2*h)).live := by
  let A (x : ℤ) := decide (x<c)
  intro hot
  have clock : 2*h-2+2=2*h := by omega
  have same : (p,u)∈(run (Oblique.limited h (obRear h) A) (2*h)).live:=hot
  have enc:=Oblique.nativeEnclosure (by omega : 0<h) A (2*h) p u same
  have inside : Oblique.Acute.domain h p := by
    dsimp [Oblique.Acute.domain,Oblique.Acute.openGate,Oblique.Acute.rank]
    dsimp [ToothpickGrowth.Room.Primary.obInside] at enc
    omega
  have downward : ∀{x y : ℤ},x≤y → A y=true → A x=true := by
    intro x y xy yes
    exact decide_eq_true (lt_of_le_of_lt xy (of_decide_eq_true yes))
  have transfer:=Oblique.Acute.Range.physicalDiamond big A downward
    (Oblique.Acute.Range.clippedCovered far) (2*h-2) (by omega)
  have localTip:=Oblique.Acute.placedRecord.mp ((transfer.tips inside).mp (by rwa [clock]))
  have cover : (h:ℤ)+2=(2:ℤ)^k+e := by
    have powers : ((2^k:ℕ):ℤ)=(2:ℤ)^k:=by simp
    rcases off with rfl|rfl <;> norm_num at width ⊢ <;> omega
  rw [cover] at localTip
  have due : 2^k-2≤2*h-2 := by rcases off with rfl|rfl <;> norm_num at width <;> omega
  exact Oblique.Pockets.signedExterior k _ large e off signed due _ _
    (Oblique.Acute.hereDomain inside).2 localTip
end ToothpickGrowth.NativeSplit.Signed

end

section

namespace ToothpickGrowth.NativeSplit.Complete
namespace CompleteDiamondFacts
end CompleteDiamondFacts
open CompleteDiamondFacts
open OMA.S_oeis_a194433

/-- At each dyadic stage the two diamond endpoint tests and the outer oblique
wing follow from the actual earlier full and cropped chamber observations. -/
def Claim : Prop :=
 let E:=mkEdge
 let run (w s:Finset Edge) (j:ℕ→Finset Edge) (P:Point→Bool) t:=
  (Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (w,s) (fun n z=>
    let r:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>E e.1 (e.1+d))∪j (n+1)
    let ok (g:Finset Edge) e:=isDiag e=false∨oppDiag e∉g
    let f:=r.filter fun e=>e∉z.1∧ok z.1 e
    let a:=f.filter (ok f)
    let v:=(vertices a\vertices z.1).filter fun p=>P p∧(neighbors a p).card=1
    (z.1∪a,v.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t).2
 let R (o:Bool) (h:ℕ) (c:ℤ):=
   let P (p:Point):=decide (c=0∨p.1+p.2<c)
   let m (p:Point):= if o then p.swap else (p.1,2*(h:ℤ)-p.2)
   let lip (i:ℕ):Point:= if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
   let roof:= (Finset.range (2*h)).biUnion fun i=>
     let p:=lip i; let q:=lip (i+1); {E p q,E (m p) (m q)}
   let back:= (Finset.range h).biUnion fun i=>
     let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
     {E p (p+(1,if o then 0 else -1)),E p (p+(if o then 0 else 1,1))}
   let jets (t:ℕ):Finset Edge:=
     if 3≤t∧t≤2*h∧t%2=o.toNat then
       let p:=lip (if o then t-1 else t-2)
       let q:=p+(if o then 1 else 0,if o then -1 else 1)
       {(p,q),(m p,m q)}
     else ∅
   run (back∪roof) ∅ (fun t=>((jets t).filter fun z=>P z.1).image fun z=>E z.1 z.2) P
 let D (d:ℤ):= run (({-1,1}:Finset ℤ).biUnion fun i=>
   {E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)})
   {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
  (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
 ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
 (∀ j<k,let h:ℕ:=2^j; let w:=h-2
   (2≤h →R false h 0 (2*h)=∅)∧(8≤h →R false h (h+2) (2*h-4)=∅) ∧
   (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
 (∀ h:ℕ,4≤h →(h=L∨h+2=L) →∀ c:ℤ,c=0∨(h:ℤ)+7<3*(c-h) →
   ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c (2*h)) ∧
 D b (2*L-4)=∅∧∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
 p.1=2*b-2∨|p.1-(3*b-2)|=|p.2|

open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Room.Frozen.ChamberSnapshots.ChamberSnapshotsFacts (rearAx rearOb nozzlesAx nozzlesOb)
open ToothpickGrowth.NativeSplit.Signed.SignedSourceFacts (croppedWing)

def pulse (d : ℤ) (t : ℕ) :=
  (ChamberSnapshots.evolve (({-1,1}:Finset ℤ).biUnion fun i=>
    {mkEdge (-3,i) (-2,2*i),mkEdge (-3,i) (-2,0),mkEdge (-2,2*i) (-1,i)})
    {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
      (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point))) t).2

def Window (R : Bool → ℕ → ℤ → ℕ → Finset Edge) (D : ℤ → ℕ → Finset Edge) : Prop :=
 ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
 (∀ j<k,let h:ℕ:=2^j; let w:=h-2
   (2≤h →R false h 0 (2*h)=∅) ∧ (8≤h →R false h (h+2) (2*h-4)=∅) ∧
   (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
 (∀ h:ℕ,4≤h →(h=L ∨ h+2=L) →∀ c:ℤ,c=0 ∨ (h:ℤ)+7<3*(c-h) →
   ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c (2*h)) ∧
 D b (2*L-4)=∅ ∧ ∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
 p.1=2*b-2 ∨ |p.1-(3*b-2)|=|p.2|

theorem literalIff : Claim ↔ Window ChamberSnapshots.room pulse := Iff.rfl

private theorem CompleteDiamondFacts.admission (d : ℤ) :
    (fun (x,y)=>decide
      (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))=allowedDiamond d := by
  funext ⟨x,y⟩
  apply Bool.eq_iff_iff.mpr
  simp only [allowedDiamond,oldSites,decide_eq_true_eq,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq]
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
    constructor <;> intro h <;> omega
  · rw [abs_of_nonpos hy]
    constructor <;> intro h <;> omega

theorem pulseEq (d : ℤ) (t : ℕ) : pulse d t=(run (diamond d) t).live := by
  unfold pulse
  rw [admission]
  exact congrArg Prod.snd (ChamberSnapshots.scriptState (diamond d) rfl t)

theorem clippedA (h : ℕ) (c : ℤ) (ne : c≠0) (t : ℕ) :
    ChamberSnapshots.room false h c t=(run (East.room h (East.upperMask c)) t).live := by
  rw [ChamberSnapshots.calibrated,rearAx,show ChamberSnapshots.nozzles false h=axialJets h from funext (nozzlesAx h)]
  change (run (withCuts (Frozen.axial h).walls (axialJets h) (fun p=>decide (c=0 ∨ p.1+p.2<c))) t).live=_
  simp only [ne,false_or] <;> rfl

theorem clippedO (h : ℕ) (c : ℤ) (ne : c≠0) (t : ℕ) :
    ChamberSnapshots.room true h c t=(run (Mirror.cutRoom h (longitudinal c)) t).live := by
  rw [ChamberSnapshots.calibrated,rearOb,show ChamberSnapshots.nozzles true h=obJets h from funext (nozzlesOb h)]
  change (run (withCuts (oblique h).walls (obJets h) (fun p=>decide (c=0 ∨ p.1+p.2<c))) t).live=_
  simp only [ne,false_or] <;> rfl

def Earlier (k : ℕ) : Prop := ∀ j<k,let h:ℕ:=2^j;let w:=h-2
  (2≤h → ChamberSnapshots.room false h 0 (2*h)=∅) ∧
  (8≤h → ChamberSnapshots.room false h (h+2) (2*h-4)=∅) ∧
  (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ),ChamberSnapshots.room true w c (2*w)=∅)

private theorem CompleteDiamondFacts.offRooms {k : ℕ} (old : Earlier k) (j : ℕ) (lt : j<k)
    (big : 4≤(2:ℕ)^j) : Oblique.Pockets.OffRooms j := by
  let w:ℕ:=2^j-2
  have caps:= (old j lt).2.2 big
  constructor
  · have z:=caps 0 (by simp)
    rw [ChamberSnapshots.full] at z
    exact z
  · intro e which
    have h : 2*(w:ℤ)+2+e∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ) := by
      rcases which with rfl|rfl <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> omega
    have z:=caps (2*(w:ℤ)+2+e) h
    rw [clippedO _ _ (by rcases which with rfl|rfl <;> omega)] at z
    exact z

private theorem CompleteDiamondFacts.axAt {k : ℕ} (old : Earlier k) (j : ℕ) (lt : j<k) (big : 2≤(2:ℕ)^j) :
    (run (Frozen.axial (2^j)) (2*2^j)).live=∅ := by
  have done:=(old j lt).1 big
  rw [ChamberSnapshots.full] at done
  exact done

private theorem CompleteDiamondFacts.eastRooms (k : ℕ) (old : Earlier k) : East.Alignment.Subrooms (2^k) 0 := by
  apply East.Alignment.eastSoft
  · intro j big fits
    exact axAt old j ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)) big
  · intro j big fits
    have lt : j<k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
    have done:=(old j lt).2.1 big
    rw [clippedA _ _ (by positivity)] at done
    let h : ℕ:=2^j
    have bridge : (h:ℤ)=(2:ℤ)^j := by simp [h]
    change (run (withCuts (Frozen.axial h).walls (axialJets h) (AxialChamber.insideCap ((h:ℤ)+2))) (2*h-4)).live=∅ at done
    rw [(AxialChamber.oneSideWithRoof h ((h:ℤ)+2) (by change 8≤h at big;omega) _).2,bridge] at done
    exact done

private theorem CompleteDiamondFacts.wing (k : ℕ) (big : 4≤(2:ℕ)^k) (old : Earlier k)
    (h : ℕ) (size : 4≤h) (shape : h=2^k ∨ h+2=2^k) (c : ℤ)
    (wide : c=0 ∨ (h:ℤ)+7<3*(c-h)) (p u : Point)
    (upper : p.1<p.2) (slope : p.1≤2*((h:ℤ)+1-p.2)) :
    (p,u)∉ChamberSnapshots.room true h c (2*h) := by
  let e : ℤ := if h=2^k then 2 else 0
  have off : e=0 ∨ e=2 := by dsimp [e];split <;> simp
  have width : h=2^k-2+e.toNat := by
    dsimp [e];split <;> rename_i test <;> norm_num <;> omega
  have signed:=Oblique.Pockets.signedChildren off (offRooms old)
  by_cases zero : c=0
  · subst c
    rw [ChamberSnapshots.full]
    have done:=croppedWing big off signed width size (4*(h:ℤ)) (by omega) p u upper slope
    rw [fullLongitudinal _ (by omega) _ le_rfl,ToothpickGrowth.DiamondPortal.noCrop] at done
    exact done
  · rw [clippedO h c zero]
    exact croppedWing big off signed width size c (wide.resolve_left zero) p u upper slope

theorem fullClaim : Claim := by
  apply literalIff.mpr
  refine fun k large old => ?_
  let L:ℕ:=2^k
  have phase : Subrooms (2^k) 0 := Oblique.Pockets.signedChildren (Or.inl rfl) (offRooms old)
  refine ⟨wing k large old,?_,?_⟩
  · rw [pulseEq]
    have done:=boundedAligned k large 0 (Or.inl rfl) (eastRooms k old) phase (2*2^k-4)
    have width : ((2^k:ℕ):ℤ)=(2:ℤ)^k:=by simp
    rw [add_zero,←width] at done
    exact done (by norm_num [East.bonus];omega)
  · intro p u tip
    rw [pulseEq] at tip
    let d:ℤ:=16*(L:ℤ)+20
    have width : ((2^k:ℕ):ℤ)=(2:ℤ)^k:=by simp
    have lk : 3*(2*(2:ℤ)^k)+3≤d := by dsimp [d,L];rw [←width];omega
    have front:=looseTerminal k d (by dsimp [d,L];omega) lk (fun j yes lt=>axAt old j lt yes) ?_ p u tip
    · have support : Diamond.supportSum (2*2^k-2)=3*(L:ℤ)-2 := by
        unfold Diamond.supportSum;dsimp [L];omega
      change p.1=(2*2^k-2:ℕ) ∨ p.1+p.2=Diamond.supportSum (2*2^k-2) ∨ p.1-p.2=Diamond.supportSum (2*2^k-2) at front
      rw [support] at front
      change p.1=2*(L:ℤ)-2 ∨ |p.1-(3*(L:ℤ)-2)|=|p.2|
      rcases front with east|up|down
      · left
        change p.1=((2*L-2:ℕ):ℤ) at east
        have hl : 4≤L := large
        omega
      · right;rw [abs_eq_abs];right;omega
      · right;rw [abs_eq_abs];left;omega
    · intro j w size eq sm
      have jlt : j+1<k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by rwa [pow_succ'])
      have full:=(offRooms old (j+1) jlt (by rw [pow_succ'];omega)).full
      rw [pow_succ'] at full
      rw [eq];exact full

end ToothpickGrowth.NativeSplit.Complete

end

theorem leafSol : OMA.R_oeis_a194433_R1_H2_R1.H2 := by
  exact ToothpickGrowth.NativeSplit.Complete.fullClaim


section P7Bridge

private abbrev p7_E (u v : OMA.S_oeis_a194433.Point) : OMA.S_oeis_a194433.Edge := if toLex u ≤ toLex v then (u, v) else (v, u)
private abbrev p7_D (e : OMA.S_oeis_a194433.Edge) : Bool := e.1.1 != e.2.1 && e.1.2 != e.2.2
private abbrev p7_O (e : OMA.S_oeis_a194433.Edge) : OMA.S_oeis_a194433.Edge := p7_E (e.1.1, e.2.2) (e.2.1, e.1.2)
private abbrev p7_B (d : OMA.S_oeis_a194433.Point) : Finset OMA.S_oeis_a194433.Point := if d.1 = 0 then {(1, d.2), (-1, d.2)} else if d.2 = 0 then {(d.1, 1), (d.1, -1)} else {(d.1, 0), (0, d.2)}
private abbrev p7_V (S : Finset OMA.S_oeis_a194433.Edge) : Finset OMA.S_oeis_a194433.Point := S.biUnion fun e => {e.1, e.2}
private abbrev p7_N (S : Finset OMA.S_oeis_a194433.Edge) (v : OMA.S_oeis_a194433.Point) : Finset OMA.S_oeis_a194433.Point := S.biUnion fun (a, b) => if a = v then {b} else if b = v then {a} else ∅

private abbrev p7_U (s A : Finset OMA.S_oeis_a194433.Edge) : Finset OMA.S_oeis_a194433.Edge :=
  let k g e := ((!(OMA.S_oeis_a194433.isDiag e)) = true) ∨ OMA.S_oeis_a194433.oppDiag e ∉ g
  let f := A.filter fun e => e ∉ s ∧ k s e
  f.filter (k f)

private abbrev p7_U_tgt (s A : Finset OMA.S_oeis_a194433.Edge) : Finset OMA.S_oeis_a194433.Edge :=
  let ok g e := OMA.S_oeis_a194433.isDiag e = false ∨ OMA.S_oeis_a194433.oppDiag e ∉ g
  let f := A.filter fun e => e ∉ s ∧ ok s e
  f.filter (ok f)

private abbrev p7_U_neg (s A : Finset OMA.S_oeis_a194433.Edge) : Finset OMA.S_oeis_a194433.Edge :=
  let f := A.filter fun e => e ∉ s ∧ ¬(OMA.S_oeis_a194433.isDiag e = true ∧ OMA.S_oeis_a194433.oppDiag e ∈ s)
  f.filter fun e => ¬(OMA.S_oeis_a194433.isDiag e = true ∧ OMA.S_oeis_a194433.oppDiag e ∈ f)

private lemma p7_hE : p7_E = OMA.S_oeis_a194433.mkEdge := by
  funext u v; dsimp [p7_E, OMA.S_oeis_a194433.mkEdge, OMA.S_oeis_a194433.ptLe]
  have hlex : toLex u ≤ toLex v ↔ (decide (u.1 < v.1) || u.1 == v.1 && decide (u.2 ≤ v.2)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact Prod.Lex.toLex_le_toLex
  by_cases h : toLex u ≤ toLex v
  · simp [h, hlex.mp h]
  · simp [h, mt hlex.mpr h]
private lemma p7_hD : p7_D = OMA.S_oeis_a194433.isDiag := rfl
private lemma p7_hO : p7_O = OMA.S_oeis_a194433.oppDiag := by funext e; dsimp [p7_O, OMA.S_oeis_a194433.oppDiag]; rw [p7_hE]
private lemma p7_hB : p7_B = fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset := by
  funext ⟨x, y⟩
  by_cases hx : x = 0
  · subst hx; simp [p7_B, OMA.S_oeis_a194433.branchDirs]
  · by_cases hy : y = 0
    · subst hy; simp [p7_B, OMA.S_oeis_a194433.branchDirs, hx]
    · simp [p7_B, OMA.S_oeis_a194433.branchDirs, hx, hy]
private lemma p7_hV : p7_V = OMA.S_oeis_a194433.vertices := rfl
private lemma p7_hN : p7_N = OMA.S_oeis_a194433.neighbors := by
  funext S v; ext w
  simp only [p7_N, OMA.S_oeis_a194433.neighbors, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hw⟩
    by_cases ha : a = v
    · simp only [ha, ↓reduceIte, Finset.mem_singleton] at hw; exact ⟨(a, b), ⟨hab, Or.inl ha⟩, by simp [ha, hw]⟩
    · simp only [ha, ↓reduceIte] at hw
      by_cases hb : b = v
      · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hw; exact ⟨(a, b), ⟨hab, Or.inr hb⟩, by simp [ha, hw]⟩
      · simp [hb] at hw
  · rintro ⟨⟨a, b⟩, ⟨hab, ha | hb⟩, hw⟩
    · refine ⟨(a, b), hab, ?_⟩; subst ha; simpa using hw.symm
    · refine ⟨(a, b), hab, ?_⟩
      by_cases ha : a = v
      · subst ha; simpa using hw.symm
      · subst hb; simpa [ha] using hw.symm

private lemma p7_hU : p7_U = p7_U_tgt := by
  funext s A; ext e
  have hd : ∀ x, ((!(OMA.S_oeis_a194433.isDiag x)) = true) ↔ OMA.S_oeis_a194433.isDiag x = false := by intro x; cases OMA.S_oeis_a194433.isDiag x <;> simp
  simp only [p7_U, p7_U_tgt, Finset.mem_filter, hd]

private lemma p7_hU_neg : p7_U = p7_U_neg := by
  funext s A; ext e
  have hd : ∀ x (g : Finset OMA.S_oeis_a194433.Edge), ((!(OMA.S_oeis_a194433.isDiag x)) = true ∨ OMA.S_oeis_a194433.oppDiag x ∉ g) ↔ ¬(OMA.S_oeis_a194433.isDiag x = true ∧ OMA.S_oeis_a194433.oppDiag x ∈ g) := by
    intro x g; cases OMA.S_oeis_a194433.isDiag x <;> simp
  have hf : A.filter (fun x => x ∉ s ∧ ((!(OMA.S_oeis_a194433.isDiag x)) = true ∨ OMA.S_oeis_a194433.oppDiag x ∉ s)) =
            A.filter (fun x => x ∉ s ∧ ¬(OMA.S_oeis_a194433.isDiag x = true ∧ OMA.S_oeis_a194433.oppDiag x ∈ s)) := by
    apply Finset.filter_congr; intro x _; simp only [hd]
  dsimp only [p7_U, p7_U_neg]; rw [hf]; simp only [Finset.mem_filter]; cases OMA.S_oeis_a194433.isDiag e <;> simp

private abbrev p7_Y_src (w s : Finset OMA.S_oeis_a194433.Edge) (j : ℕ → Finset OMA.S_oeis_a194433.Edge) (Q : OMA.S_oeis_a194433.Point → Bool) (t : ℕ) : Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge :=
  Nat.rec (w, s) (fun n z =>
    let a := p7_U z.1 (z.2.biUnion (fun e => (OMA.S_oeis_a194433.branchDirs (e.1 - e.2)).toFinset.image fun d => OMA.S_oeis_a194433.mkEdge e.1 (e.1 + d)) ∪ j (n + 1))
    let v := (OMA.S_oeis_a194433.vertices a \ OMA.S_oeis_a194433.vertices z.1).filter fun p => Q p ∧ (OMA.S_oeis_a194433.neighbors a p).card = 1
    (z.1 ∪ a, v.biUnion fun p => (OMA.S_oeis_a194433.neighbors a p).image (p, ·))) t

private abbrev p7_Y_tgt (w s : Finset OMA.S_oeis_a194433.Edge) (j : ℕ → Finset OMA.S_oeis_a194433.Edge) (Q : OMA.S_oeis_a194433.Point → Bool) (t : ℕ) : Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge :=
  Nat.rec (w, s) (fun n z =>
    let a := p7_U_tgt z.1 (z.2.biUnion (fun e => (OMA.S_oeis_a194433.branchDirs (e.1 - e.2)).toFinset.image fun d => OMA.S_oeis_a194433.mkEdge e.1 (e.1 + d)) ∪ j (n + 1))
    let v := (OMA.S_oeis_a194433.vertices a \ OMA.S_oeis_a194433.vertices z.1).filter fun p => Q p ∧ (OMA.S_oeis_a194433.neighbors a p).card = 1
    (z.1 ∪ a, v.biUnion fun p => (OMA.S_oeis_a194433.neighbors a p).image fun u => (p, u))) t

private lemma p7_hY : p7_Y_src = p7_Y_tgt := by
  funext w s j Q t; dsimp only [p7_Y_src, p7_Y_tgt]; rw [p7_hU]

private abbrev p7_R2_s (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) : Finset OMA.S_oeis_a194433.Edge :=
  let Q (p : OMA.S_oeis_a194433.Point) := decide (c = 0 ∨ p.1 + p.2 < c)
  let m (p : OMA.S_oeis_a194433.Point) := if o then p.swap else (p.1, 2 * (h : ℤ) - p.2)
  let q (i : ℕ) : OMA.S_oeis_a194433.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else ((i : ℤ) + 1, (i : ℤ) / 2)
  let Z := (Finset.range h).biUnion fun i => let p : OMA.S_oeis_a194433.Point := if o then (i, (h : ℤ) - 1 - i) else (0, 2 * (i : ℤ) + 1); {OMA.S_oeis_a194433.mkEdge p (p + (1, if o then 0 else -1)), OMA.S_oeis_a194433.mkEdge p (p + (if o then 0 else 1, 1))}
  let J t := if 3 ≤ t ∧ t ≤ 2 * h ∧ t % 2 = o.toNat then let p := q (if o then t - 1 else t - 2); let g := p + (if o then 1 else 0, if o then -1 else 1); (if Q p then {OMA.S_oeis_a194433.mkEdge p g} else ∅) ∪ (if Q (m p) then {OMA.S_oeis_a194433.mkEdge (m p) (m g)} else ∅) else ∅
  (p7_Y_tgt (Z ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {OMA.S_oeis_a194433.mkEdge p w, OMA.S_oeis_a194433.mkEdge (m p) (m w)}) ∅ J Q t).2

private abbrev p7_R2_t (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) : Finset OMA.S_oeis_a194433.Edge :=
  let Q (p : OMA.S_oeis_a194433.Point) := decide (c = 0 ∨ p.1 + p.2 < c)
  let m (p : OMA.S_oeis_a194433.Point) := if o then p.swap else (p.1, 2 * (h : ℤ) - p.2)
  let q (i : ℕ) : OMA.S_oeis_a194433.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else ((i : ℤ) + 1, (i : ℤ) / 2)
  let Z := (Finset.range h).biUnion fun i => let p : OMA.S_oeis_a194433.Point := if o then (i, (h : ℤ) - 1 - i) else (0, 2 * (i : ℤ) + 1); {OMA.S_oeis_a194433.mkEdge p (p + (1, if o then 0 else -1)), OMA.S_oeis_a194433.mkEdge p (p + (if o then 0 else 1, 1))}
  let J t : Finset OMA.S_oeis_a194433.Edge := if 3 ≤ t ∧ t ≤ 2 * h ∧ t % 2 = o.toNat then let p := q (if o then t - 1 else t - 2); let g := p + (if o then 1 else 0, if o then -1 else 1); {(p, g), (m p, m g)} else ∅
  (p7_Y_tgt (Z ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {OMA.S_oeis_a194433.mkEdge p w, OMA.S_oeis_a194433.mkEdge (m p) (m w)}) ∅ (fun t => ((J t).filter fun z => Q z.1).image fun z => OMA.S_oeis_a194433.mkEdge z.1 z.2) Q t).2

private lemma p7_hJ_pair (Q : OMA.S_oeis_a194433.Point → Bool) (c : Prop) [Decidable c] (p g mp mg : OMA.S_oeis_a194433.Point) :
    (if c then (if Q p then {OMA.S_oeis_a194433.mkEdge p g} else (∅ : Finset OMA.S_oeis_a194433.Edge)) ∪ (if Q mp then {OMA.S_oeis_a194433.mkEdge mp mg} else ∅) else ∅) =
    (((if c then ({(p, g), (mp, mg)} : Finset OMA.S_oeis_a194433.Edge) else ∅).filter fun z => Q z.1).image fun z => OMA.S_oeis_a194433.mkEdge z.1 z.2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    by_cases h1 : Q p = true <;> by_cases h2 : Q mp = true <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
  · simp only [hc, ↓reduceIte, Finset.filter_empty, Finset.image_empty]

private lemma p7_hR2 : p7_R2_s = p7_R2_t := by
  funext o h c t; dsimp only [p7_R2_s, p7_R2_t]
  have h0 : ∀ (Q : OMA.S_oeis_a194433.Point → Bool) (w s : Finset OMA.S_oeis_a194433.Edge) (j1 j2 : ℕ → Finset OMA.S_oeis_a194433.Edge),
      j1 = j2 → (p7_Y_tgt w s j1 Q t).2 = (p7_Y_tgt w s j2 Q t).2 := fun _ _ _ _ _ e => by rw [e]
  exact h0 _ _ _ _ _ (by funext u; exact p7_hJ_pair (fun p => decide (c = 0 ∨ p.1 + p.2 < c)) (3 ≤ u ∧ u ≤ 2 * h ∧ u % 2 = o.toNat) _ _ _ _)

private def p7_P2_r (R : Bool → ℕ → ℤ → ℕ → Finset OMA.S_oeis_a194433.Edge) : Prop :=
  let C (d : ℤ) (t : ℕ) := (p7_Y_tgt (({-1, 1} : Finset ℤ).biUnion fun i => {OMA.S_oeis_a194433.mkEdge (-3, i) (-2, 2 * i), OMA.S_oeis_a194433.mkEdge (-3, i) (-2, 0), OMA.S_oeis_a194433.mkEdge (-2, 2 * i) (-1, i)})
    {((0, -1), (-1, -1)), ((0, 1), (-1, 1))} (fun _ => ∅)
    (fun (x, y) => decide (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset OMA.S_oeis_a194433.Point))) t).2
  ∀ k : ℕ, let L : ℕ := 2 ^ k; let b : ℤ := L; 4 ≤ L →
  (∀ j < k, let h : ℕ := 2 ^ j; let w := h - 2; (2 ≤ h → R false h 0 (2 * h) = ∅) ∧ (8 ≤ h → R false h (h + 2) (2 * h - 4) = ∅) ∧ (4 ≤ h → ∀ c ∈ ({0, 2 * (w : ℤ) + 2, 2 * (w : ℤ) + 4} : Finset ℤ), R true w c (2 * w) = ∅)) →
  (∀ h : ℕ, 4 ≤ h → (h = L ∨ h + 2 = L) → ∀ c : ℤ, c = 0 ∨ (h : ℤ) + 7 < 3 * (c - h) → ∀ p u : OMA.S_oeis_a194433.Point, p.1 < p.2 → p.1 ≤ 2 * ((h : ℤ) + 1 - p.2) → (p, u) ∉ R true h c (2 * h)) ∧
  C b (2 * L - 4) = ∅ ∧ ∀ p u : OMA.S_oeis_a194433.Point, (p, u) ∈ C (16 * b + 20) (2 * L - 2) → p.1 = 2 * b - 2 ∨ |p.1 - (3 * b - 2)| = |p.2|

private lemma p7_hDec_pair (d : ℤ) (x y : ℤ) (inst1 inst2 : Decidable (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset OMA.S_oeis_a194433.Point))) :
    @decide _ inst1 = @decide _ inst2 := by
  rw [Subsingleton.elim inst1 inst2]

private lemma p7_hY_dec (w s : Finset OMA.S_oeis_a194433.Edge) (j : ℕ → Finset OMA.S_oeis_a194433.Edge) (Q1 Q2 : OMA.S_oeis_a194433.Point → Bool) (hQ : ∀ p, Q1 p = Q2 p) (t : ℕ) :
    p7_Y_tgt w s j Q1 t = p7_Y_tgt w s j Q2 t := by
  have : Q1 = Q2 := funext hQ; rw [this]

private lemma p7_hC_sub (d : ℤ) (t : ℕ)
    (Q1 Q2 : OMA.S_oeis_a194433.Point → Bool)
    (h1 : ∀ x y, Q1 (x, y) = true ↔ (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset OMA.S_oeis_a194433.Point)))
    (h2 : ∀ x y, Q2 (x, y) = true ↔ (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset OMA.S_oeis_a194433.Point))) :
    p7_Y_tgt (({-1, 1} : Finset ℤ).biUnion fun i => {OMA.S_oeis_a194433.mkEdge (-3, i) (-2, 2 * i), OMA.S_oeis_a194433.mkEdge (-3, i) (-2, 0), OMA.S_oeis_a194433.mkEdge (-2, 2 * i) (-1, i)})
      {((0, -1), (-1, -1)), ((0, 1), (-1, 1))} (fun _ => ∅) Q1 t =
    p7_Y_tgt (({-1, 1} : Finset ℤ).biUnion fun i => {OMA.S_oeis_a194433.mkEdge (-3, i) (-2, 2 * i), OMA.S_oeis_a194433.mkEdge (-3, i) (-2, 0), OMA.S_oeis_a194433.mkEdge (-2, 2 * i) (-1, i)})
      {((0, -1), (-1, -1)), ((0, 1), (-1, 1))} (fun _ => ∅) Q2 t :=
  p7_hY_dec _ _ _ Q1 Q2 (fun ⟨x, y⟩ => Bool.eq_iff_iff.mpr ((h1 x y).trans (h2 x y).symm)) t

private def p7_P2 (E : OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Edge) (D : OMA.S_oeis_a194433.Edge → Bool) (O : OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Edge) (B : OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (V : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Point) (N : Finset OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (U : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge) (Y : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge → (ℕ → Finset OMA.S_oeis_a194433.Edge) → (OMA.S_oeis_a194433.Point → Bool) → ℕ → Finset OMA.S_oeis_a194433.Edge) : Prop :=
  let P := OMA.S_oeis_a194433.Point; let G := OMA.S_oeis_a194433.Edge; let F : Type → Type := Finset; let R(o:Bool)(h:ℕ)(c:ℤ):=let Q(p:P):=decide (c=0∨p.1+p.2<c);let m(p:P):=if o then p.swap else(p.1,2*(h:ℤ)-p.2);let q(i:ℕ):P:=if o then(i,h+((i:ℤ)+1)/2)else((i:ℤ)+1,(i:ℤ)/2);let Z:=(Finset.range h).biUnion fun i=>let p:P:=if o then(i,(h:ℤ)-1-i)else(0,2*(i:ℤ)+1);{E p (p+(1,if o then 0 else -1)),E p (p+(if o then 0 else 1,1))};let J t:=if 3≤t∧t≤2*h∧t%2=o.toNat then let p:=q (if o then t-1 else t-2);let g:=p+(if o then 1 else 0,if o then -1 else 1);(if Q p then{E p g}else ∅)∪(if Q (m p) then{E (m p) (m g)}else ∅)else ∅;Y (Z∪(Finset.range (2*h)).biUnion fun i=>let p:=q i;let w:=q (i+1);{E p w,E (m p) (m w)}) ∅ J Q;let C (d:ℤ):=Y (({-1,1}:F ℤ).biUnion fun i=>{E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)}) {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun(x,y)=>decide (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:F P)));∀ k:ℕ,let L:ℕ:=2^k;let b:ℤ:=L;4≤L→(∀ j<k,let h:ℕ:=2^j;let w:=h-2;(2≤h→R false h 0 (2*h)=∅)∧(8≤h→R false h (h+2) (2*h-4)=∅)∧(4≤h→∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:F ℤ),R true w c (2*w)=∅))→(∀ h:ℕ,4≤h→(h=L∨h+2=L)→∀ c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀ p u:P,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉R true h c (2*h))∧C b (2*L-4)=∅∧∀ p u:P,(p,u)∈C (16*b+20) (2*L-2)→p.1=2*b-2∨|p.1-(3*b-2)|=|p.2|

private lemma p7_h2_iff :
    p7_P2 p7_E p7_D p7_O p7_B p7_V p7_N (fun s A => let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ s ∧ k s e; f.filter (k f))
      (fun w s j Q t => (Nat.rec (motive := fun _ => Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge) (w, s) (fun n z => let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun d => p7_E e.1 (e.1 + d)) ∪ j (n + 1); let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t).2) ↔
    p7_P2_r p7_R2_t := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P2 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_U (fun w s j Q t => (p7_Y_src w s j Q t).2) ↔ p7_P2_r p7_R2_t
  rw [p7_hU, p7_hY]
  change p7_P2_r p7_R2_s ↔ p7_P2_r p7_R2_t
  rw [p7_hR2]
theorem OMA.solution : OMA.R_oeis_a194696_R1_H2_R1.H2 := by
  have h : OMA.R_oeis_a194433_R1_H2_R1.H2 := leafSol
  exact p7_h2_iff.mpr h
end P7Bridge
