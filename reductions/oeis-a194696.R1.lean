import OMAStatements.S_oeis_a194696
import Mathlib

/-!
# A194696: D-toothpick recurrence W(2^k + n) = 2 * C(n)

Unconditional reduction of `oeis-a194696` to the two dyadic-octagon hypotheses
of `oeis-a194433.R1` (whose 8 chamber leaf proofs are merged on main).
-- Credit: @sturdy4days, @julianibarz
-/

namespace OMA.R_oeis_a194696_R1

def H1 : Prop :=
let le (u v : ℤ × ℤ) := u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)
let E (u v : ℤ × ℤ) := if le u v then (u, v) else (v, u)
let D (e : (ℤ × ℤ) × (ℤ × ℤ)) := e.1.1 != e.2.1 && e.1.2 != e.2.2
let O (e : (ℤ × ℤ) × (ℤ × ℤ)) := E (e.1.1, e.2.2) (e.2.1, e.1.2)
let B (d : ℤ × ℤ) := if d.1 = 0 then [(1, d.2), (-1, d.2)] else if d.2 = 0 then [(d.1, 1), (d.1, -1)] else [(d.1, 0), (0, d.2)]
let V (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := S.biUnion fun e => {e.1, e.2}
let N (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (v : ℤ × ℤ) := (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e => if e.1 = v then e.2 else e.1
let R (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (V S).biUnion fun v => if (N S v).card = 1 then (N S v).biUnion fun u => (B (v.1 - u.1, v.2 - u.2)).toFinset.image fun d => E v (v.1 + d.1, v.2 + d.2) else ∅
let F (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (R S).filter fun e => e ∉ S ∧ ¬(D e = true ∧ O e ∈ S)
let st : ℕ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun t => Nat.rec ∅ (fun m s => match m with | 0 => {E (0,0) (1,0), E (0,0) (-1,0), E (0,0) (0,1), E (0,0) (0,-1)} | _ + 1 => s ∪ (F s).filter fun e => ¬(D e = true ∧ O e ∈ F s)) t
∀ k : ℕ, 1 ≤ k → let n := 2 ^ k; let S := st (n - 1)
∀ w : ℤ × ℤ, (|w.1| < (n : ℤ) ∧ |w.2| < (n : ℤ) ∧ |w.1| + |w.2| < (n : ℤ) + (n : ℤ) / 2) → w ∉ V S → ∀ u : ℤ × ℤ,
E w u ∈ R S → (∀ v : ℤ × ℤ, E w v ∈ R S → v = u) → (D (E w u) = true ∧ O (E w u) ∈ S)

def H2 : Prop :=
let le (u v : ℤ × ℤ) := u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)
let E (u v : ℤ × ℤ) := if le u v then (u, v) else (v, u)
let D (e : (ℤ × ℤ) × (ℤ × ℤ)) := e.1.1 != e.2.1 && e.1.2 != e.2.2
let O (e : (ℤ × ℤ) × (ℤ × ℤ)) := E (e.1.1, e.2.2) (e.2.1, e.1.2)
let B (d : ℤ × ℤ) := if d.1 = 0 then [(1, d.2), (-1, d.2)] else if d.2 = 0 then [(d.1, 1), (d.1, -1)] else [(d.1, 0), (0, d.2)]
let V (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := S.biUnion fun e => {e.1, e.2}
let N (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (v : ℤ × ℤ) := (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e => if e.1 = v then e.2 else e.1
let R (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (V S).biUnion fun v => if (N S v).card = 1 then (N S v).biUnion fun u => (B (v.1 - u.1, v.2 - u.2)).toFinset.image fun d => E v (v.1 + d.1, v.2 + d.2) else ∅
let F (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (R S).filter fun e => e ∉ S ∧ ¬(D e = true ∧ O e ∈ S)
let st : ℕ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun t => Nat.rec ∅ (fun m s => match m with | 0 => {E (0,0) (1,0), E (0,0) (-1,0), E (0,0) (0,1), E (0,0) (0,-1)} | _ + 1 => s ∪ (F s).filter fun e => ¬(D e = true ∧ O e ∈ F s)) t
∀ k : ℕ, 1 ≤ k → let n := 2 ^ k; let S := st (n - 1)
∀ w : ℤ × ℤ, (|w.1| < (n : ℤ) ∧ |w.2| < (n : ℤ) ∧ |w.1| + |w.2| < (n : ℤ) + (n : ℤ) / 2) → w ∉ V S → ∀ u : ℤ × ℤ,
E w u ∈ R S → ¬(D (E w u) = true ∧ O (E w u) ∈ S) → (∃ v : ℤ × ℤ, v ≠ u ∧ E w v ∈ R S) →
∃ t : ℤ × ℤ, t ≠ u ∧ E w t ∈ R S ∧ ¬(D (E w t) = true ∧ O (E w t) ∈ S)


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

namespace P7X

/-- A point of the infinite square lattice Z x Z. -/
private abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
private abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
private def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
private def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
private def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the unique crossing diagonal of that cell. -/
private def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
private def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
private def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
private def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidate segments proposed from all exposed (degree-1) endpoints of S. -/
private def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates that neither duplicate an existing segment nor cross an existing diagonal. -/
private def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
private def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the toothpick structure by one stage. -/
private def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S

/-- Stage-1 seed of A194432: cross of 4 unit toothpicks centered at the origin. -/
private def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 0),
    mkEdge (0, 0) (-1, 0),
    mkEdge (0, 0) (0, 1),
    mkEdge (0, 0) (0, -1) }

/-- The A194432 structure of toothpicks and D-toothpicks after stage n. -/
private def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => initialCross
  | n + 2 => step (structureAt (n + 1))

/-- A194433(n): number of toothpicks and D-toothpicks added at stage n. -/
private def a : ℕ → ℕ
  | 0 => 0
  | 1 => initialCross.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card

end P7X



/-!
# Dyadic frontier and collision reduction for the plus-seeded toothpick automaton

Omar E. Pol proposed the conjecture in OEIS A194433 for the rule described in A194432.
The registered model was merged in upstream PR #53783.
-- Credit: @sturdy4days
The outer column follows an XOR recurrence. Two equal time increments cancel the central terms.
The oblique faces follow a second XOR recurrence. Every fresh leaf on the eight faces is one of eight extremal tips.
H1_x controls an isolated raw proposal. H2_x controls competing proposals after old crossings.
Both are predicates about the structure before the dyadic generation.
-/

namespace P7R1

open P7X

/-- If a single raw edge reaches a previously empty point inside the dyadic octagon,
its diagonal crosses an edge already present. -/
private def H1_x : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let n := 2^k
    let S := structureAt (n-1)
    ∀ w : Point, (|w.1| < (n:ℤ) ∧ |w.2| < (n:ℤ) ∧ |w.1|+|w.2| < (n:ℤ)+(n:ℤ)/2) → w ∉ vertices S → ∀ u : Point,
      mkEdge w u ∈ rawCandidates S →
      (∀ v : Point, mkEdge w v ∈ rawCandidates S → v=u) →
      (isDiag (mkEdge w u) = true ∧ oppDiag (mkEdge w u) ∈ S)

/-- If more than one raw edge reaches a previously empty point inside the dyadic
octagon, any unobstructed proposal has a second, distinct unobstructed proposal. -/
private def H2_x : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let n := 2^k
    let S := structureAt (n-1)
    ∀ w : Point, (|w.1| < (n:ℤ) ∧ |w.2| < (n:ℤ) ∧ |w.1|+|w.2| < (n:ℤ)+(n:ℤ)/2) → w ∉ vertices S → ∀ u : Point,
      mkEdge w u ∈ rawCandidates S → ¬(isDiag (mkEdge w u) = true ∧ oppDiag (mkEdge w u) ∈ S) →
      (∃ v : Point, v ≠ u ∧ mkEdge w v ∈ rawCandidates S) →
      ∃ t : Point, t ≠ u ∧ mkEdge w t ∈ rawCandidates S ∧ ¬(isDiag (mkEdge w t) = true ∧ oppDiag (mkEdge w t) ∈ S)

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
theorem turn_mk :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := by
  intro rot turn
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [turn,h]
    · simp [turn,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem turn_four :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := by
  intro rot turn Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7R1.turn_mk
  exact fun (e : Edge) (he : Canonical e) => by
    let x := e.1
    let y := e.2
    have first : turn e = mkEdge (rot x) (rot y) := rfl
    have second := congrArg (fun z => turn (turn z)) (turn_mk (rot x) (rot y))
    have third := congrArg turn (turn_mk (rot (rot x)) (rot (rot y)))
    have fourth := turn_mk (rot (rot (rot x))) (rot (rot (rot y)))
    exact (congrArg (fun z => turn (turn (turn z))) first).trans
      (second.trans (third.trans (fourth.trans (by simpa only [x,y,rot,neg_neg] using he))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := by
  intro rot turn Closed Canonical
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @P7R1.turn_four
  exact fun {S : Finset Edge} (h : Closed S) (e : Edge) (he : Canonical e) => by
    refine ⟨fun ht => ?_, h e⟩
    simpa only [turn_four e he] using h _ (h _ (h _ ht))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), isDiag (turn e) = isDiag e := by
  intro rot turn
  exact fun (e : Edge) => by
    unfold turn
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    simp [rot,isDiag,and_comm]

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
theorem opp_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := by
  intro rot turn
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7R1.turn_mk
  exact fun (e : Edge) => by
    change turn (mkEdge _ _) = oppDiag (mkEdge (rot e.1) (rot e.2))
    rw [turn_mk,opp_mk]
    exact mk_swap _ _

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
theorem rot_inj :
    let rot (p : Point) : Point := (-p.2, p.1)
    Function.Injective rot := by
  intro rot
  exact by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [rot, Prod.ext_iff, and_comm] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (v : Point), neighbors S (rot v) = (neighbors S v).image rot := by
  intro rot turn Closed Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7R1.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7R1.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @P7R1.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have rot_inj : Function.Injective rot := @P7R1.rot_inj
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (v : Point) => by
    ext u
    let w : Point := (u.2,-u.1)
    have rw' : rot w = u := by simp [w,rot]
    rw [←rw',neighbor_mk canon,←turn_mk,mem_turn hc (mkEdge v w) (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · rintro hm
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hm
      rwa [←rot_inj h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := by
  intro rot
  exact fun (d b : Point) (hd : d ≠ (0,0)) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [rot,branchDirs,Prod.ext_iff] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_witness :
    ∀ (S : Finset Edge) (e : Edge), e ∈ rawCandidates S ↔
        ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e := by
  exact fun (S : Finset Edge) (e : Edge) => by
    simp only [rawCandidates, Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,hh⟩
      split at hh
      · exact ⟨v,hv,by assumption,by simpa only [Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩
      · simp at hh
    · rintro ⟨v,hv,hd,hh⟩
      exact ⟨v,hv,by simpa only [hd,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := by
  intro rot turn Closed Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7R1.turn_mk
  have rot_inj : Function.Injective rot := @P7R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @P7R1.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @P7R1.dirs_turn
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (loops : ∀ e ∈ S, e.1 ≠ e.2) => by
    intro e he
    obtain ⟨v,hv,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : rot u ∈ neighbors S (rot v) := by
      rw [neighbors_turn hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (rot v)).card = 1 := by
      rw [neighbors_turn hc canon,Finset.card_image_of_injective _ rot_inj,hd]
    have hv' : rot v ∈ vertices S := (vertex_iff _ _).2 ⟨_,hu'⟩
    have huv : v ≠ u := by
      rintro rfl
      obtain ⟨f,hf,h|h⟩ := (neighbor_iff _ _ _).1 hu <;> exact loops f hf (h.1.trans h.2.symm)
    have hdiff : (v.1-u.1,v.2-u.2) ≠ (0,0) := by
      simp only [ne_eq,Prod.ext_iff] at huv ⊢
      grind
    have hh := dirs_turn _ _ hdiff hb
    apply (raw_witness _ _).2
    refine ⟨_,hv',hd',_,hu',rot b,?_,?_⟩
    · convert hh using 2; simp [rot]; omega
    · rw [turn_mk]
      simp [rot,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_canon :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := by
  intro Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7R1.canon_mk
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ rawCandidates S) => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (raw_witness _ _).1 h
    exact canon_mk _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @P7R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @P7R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @P7R1.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @P7R1.raw_canon
  exact fun {S : Finset Edge} (hc : Closed S) (hr : Closed (rawCandidates S)) => by
    intro e he
    obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
    · exact fun h => hn ((mem_turn hc _ (raw_canon he)).1 h)
    · rw [diag_turn,←opp_turn,mem_turn hc (oppDiag e) (canon_mk _ _)]
      exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @P7R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @P7R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @P7R1.opp_turn
  exact fun {S : Finset Edge} (hf : Closed (freeCandidates S)) => by
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rw [diag_turn,←opp_turn,mem_turn hf (oppDiag e) (canon_mk _ _)]
    exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_unit :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
        (_h : e ∈ rawCandidates S), UnitEdge e := by
  intro UnitEdge
  exact fun {S : Finset Edge} (hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 h
    obtain ⟨f,hf,h⟩ := (neighbor_iff _ _ _).1 hu
    have hf' := hs _ hf
    have hbds : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
      unfold UnitEdge at hf'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have valid : -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 ∧ (b.1 ≠ 0 ∨ b.2 ≠ 0) := by
      by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
        simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega
    rcases mk_cases v (v.1+b.1,v.2+b.2) with hh|hh <;>
      rw [hh] <;> simp only [UnitEdge,ne_eq,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_raw :
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ addedEdges S), e ∈ rawCandidates S := by
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have raw_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @P7R1.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @P7R1.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @P7R1.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @P7R1.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @P7R1.raw_unit
  exact fun {S : Finset Edge} (hs : Invariants S) => by
    obtain ⟨hc,hcan,hu⟩ := hs
    exact ⟨added_closed (free_closed hc (raw_closed hc hcan (fun e he => (hu e he).2.2.2.2))),
      fun _ he => raw_canon (added_raw he),fun _ he => raw_unit hu (added_raw he)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ (n : ℕ), Invariants (structureAt n) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7R1.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @P7R1.added_invariants
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,Invariants,Closed]
      rcases n with _|n
      · change Closed initialCross ∧ (∀ e ∈ initialCross, Canonical e) ∧ ∀ e ∈ initialCross, UnitEdge e
        constructor
        · intro e he
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl|rfl|rfl|rfl <;> decide
        constructor <;> intro e he <;>
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he <;>
          rcases he with rfl|rfl|rfl|rfl <;> first | exact canon_mk _ _ | (unfold UnitEdge; decide)
      · obtain ⟨hc,hcan,hu⟩ := ih (n+1) (by omega)
        obtain ⟨hac,hacan,hau⟩ := added_invariants ⟨hc,hcan,hu⟩
        change Invariants (structureAt (n+1) ∪ addedEdges (structureAt (n+1)))
        refine ⟨?_,?_,?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with he|he
          · exact Finset.mem_union_left _ (hc _ he)
          · exact Finset.mem_union_right _ (hac _ he)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hcan e) (hacan e)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hu e) (hau e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirror_twice :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := by
  intro mirror
  exact fun (b : Bool) (p : Point) => by
    cases b <;> simp [mirror]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirrored_mk :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := by
  intro mirror mirrored
  exact fun (b : Bool) (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [mirrored,h]
    · simp [mirrored,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_mirrored :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := by
  intro Canonical EdgeMapClosed mirror mirrored
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @P7R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @P7R1.mirrored_mk
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (he : Canonical e) => by
    refine ⟨fun h => ?_,hc _⟩
    have hh := hc _ h
    change mirrored b (mkEdge (mirror b e.1) (mirror b e.2)) ∈ S at hh
    rwa [mirrored_mk,mirror_twice,mirror_twice,he] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7R1.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @P7R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @P7R1.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @P7R1.mem_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) (v : Point) => by
    ext u
    let w := mirror b u
    have hw : mirror b w = u := mirror_twice b u
    rw [←hw,neighbor_mk canon,←mirrored_mk,mem_mirrored hc _ (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨z,hz,hh⟩ := Finset.mem_image.mp h
      have h' := congrArg (mirror b) hh
      rw [mirror_twice,mirror_twice] at h'
      rwa [←h']

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := by
  intro mirror
  exact fun (t : Bool) (d b : Point) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    cases t <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [mirror,branchDirs] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @P7R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @P7R1.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @P7R1.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @P7R1.dirs_mirror
  exact fun {t : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror t) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    intro e he
    obtain ⟨v,_,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : mirror t u ∈ neighbors S (mirror t v) := by
      rw [neighbors_mirror hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (mirror t v)).card = 1 := by
      rw [neighbors_mirror hc canon,Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice t)),hd]
    have hh := dirs_mirror t _ _ hb
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hu'⟩,hd',_,hu',mirror t b,?_,?_⟩
    · cases t <;> convert hh using 2 <;> simp [mirror] <;> omega
    · change _ = mirrored t _
      rw [mirrored_mk]
      cases t <;> simp [mirror,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := by
  intro mirror mirrored
  exact fun (b : Bool) (e : Edge) => by
    unfold mirrored
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [mirror,isDiag]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := by
  intro mirror mirrored
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @P7R1.mirrored_mk
  exact fun (b : Bool) (e : Edge) => by
    change mirrored b (mkEdge _ _) = oppDiag (mkEdge (mirror b e.1) (mirror b e.2))
    rw [mirrored_mk,opp_mk]
    cases b <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7R1.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @P7R1.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @P7R1.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @P7R1.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @P7R1.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @P7R1.opp_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    have hr := raw_mirror hc canon
    have hf : EdgeMapClosed (mirror b) (freeCandidates S) := by
      intro e he
      obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
      change mirrored b e ∈ freeCandidates S
      refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
      · exact fun h => hn ((mem_mirrored hc _ (raw_canon he)).1 h)
      · rwa [diag_mirrored,←opp_mirrored,mem_mirrored hc (oppDiag e) (canon_mk _ _)]
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    change mirrored b e ∈ addedEdges S
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rwa [diag_mirrored,←opp_mirrored,mem_mirrored hf (oppDiag e) (canon_mk _ _)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_reflection :
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := by
  intro EdgeMapClosed mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @P7R1.added_mirror
  exact fun (b : Bool) (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,EdgeMapClosed]
      rcases n with _|n
      · change EdgeMapClosed (mirror b) initialCross
        intro e he
        simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> cases b <;> decide
      · have hc := ih (n+1) (by omega)
        have can := (structure_invariants (n+1)).2.1
        intro e he
        rcases Finset.mem_union.mp he with he|he
        · exact Finset.mem_union_left _ (hc _ he)
        · exact Finset.mem_union_right _ (added_mirror hc can _ he)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) := by
  exact fun {p q t u : Point} (h : mkEdge p q = mkEdge t u) => by
    rcases mk_cases p q with hh|hh <;> rcases mk_cases t u with h'|h' <;>
      rw [hh,h'] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem unit_neighbor :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
        {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
  intro UnitEdge
  exact fun {S : Finset Edge} (h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (hv : u ∈ neighbors S v) => by
    obtain ⟨e,he,hp⟩ := (neighbor_iff _ _ _).1 hv
    have hh := h _ he
    unfold UnitEdge at hh
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem direction_bounds :
    ∀ {v u b : Point}
        (_lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 := by
  exact fun {v u b : Point}
      (lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
      simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bound_next :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := by
  intro peak FrontBound
  exact fun {n : ℕ} {v u b : Point} (hv : FrontBound n v u)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (width : b.1 ≤ 1) => by
    obtain ⟨lim,front⟩ := hv
    unfold FrontBound
    simp only [Nat.cast_add,Nat.cast_one]
    refine ⟨by omega,fun eq => ?_⟩
    have f : v.1 = n := by omega
    have bx : b.1 = 1 := by omega
    obtain ⟨hy,par,ux,shape,tip⟩ := front f
    have dx : v.1-u.1=1 := by omega
    split at shape
    next ev =>
      simp [branchDirs,dx,shape] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega
    next ev =>
      have ny : v.2-u.2 ≠ 0 := by omega
      simp [branchDirs,dx,ny] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bounds_at :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := by
  intro peak FrontBound
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @P7R1.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @P7R1.bound_next
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,neighbors]
      rcases n with _|n
      · intro p q h
        obtain ⟨e,he,h⟩ := (neighbor_iff _ _ _).1 h
        simp only [structureAt,initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          unfold FrontBound peak <;> decide
      · let t := n+1
        have hold := ih t (by dsimp [t]; omega)
        intro p q h
        obtain ⟨e,he,hpair⟩ := (neighbor_iff _ _ _).1 h
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he|he
        · have hbefore := hold p q ((neighbor_iff _ _ _).2 ⟨_,he,hpair⟩)
          refine ⟨by have := hbefore.1; dsimp [t] at *; omega,?_⟩
          intro eq
          have := hbefore.1
          dsimp [t] at *
          omega
        · obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have hv := hold v u hu
          have wh := (direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) hb).2.1
          let z : Point := (v.1+b.1,v.2+b.2)
          have hz : FrontBound (t+1) z v := bound_next hv hb wh
          have hvz : FrontBound (t+1) v z := by
            have hl := hv.1
            constructor <;> dsimp [t] at * <;> omega
          rcases mk_cases v z with hh|hh <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at hpair <;>
            rw [hh] at hpair <;> rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact hz | exact hvz

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_bound :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := by
  intro peak
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @P7R1.bounds_at
  exact fun {p : Point} {n : ℕ} (hp : p ∈ vertices (structureAt n)) => by
    obtain ⟨u,hu⟩ := (vertex_iff _ _).1 hp
    obtain ⟨hx,hf⟩ := bounds_at n p u hu
    exact ⟨hx,fun h => ⟨(hf h).1,(hf h).2.1⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem tip_neighbors :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := by
  intro peak frontPoint frontPrev
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @P7R1.bounds_at
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n) => by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have hh := ((bounds_at n _ _ h).2 rfl)
      exact Prod.ext hh.2.2.1 (hh.2.2.2.2 rfl)
    · rintro rfl
      exact (neighbor_mk (structure_invariants n).2.1 _ _).2 hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_from_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := by
  intro peak frontPoint frontPrev
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @P7R1.tip_neighbors
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)) => by
    have hq := tip_neighbors hp
    have hn : frontPrev n ∈ neighbors (structureAt n) (frontPoint n) := by simp [hq]
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hn⟩,by simp [hq],_,hn,_,?_,rfl⟩
    simpa [frontPoint,frontPrev] using hb

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem edge_absent :
    ∀ {n : ℕ} {p q : Point} (_h : q ∉ vertices (structureAt n)), mkEdge p q ∉ structureAt n := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  exact fun {n : ℕ} {p q : Point} (h : q ∉ vertices (structureAt n)) => by
    intro he
    apply h
    apply (vertex_iff _ _).2
    refine ⟨p,(neighbor_mk (structure_invariants n).2.1 _ _).2 ?_⟩
    rwa [mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_absent :
    ∀ {S : Finset Edge} {p q : Point} (_hp : p ∉ vertices S) (_hq : q ∉ vertices S), mkEdge p q ∉ rawCandidates S := by
  exact fun {S : Finset Edge} {p q : Point} (hp : p ∉ vertices S) (hq : q ∉ vertices S) => by
    intro he
    obtain ⟨v,hv,_,_,_,b,_,eq⟩ := (raw_witness _ _).1 he
    rcases in_mk_edge eq with hh|hh
    · exact hp (hh.1 ▸ hv)
    · exact hq (hh.1 ▸ hv)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diagonal_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @P7R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @P7R1.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (odd : n%2 ≠ 0) (s : ℤ) (hs : s=1 ∨ s= -1) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s)
    have hb : (1,s) ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have he : peak n - ((n:ℤ)-1)/2 = 0 := by unfold peak; omega
      simpa [branchDirs,he] using hs
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hb
    have right (y : ℤ) : ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
      intro h
      have hx := (vertex_bound h).1
      dsimp at hx
      omega
    have across : ((n:ℤ),peak n+s) ∉ vertices (structureAt n) := by
      intro h
      have hx := ((vertex_bound h).2 rfl).2
      dsimp only at hx
      omega
    have id : oppDiag e = mkEdge ((n:ℤ),peak n+s) ((n:ℤ)+1,peak n) := opp_mk _ _
    have hfree : e ∈ freeCandidates (structureAt n) := by
      refine Finset.mem_filter.mpr ⟨hr,edge_absent (right _),?_⟩
      rintro ⟨_,ho⟩
      rw [id] at ho
      exact edge_absent (right _) ho
    refine Finset.mem_filter.mpr ⟨hfree,?_⟩
    rintro ⟨_,ho⟩
    change oppDiag e ∈ freeCandidates (structureAt n) at ho
    rw [id] at ho
    exact raw_absent across (right _) (Finset.mem_filter.mp ho).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem axial_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @P7R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @P7R1.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (even : n%2 = 0) (b : Point) (hb : b=(1,0) ∨ b=(0,1)) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2)
    have hd : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have ho : peak n - ((n:ℤ)-1)/2 = 1 := by unfold peak; omega
      simpa [branchDirs,ho] using hb
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hd
    have dn : isDiag e = false := by
      dsimp only [e]
      rw [diag_mk]
      rcases hb with rfl|rfl <;> simp [frontPoint]
    have noVertex : ((n:ℤ)+b.1,peak n+b.2) ∉ vertices (structureAt n) := by
      intro h
      have lim := vertex_bound h
      rcases hb with rfl|rfl <;> simp at lim
    have hf : e ∈ freeCandidates (structureAt n) := Finset.mem_filter.mpr ⟨hr,edge_absent noVertex,by simp [dn]⟩
    change e ∈ addedEdges (structureAt n)
    exact Finset.mem_filter.mpr ⟨hf,by simp [dn]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem peak_link :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := by
  intro peak frontPoint frontPrev
  have diagonal_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @P7R1.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @P7R1.axial_tip
  exact fun (n : ℕ) (hn : 1 ≤ n) => by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ t =>
        have h0 := ih (by omega)
        let m := t+1
        change mkEdge (frontPoint (m+1)) (frontPrev (m+1)) ∈ structureAt m ∪ addedEdges (structureAt m)
        apply Finset.mem_union_right
        rw [mk_swap]
        have hprev : frontPrev (m+1) = frontPoint m := by
          apply Prod.ext <;> simp [frontPrev, frontPoint, peak]
        rw [hprev]
        by_cases he : m%2 ≠ 0
        · convert diagonal_tip h0 he 1 (Or.inl rfl) using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega
        · have hh := axial_tip h0 (by omega) (1,0) (Or.inl rfl)
          convert hh using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_dirs :
    ∀ {n : ℕ} {z d : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)), (1,d) ∈ branchDirs ((n:ℤ)-u.1,z-u.2) ↔
          (if n%2=0 then d=0 else d= -1 ∨ d=1) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @P7R1.bounds_at
  exact fun {n : ℕ} {z d : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)) => by
    have h := ((bounds_at n _ _ hu).2 rfl)
    obtain ⟨_,_,ux,shape,_⟩ := h
    dsimp only at ux shape
    have dx : (n:ℤ)-u.1=1 := by omega
    rw [dx]
    split at shape
    next odd =>
      have dy : z-u.2 = 0 := by omega
      simp [branchDirs,dy,odd,or_comm]
    next even =>
      have dy : z-u.2 ≠ 0 := by omega
      have ev : n%2=0 := by omega
      simp [branchDirs,dy,ev]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem right_absent :
    ∀ (n : ℕ) (y : ℤ), ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @P7R1.vertex_bound
  exact fun (n : ℕ) (y : ℤ) => by
    intro h
    have ht := (vertex_bound h).1
    dsimp only at ht
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  exact fun {n : ℕ} (hn : 1 ≤ n) => by
    cases n <;> first | omega | rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outgoing_column_added :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
        (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := by
  intro ColumnLeaf
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @P7R1.vertex_bound
  exact fun {n : ℕ} {z y : ℤ} (leaf : ColumnLeaf n z)
      (step : if n%2=0 then y=z else y=z-1 ∨ y=z+1) => by
    let e := mkEdge ((n:ℤ),z) ((n:ℤ)+1,y)
    obtain ⟨u, only⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) ((n:ℤ),z) := by simp [only]
    have hv : ((n:ℤ),z) ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hd := (column_dirs (d := y-z) hu).2 (by by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at step ⊢ <;> omega)
    have raw : e ∈ rawCandidates (structureAt n) := by
      apply (raw_witness _ _).2
      exact ⟨_,hv,leaf,u,hu,(1,y-z),hd,by simp [e]⟩
    have other : oppDiag e = mkEdge ((n:ℤ),y) ((n:ℤ)+1,z) := opp_mk _ _
    have free : e ∈ freeCandidates (structureAt n) := by
      apply Finset.mem_filter.mpr
      refine ⟨raw,edge_absent (right_absent n y),?_⟩
      rintro ⟨_, h⟩
      exact edge_absent (right_absent n z) (other ▸ h)
    change e ∈ addedEdges (structureAt n)
    apply Finset.mem_filter.mpr
    refine ⟨free,?_⟩
    rintro ⟨diag, h⟩
    rw [other] at h
    have different : z ≠ y := by simpa [e,diag_mk] using diag
    have across : ((n:ℤ),y) ∉ vertices (structureAt n) := by
      intro hy
      have hz' := ((vertex_bound hv).2 rfl).2
      have hy' := ((vertex_bound hy).2 rfl).2
      dsimp only at hz' hy'
      split at step <;> omega
    exact raw_absent across (right_absent n z) (Finset.mem_filter.mp h).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_neighbors :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := by
  intro ColumnLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @P7R1.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @P7R1.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @P7R1.outgoing_column_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (y : ℤ) (v : Point) => by
    rw [neighbor_mk (structure_invariants _).2.1, mk_swap, structure_next hn, Finset.mem_union]
    constructor
    · rintro (old | new)
      · exact False.elim (edge_absent (right_absent n y) old)
      obtain ⟨s, hs, leaf, u, hu, b, dir, eq⟩ := (raw_witness _ _).1 (added_raw new)
      have bound := (vertex_bound hs).1
      have width := (direction_bounds (unit_neighbor (structure_invariants n).2.2 hu) dir).2.1
      rcases in_mk_edge eq with ⟨rfl, target⟩ | ⟨bad, _⟩
      · have tx := congrArg Prod.fst target
        have ty := congrArg Prod.snd target
        dsimp only at tx ty
        have sx : s.1=(n:ℤ) := by omega
        have bx : b.1=1 := by omega
        refine ⟨s.2, Prod.ext sx rfl, ?_, ?_⟩
        · change (neighbors (structureAt n) ((n:ℤ),s.2)).card = 1
          rwa [← sx]
        · have dir' : (1,b.2) ∈ branchDirs ((n:ℤ)-u.1,s.2-u.2) := by rwa [← sx, ← bx]
          have hu' : u ∈ neighbors (structureAt n) ((n:ℤ),s.2) := by rwa [← sx]
          have d := (column_dirs hu').1 dir'
          by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at d ⊢ <;> omega
      · rw [bad] at hs
        exact False.elim (right_absent n y hs)
    · rintro ⟨z,rfl,leaf,step⟩
      exact Or.inr (outgoing_column_added leaf step)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := by
  intro bit
  exact fun (y : ℤ) => rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => rfl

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
theorem bit_at_power :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := by
  intro bit
  have bit_zero : ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := @P7R1.bit_zero
  have bit_succ : ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := @P7R1.bit_succ
  exact fun (j : ℕ) (y : ℤ) => by
    have h := power_step bit bit_succ j 0 y
    simp only [zero_add, bit_zero] at h
    have positive : (0 : ℤ) < 2^j := pow_pos (by decide) _
    rw [h]
    split_ifs <;> first | decide | omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ_ne_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
          (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => by
    have law : ∀ a b : ZMod 2, a+b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by decide
    exact law _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_next :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
          (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := by
  intro ColumnLeaf ColumnNeighborLaw
  exact fun {n : ℕ} (law : ColumnNeighborLaw n) (y : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) ((n:ℤ)+1,y)
    change N.card = 1 ↔ _
    by_cases even : n%2 = 0
    · rw [if_pos even]
      have mem (v : Point) : v ∈ N ↔ v = ((n:ℤ),y) ∧ ColumnLeaf n y := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp [even]
      by_cases l : ColumnLeaf n y
      · have e : N = {((n:ℤ),y)} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]
    · rw [if_neg even]
      let a : Point := (n,y-1)
      let b : Point := (n,y+1)
      have distinct : a ≠ b := by
        intro h
        have hh := congrArg Prod.snd h
        dsimp [a,b] at hh
        omega
      have mem (v : Point) : v ∈ N ↔
          (v=a ∧ ColumnLeaf n (y-1)) ∨ (v=b ∧ ColumnLeaf n (y+1)) := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp only [even, if_false]
        constructor
        · rintro ⟨z,rfl,l,h|h⟩
          · have zz : z = y+1 := by omega
            exact Or.inr ⟨by rw [zz],zz ▸ l⟩
          · have zz : z = y-1 := by omega
            exact Or.inl ⟨by rw [zz],zz ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨y-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨y+1,rfl,l,Or.inl (by omega)⟩
      have e : N = (if ColumnLeaf n (y-1) then {a} else ∅) ∪
          (if ColumnLeaf n (y+1) then {b} else ∅) := by
        ext v
        by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;> simp [mem,l,r]
      rw [e]
      by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;>
        simp [l,r,Xor,distinct]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_one :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := by
  intro ColumnLeaf
  exact fun (y : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro leaf
      change (neighbors (structureAt 1) (1,y)).card=1 at leaf
      have ne : (neighbors (structureAt 1) (1,y)).Nonempty := Finset.card_pos.mp (by omega)
      have v := (vertex_iff (structureAt 1) (1,y)).2 ne
      rw [vertices_one] at v
      simpa using v
    · rintro rfl
      unfold ColumnLeaf
      decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_iff_bit :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := by
  intro ColumnLeaf bit ColumnNeighborLaw
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @P7R1.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @P7R1.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @P7R1.columnLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base => intro y; simp [columnLeaf_one,bit]
    | succ n hn ih =>
      intro y
      rw [columnLeaf_next (laws n hn)]
      by_cases h : n % 2 = 0
      · rw [if_pos h,show (n+1)/2=n/2 by omega,ih]
      · rw [if_neg h,show (n+1)/2=n/2+1 by omega,bit_succ_ne_zero]
        simp only [Xor,ih,not_not]
        tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
        {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf ColumnNeighborLaw
  let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @P7R1.bit_at_power
  have columnLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := @P7R1.columnLeaf_iff_bit
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have positive : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    rw [columnLeaf_iff_bit laws positive, pow_succ, Nat.mul_div_cancel _ (by decide : 0<2),
      bit_at_power]
    change (if y = -(2:ℤ)^j ∨ y = (2:ℤ)^j then (1:ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outer_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf
  let ColumnNeighborLaw (n : ℕ) : Prop :=
    ∀ (y : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
  have column_neighbors : ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := @P7R1.column_neighbors
  have columnLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @P7R1.columnLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => columnLeaf_dyadic (fun _ hn => column_neighbors hn) hk y

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_of_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := by
  intro Proposes
  exact fun {S v e} (h : Proposes S v e) => by
    obtain ⟨hh,u,hu,b,hb,h⟩ := h
    exact (raw_witness _ _).2 ⟨v,(vertex_iff _ _).2 ⟨u,hu⟩,hh,u,hu,b,hb,h⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exists_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := by
  intro Proposes
  exact fun {S e} (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,hf⟩ := (raw_witness _ _).1 h
    exact ⟨v,hf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem local_turn :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
        color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := by
  intro UnitEdge color nextColor
  exact fun {v u b : Point} (hv : UnitEdge (mkEdge v u))
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 ∧ v ≠ u := by
      rcases mk_cases v u with he|he <;> rw [he] at hv <;>
        simp only [UnitEdge,ne_eq,Prod.ext_iff] at hv ⊢ <;> omega
    rw [diag_mk,diag_mk]
    by_cases hx : v.1 = u.1 <;> by_cases hy : v.2 = u.2 <;>
      simp_all [branchDirs,sub_eq_zero] <;> rcases hb with rfl|rfl <;>
      simp_all [color,nextColor,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_origin :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
          color v = c ∧ color z = nextColor t c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @P7R1.local_turn
  exact fun {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (prop : Proposes S v e) (he : e ∈ freeCandidates S) => by
    have fresh := age v e prop he
    obtain ⟨_,u,hu,b,hb,rfl⟩ := prop
    obtain ⟨ht,hc⟩ := prof v fresh u hu
    have hu' := (neighbor_mk inv.2.1 v u).1 hu
    have turn := local_turn (inv.2.2 _ hu') hb
    rw [ht,hc] at turn
    exact ⟨_,rfl,(vertex_iff _ _).2 ⟨u,hu⟩,turn.1,hc,turn.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_source_color :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @P7R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @P7R1.free_origin
  exact fun {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (he : e ∈ freeCandidates S) (hd : isDiag e = true) => by
    obtain ⟨v,hv⟩ := exists_proposes (Finset.mem_filter.mp he).1
    obtain ⟨z,rfl,_,ht,hv,hz⟩ := free_origin inv age prof hv he
    cases t <;> simp_all [nextColor]
    rcases mk_cases v z with h|h <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := by
  intro UnitEdge color
  exact fun {e : Edge} (unit : UnitEdge e) (diag : isDiag e = true) => by
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag
    unfold UnitEdge at unit
    unfold oppDiag
    rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with h|h <;>
      rw [h] <;> dsimp [color] <;> omega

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
theorem free_eq_added :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @P7R1.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @P7R1.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @P7R1.opposite_changes_color
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    ext e
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    intro he
    refine Finset.mem_filter.mpr ⟨he,?_⟩
    rintro ⟨hd,hcross⟩
    have hu := raw_unit inv.2.2 (Finset.mem_filter.mp he).1
    have hc := diag_source_color inv age prof he hd
    have hc' := diag_source_color inv age prof hcross (opposite_is_diagonal hd)
    exact opposite_changes_color hu hd (hc'.trans hc.symm)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_profile :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @P7R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @P7R1.free_origin
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    intro p hp q hq
    obtain ⟨e,he,hpq⟩ := (neighbor_iff _ _ _).1 hq
    rcases Finset.mem_union.mp he with he|he
    · exact False.elim (hp ((vertex_iff _ _).2 ⟨q,(neighbor_iff _ _ _).2 ⟨e,he,hpq⟩⟩))
    have hfree := (Finset.mem_filter.mp he).1
    obtain ⟨v,hv⟩ := exists_proposes (added_raw he)
    obtain ⟨z,rfl,hv,ht,_,hz⟩ := free_origin inv age prof hv hfree
    rcases mk_cases v z with hh|hh <;> rw [hh] at hpq <;>
      rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first
      | exact False.elim (hp hv)
      | exact ⟨(congrArg isDiag (mk_swap _ _)).trans ht,hz⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_step :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := by
  intro Proposes AllFreeFresh
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @P7R1.raw_of_proposes
  exact fun {S : Finset Edge} (accepted : addedEdges S = freeCandidates S) => by
    intro v e proposal free old
    have inStep : S ⊆ step S := Finset.subset_union_left
    have inclusion : neighbors S v ⊆ neighbors (step S) v := by
      intro u hu
      obtain ⟨f, hf, ends⟩ := (neighbor_iff S v u).1 hu
      exact (neighbor_iff (step S) v u).2 ⟨f, inStep hf, ends⟩
    have positive := Finset.card_pos.mpr ((vertex_iff S v).1 old)
    have eqNeighbors : neighbors S v = neighbors (step S) v :=
      Finset.eq_of_subset_of_card_le inclusion (proposal.1 ▸ positive)
    have earlier : Proposes S v e := by
      unfold Proposes at proposal ⊢
      rwa [eqNeighbors]
    obtain ⟨_, absent, clear⟩ := Finset.mem_filter.mp free
    have wasFree : e ∈ freeCandidates S := by
      exact Finset.mem_filter.mpr ⟨raw_of_proposes earlier, fun h => absent (inStep h),
        fun h => clear ⟨h.1, inStep h.2⟩⟩
    exact absent (Finset.mem_union_right S (accepted.symm ▸ wasFree))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem seed_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    Profile (structureAt 2) (structureAt 1) true 1 := by
  intro color Profile
  exact by
    have check : ∀ v ∈ vertices (structureAt 2) \ vertices (structureAt 1),
        ∀ u ∈ neighbors (structureAt 2) v,
          isDiag (mkEdge v u) = true ∧ color v = 1 := by decide +kernel
    intro v fresh u hu
    have seen := (vertex_iff (structureAt 2) v).2 ⟨u, hu⟩
    exact check v (Finset.mem_sdiff.mpr ⟨seen, fresh⟩) u hu

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_orientation :
    ∀ (n : ℕ), Bool.not (decide (n % 2 = 0)) = decide ((n + 1) % 2 = 0) := by
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (n + 1) % 2 = 0 := by omega
      simp [he, ho]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_color_formula :
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
          ((((n + 2) / 2 : ℕ) : ℤ) % 2) := by
  intro nextColor
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · simp only [nextColor, he, decide_true, if_true]
      omega
    · simp only [nextColor, he, decide_false, Bool.false_eq_true, if_false]
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stages_from_two :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
        Profile (structureAt (k + 2)) (structureAt (k + 1))
          (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Proposes AllFreeFresh Profile
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @P7R1.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @P7R1.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @P7R1.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @P7R1.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @P7R1.next_color_formula
  exact fun (k : ℕ) => by
    induction k with
    | zero =>
      exact ⟨fresh_step (S := structureAt 1) (by decide +kernel), seed_profile⟩
    | succ k ih =>
      have inv := structure_invariants (k + 2)
      have profile := next_profile inv ih.1 ih.2
      rw [next_orientation, next_color_formula] at profile
      exact ⟨fresh_step (free_eq_added inv ih.1 ih.2), profile⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_age :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := by
  intro Proposes AllFreeFresh
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @P7R1.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
          ((((n + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Profile
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @P7R1.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem no_same_stage_cross :
    ∀ (n : ℕ), addedEdges (structureAt n) = freeCandidates (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @P7R1.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @P7R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @P7R1.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem anchored_mk_injective :
    ∀ (v : Point), Function.Injective (mkEdge v) := by
  exact fun (v : Point) => by
    intro x y h
    rcases mk_cases v x with hx|hx <;> rcases mk_cases v y with hy|hy <;>
      rw [hx,hy] at h <;> simp only [Prod.mk.injEq] at h <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem leafBranches_card :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ {S : Finset Edge} {v : Point} (_hd : (neighbors S v).card = 1)
        (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), (leafBranches S v).card = 2 := by
  intro leafBranches
  exact fun {S : Finset Edge} {v : Point} (hd : (neighbors S v).card = 1)
      (diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2) => by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hd
    obtain ⟨dx, dy⟩ := diag u (by simp [hu])
    have different : mkEdge v (v.1 + (v.1-u.1),v.2) ≠ mkEdge v (v.1,v.2 + (v.2-u.2)) := by
      intro eq
      have h := congrArg Prod.fst (anchored_mk_injective v eq)
      dsimp only at h
      omega
    simp [leafBranches, hu, branchDirs, sub_ne_zero.mpr dx, sub_ne_zero.mpr dy, different]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem leafBranches_added :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ {S : Finset Edge} {v : Point} (_hv : v ∈ vertices S)
        (_hd : (neighbors S v).card = 1) (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), leafBranches S v ⊆ addedEdges S := by
  intro leafBranches
  exact fun {S : Finset Edge} {v : Point} (hv : v ∈ vertices S)
      (hd : (neighbors S v).card = 1) (diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2) => by
    intro e he
    simp only [leafBranches, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at he
    obtain ⟨u,hu,b,hb,rfl⟩ := he
    have raw := (raw_witness _ _).2 ⟨v,hv,hd,u,hu,b,hb,rfl⟩
    obtain ⟨dx,dy⟩ := diag u hu
    have axis : v.1 = v.1 + b.1 ∨ v.2 = v.2 + b.2 := by
      simp [branchDirs, sub_ne_zero.mpr dx, sub_ne_zero.mpr dy] at hb
      rcases hb with rfl|rfl <;> simp
    have fresh : mkEdge v (v.1 + b.1,v.2 + b.2) ∉ S := by
      intro existing
      have next : (v.1 + b.1,v.2 + b.2) ∈ neighbors S v := by
        apply (neighbor_iff _ _ _).2
        refine ⟨_,existing,?_⟩
        rcases mk_cases v (v.1 + b.1,v.2 + b.2) with h|h <;> simp [h]
      exact axis.elim (diag _ next).1 (diag _ next).2
    have axial : isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = false := by
      rw [diag_mk]
      rcases axis with h|h <;> simp [← h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨raw, fresh, by simp [axial]⟩, by simp [axial]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_freshLeaves :
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := by
  intro freshLeaves
  exact fun {S old : Finset Edge} {v : Point} => by
    simp [freshLeaves, and_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem incoming_diagonal :
    ∀ {v u : Point} (_hd : isDiag (mkEdge v u) = true), v.1 ≠ u.1 ∧ v.2 ≠ u.2 := by
  exact fun {v u : Point} (hd : isDiag (mkEdge v u) = true) => by
    rcases mk_cases v u with h|h <;> simpa [h, isDiag, ne_comm] using hd

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem branch_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {S : Finset Edge} (_unit : ∀ e ∈ S, UnitEdge e)
        {v u b : Point} (_hu : u ∈ neighbors S v) (_hd : isDiag (mkEdge v u) = true)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), color (v.1+b.1,v.2+b.2) ≠ color v := by
  intro UnitEdge color
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @P7R1.unit_neighbor
  exact fun {S : Finset Edge} (unit : ∀ e ∈ S, UnitEdge e)
      {v u b : Point} (hu : u ∈ neighbors S v) (hd : isDiag (mkEdge v u) = true)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim := unit_neighbor unit hu
    obtain ⟨hx,hy⟩ := incoming_diagonal hd
    have dx : v.1-u.1 ≠ 0 := by omega
    have dy : v.2-u.2 ≠ 0 := by omega
    simp [branchDirs,dx,dy] at hb
    rcases hb with rfl|rfl <;> unfold color <;> dsimp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem branch_witness :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
          mkEdge v (v.1+b.1,v.2+b.2) = e := by
  intro leafBranches
  exact fun (S : Finset Edge) (v : Point) (e : Edge) => by
    simp only [leafBranches, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_branches_pairwise_disjoint :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_unit : ∀ e ∈ S, UnitEdge e) (_phase : Profile S old true c), ((freshLeaves S old : Finset Point) : Set Point).PairwiseDisjoint (leafBranches S) := by
  intro UnitEdge color Profile leafBranches freshLeaves
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have branch_changes_color : ∀ {S : Finset Edge} (_unit : ∀ e ∈ S, UnitEdge e)
      {v u b : Point} (_hu : u ∈ neighbors S v) (_hd : isDiag (mkEdge v u) = true)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), color (v.1+b.1,v.2+b.2) ≠ color v := @P7R1.branch_changes_color
  have branch_witness : ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
        mkEdge v (v.1+b.1,v.2+b.2) = e := @P7R1.branch_witness
  exact fun {S old : Finset Edge} {c : ℤ}
      (unit : ∀ e ∈ S, UnitEdge e) (phase : Profile S old true c) => by
    intro v hfv w hfw vw
    apply Finset.disjoint_left.mpr
    intro e ev ew
    obtain ⟨u,hu,b,hb,eb⟩ := (branch_witness _ _ _).mp ev
    obtain ⟨t,ht,d,_,ed⟩ := (branch_witness _ _ _).mp ew
    obtain ⟨hd,hvcolor⟩ := phase v (mem_freshLeaves.mp hfv).2.1 u hu
    have hwcolor := (phase w (mem_freshLeaves.mp hfw).2.1 t ht).2
    have flip := branch_changes_color unit hu hd hb
    rcases in_mk_edge (eb.trans ed.symm) with eq|eq
    · exact vw eq.1
    · exact flip (by rw [eq.2, hvcolor, hwcolor])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_eq_fresh_branches :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_sources : AllFreeFresh S old) (_phase : Profile S old true c), addedEdges S = (freshLeaves S old).biUnion (leafBranches S) := by
  intro color Proposes AllFreeFresh Profile leafBranches freshLeaves
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @P7R1.exists_proposes
  have leafBranches_added : ∀ {S : Finset Edge} {v : Point} (_hv : v ∈ vertices S)
      (_hd : (neighbors S v).card = 1) (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), leafBranches S v ⊆ addedEdges S := @P7R1.leafBranches_added
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have branch_witness : ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
        mkEdge v (v.1+b.1,v.2+b.2) = e := @P7R1.branch_witness
  exact fun {S old : Finset Edge} {c : ℤ}
      (sources : AllFreeFresh S old) (phase : Profile S old true c) => by
    ext e
    constructor
    · intro he
      have hf : e ∈ freeCandidates S := (Finset.mem_filter.mp he).1
      obtain ⟨v,prop⟩ := exists_proposes (added_raw he)
      have hv := sources v e prop hf
      obtain ⟨degree,h⟩ := prop
      have witness := h
      obtain ⟨u,hu,_⟩ := witness
      exact Finset.mem_biUnion.mpr ⟨v,mem_freshLeaves.mpr
        ⟨(vertex_iff _ _).mpr ⟨u,hu⟩,hv,degree⟩,(branch_witness _ _ _).mpr h⟩
    · intro he
      obtain ⟨v,hv,h⟩ := Finset.mem_biUnion.mp he
      obtain ⟨vertex,new,degree⟩ := mem_freshLeaves.mp hv
      exact leafBranches_added vertex degree (fun u hu => incoming_diagonal (phase v new u hu).1) h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_card_of_diagonal_profile :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_unit : ∀ e ∈ S, UnitEdge e) (_sources : AllFreeFresh S old) (_phase : Profile S old true c), (addedEdges S).card = 2 * (freshLeaves S old).card := by
  intro UnitEdge color Proposes AllFreeFresh Profile freshLeaves
  let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
    (neighbors S v).biUnion fun u ↦
      (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
  have leafBranches_card : ∀ {S : Finset Edge} {v : Point} (_hd : (neighbors S v).card = 1)
      (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), (leafBranches S v).card = 2 := @P7R1.leafBranches_card
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have fresh_branches_pairwise_disjoint : ∀ {S old : Finset Edge} {c : ℤ}
      (_unit : ∀ e ∈ S, UnitEdge e) (_phase : Profile S old true c), ((freshLeaves S old : Finset Point) : Set Point).PairwiseDisjoint (leafBranches S) := @P7R1.fresh_branches_pairwise_disjoint
  have added_eq_fresh_branches : ∀ {S old : Finset Edge} {c : ℤ}
      (_sources : AllFreeFresh S old) (_phase : Profile S old true c), addedEdges S = (freshLeaves S old).biUnion (leafBranches S) := @P7R1.added_eq_fresh_branches
  exact fun {S old : Finset Edge} {c : ℤ}
      (unit : ∀ e ∈ S, UnitEdge e) (sources : AllFreeFresh S old) (phase : Profile S old true c) => by
    rw [added_eq_fresh_branches sources phase, Finset.card_biUnion (fresh_branches_pairwise_disjoint unit phase)]
    calc
      _ = ∑ _v ∈ freshLeaves S old, 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨_,new,degree⟩ := mem_freshLeaves.mp hv
        exact leafBranches_card degree (fun u hu => incoming_diagonal (phase v new u hu).1)
      _ = _ := by simp [Nat.mul_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_count_of_diagonal_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
        (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
        (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 2 * (freshLeaves (structureAt n) (structureAt (n-1))).card := by
  intro color Proposes AllFreeFresh Profile freshLeaves
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have added_card_of_diagonal_profile : ∀ {S old : Finset Edge} {c : ℤ}
      (_unit : ∀ e ∈ S, UnitEdge e) (_sources : AllFreeFresh S old) (_phase : Profile S old true c), (addedEdges S).card = 2 * (freshLeaves S old).card := @P7R1.added_card_of_diagonal_profile
  exact fun {n : ℕ} (hn : 2 ≤ n) {c : ℤ}
      (sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (phase : Profile (structureAt n) (structureAt (n-1)) true c) => by
    have ha : a (n+1) = (addedEdges (structureAt n)).card := by
      cases n with
      | zero => omega
      | succ n => rfl
    exact ha.trans (added_card_of_diagonal_profile (structure_invariants n).2.2 sources phase)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro rot
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @P7R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1]
    exact Finset.image_nonempty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @P7R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @P7R1.stage_reflection
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v]
    exact Finset.image_nonempty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), rot v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro rot freshLeaves
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have rot_inj : Function.Injective rot := @P7R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @P7R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have vertex_rot : ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @P7R1.vertex_rot
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_rot n v).mpr hv,fun h => old ((vertex_rot _ v).mp h),?_⟩
    rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
      Finset.card_image_of_injective _ rot_inj, degree]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), mirror true v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro mirror freshLeaves
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @P7R1.mirror_twice
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @P7R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @P7R1.stage_reflection
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have vertex_mirror : ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @P7R1.vertex_mirror
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_mirror n v).mpr hv,fun h => old ((vertex_mirror _ v).mp h),?_⟩
    rw [neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice true)), degree]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_subset :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips
  let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @P7R1.vertex_bound
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @P7R1.tip_neighbors
  have peak_link : ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := @P7R1.peak_link
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have fresh_rot : ∀ (n : ℕ) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), rot v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := @P7R1.fresh_rot
  have fresh_mirror : ∀ (n : ℕ) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), mirror true v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := @P7R1.fresh_mirror
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    have hg := tip_neighbors (peak_link n (by omega))
    have hv : frontPoint n ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
      refine mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨frontPrev n, by simp [hg]⟩,?_,by simp [hg]⟩
      intro old
      have bound := (vertex_bound old).1
      dsimp [frontPoint] at bound
      omega
    have hw := fresh_mirror n hv
    intro p hp
    simp only [frontierTips, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      repeat first | exact hv | exact hw | apply fresh_rot n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_card :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (_hn : 2 ≤ n), (frontierTips n).card = 8 := by
  intro rot mirror peak frontPoint frontierTips
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    simp only [frontierTips,frontPoint,peak,rot,mirror,neg_neg]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem sixteen_iff_fresh_tips :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
        (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
        (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 16 ↔ freshLeaves (structureAt n) (structureAt (n-1)) = frontierTips n := by
  intro rot mirror peak frontPoint color Proposes AllFreeFresh Profile freshLeaves frontierTips
  have stage_count_of_diagonal_profile : ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
      (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 2 * (freshLeaves (structureAt n) (structureAt (n-1))).card := @P7R1.stage_count_of_diagonal_profile
  have frontierTips_subset : ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := @P7R1.frontierTips_subset
  have frontierTips_card : ∀ (n : ℕ) (_hn : 2 ≤ n), (frontierTips n).card = 8 := @P7R1.frontierTips_card
  exact fun {n : ℕ} (hn : 2 ≤ n) {c : ℤ}
      (sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (phase : Profile (structureAt n) (structureAt (n-1)) true c) => by
    have cnt := stage_count_of_diagonal_profile hn sources phase
    have tips := frontierTips_card n hn
    constructor
    · intro eq
      exact (Finset.eq_of_subset_of_card_le (frontierTips_subset n hn) (by omega)).symm
    · intro eq
      rw [eq,tips] at cnt
      exact cnt

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_iff_no_other_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (k : ℕ) (_hk : 1 ≤ k), a (2^k+1) = 16 ↔
          freshLeaves (structureAt (2^k)) (structureAt (2^k-1)) ⊆ frontierTips (2^k) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @P7R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @P7R1.stage_profile
  have frontierTips_subset : ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := @P7R1.frontierTips_subset
  have sixteen_iff_fresh_tips : ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
      (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 16 ↔ freshLeaves (structureAt n) (structureAt (n-1)) = frontierTips n := @P7R1.sixteen_iff_fresh_tips
  exact fun (k : ℕ) (hk : 1 ≤ k) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hn : 2 ≤ (2:ℕ)^(j+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^j := by positivity
      omega
    have he : (2:ℕ)^(j+1) % 2 = 0 := by simp [pow_succ]
    have phase := stage_profile _ hn
    simp only [he, decide_true] at phase
    rw [sixteen_iff_fresh_tips hn (stage_age _ hn) phase]
    exact ⟨fun eq => eq.le, fun h => Finset.Subset.antisymm h (frontierTips_subset _ hn)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_coordinates :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
          ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
          ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := by
  intro rot mirror peak frontPoint frontierTips
  exact fun (n : ℕ) (x y : ℤ) => by
    simp only [frontierTips,frontPoint,mirror,rot,neg_neg,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_peak :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := by
  intro peak
  exact fun {k : ℕ} (hk : 1 ≤ k) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [peak,pow_succ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_boundary_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ {k : ℕ} (_hk : 1≤k) (x y : ℤ)
        (_degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
        (_face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)), (x,y) ∈ frontierTips (2^k) := by
  intro rot mirror peak frontPoint frontierTips
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
    (neighbors (structureAt n) ((n:ℤ),y)).card = 1
  have rot_inj : Function.Injective rot := @P7R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @P7R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have outer_dyadic : ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @P7R1.outer_dyadic
  have frontierTips_coordinates : ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
        ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
        ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := @P7R1.frontierTips_coordinates
  have dyadic_peak : ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := @P7R1.dyadic_peak
  exact fun {k : ℕ} (hk : 1≤k) (x y : ℤ)
      (degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
      (face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)) => by
    let n : ℕ := 2^k
    let degreeOne (a b : ℤ) := (neighbors (structureAt n) (a,b)).card=1
    have turnOne {a b : ℤ} (h : degreeOne a b) : degreeOne (-b) a := by
      change (neighbors (structureAt n) (rot (a,b))).card=1
      rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
        Finset.card_image_of_injective _ rot_inj]
      exact h
    have right {a b : ℤ} (ha : a=(n:ℤ)) (deg : degreeOne a b) :
        b=peak n ∨ b= -peak n := by
      subst a
      have h := (outer_dyadic hk b).mp deg
      rw [← dyadic_peak hk] at h
      exact h.symm
    apply (frontierTips_coordinates n x y).mpr
    have h : degreeOne x y := degree
    rcases face with hx|hx|hy|hy
    · exact Or.inl ⟨Or.inl hx, right hx h⟩
    · have q := right (by omega : -x=(n:ℤ)) (turnOne (turnOne h))
      exact Or.inl ⟨Or.inr hx, by rcases q with q|q <;> omega⟩
    · have h3 := turnOne (turnOne (turnOne h))
      have q := right (by rw [neg_neg]; exact hy : - -y=(n:ℤ)) h3
      exact Or.inr ⟨Or.inl hy, by rcases q with q|q <;> omega⟩
    · exact Or.inr ⟨Or.inr hy, right (by omega : -y=(n:ℤ)) (turnOne h)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem birth_neighbor_iff :
    let obstructed (S : Finset Edge) (e : Edge) : Prop :=
      isDiag e = true ∧ oppDiag e ∈ S
    ∀ {m : ℕ} (_hm : 1 ≤ m) {w : Point} (_absent : w ∉ vertices (structureAt m))
        (u : Point), u ∈ neighbors (structureAt (m+1)) w ↔
        mkEdge w u ∈ rawCandidates (structureAt m) ∧ ¬obstructed (structureAt m) (mkEdge w u) := by
  intro obstructed
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  exact fun {m : ℕ} (hm : 1 ≤ m) {w : Point} (absent : w ∉ vertices (structureAt m))
      (u : Point) => by
    have ne : mkEdge w u ∉ structureAt m := by rw [mk_swap]; exact edge_absent absent
    rw [neighbor_mk (structure_invariants _).2.1, structure_next hm, Finset.mem_union,
      or_iff_right ne, no_same_stage_cross]
    simp [freeCandidates,obstructed,ne]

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
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @P7R1.slantHeight_succ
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
  have slantHeight_lt_succ : ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := @P7R1.slantHeight_lt_succ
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
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @P7R1.slantHeight_succ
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem even_axes :
    ∀ {n : ℕ} (_positive : 0 < n) (_even : n % 2 = 0)
        {v u b : Point} (_hu : u ∈ neighbors (structureAt n) v)
        (_leaf : (neighbors (structureAt n) v).card = 1)
        (_dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
        (_added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)), b.1 = 0 ∨ b.2 = 0 := by
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @P7R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @P7R1.stage_profile
  exact fun {n : ℕ} (positive : 0 < n) (even : n % 2 = 0)
      {v u b : Point} (hu : u ∈ neighbors (structureAt n) v)
      (leaf : (neighbors (structureAt n) v).card = 1)
      (dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
      (added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)) => by
    have hn : 2 ≤ n := by omega
    have fresh := stage_age n hn v _ ⟨leaf, u, hu, b, dir, rfl⟩ (Finset.mem_filter.mp added).1
    have orientation := (stage_profile n hn v fresh u hu).1
    rw [diag_mk] at orientation
    simp only [even, decide_true, Bool.and_eq_true, bne_iff_ne] at orientation
    have nx : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr orientation.1
    have ny : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr orientation.2
    simp [branchDirs, nx, ny] at dir
    rcases dir with rfl | rfl <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_at :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := by
  intro slantHeight SlantAt
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @P7R1.unit_neighbor
  have inherited : ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := @P7R1.inherited
  have moving : ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
      (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := @P7R1.moving
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simp [structureAt, neighbors]
      rcases n with _ | n
      · intro v u hu
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hu
        simp only [structureAt, initialCross, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold SlantAt slantHeight <;> decide
      · let t := n + 1
        have old := ih t (by dsimp [t]; omega)
        intro p q hp
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hp
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he | he
        · exact inherited (old p q ((neighbor_iff _ _ _).2 ⟨e, he, ends⟩)).1
        · obtain ⟨v, _, leaf, u, hu, b, dir, rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have start := (old v u hu).1
          have bd := direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) dir
          let z : Point := (v.1+b.1, v.2+b.2)
          have hz : SlantAt (t+1) z v :=
            moving start bd.2.1 bd.2.2.2 (fun even => even_axes (by dsimp [t]; omega) even hu leaf dir he)
          have hv : SlantAt (t+1) v z := inherited start
          rcases mk_cases v z with eq | eq <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at ends <;>
            rw [eq] at ends <;> rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact hz | exact hv

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_vertex_bound :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @P7R1.slant_at
  exact fun {n : ℕ} {v : Point} (hv : v ∈ vertices (structureAt n)) => by
    obtain ⟨u, hu⟩ := (vertex_iff _ _).1 hv
    exact (slant_at n v u hu).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_neighbor_shape :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v u : Point}
        (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @P7R1.slant_at
  exact fun {n : ℕ} {v u : Point}
      (hu : u ∈ neighbors (structureAt n) v) (hv : v.1 + v.2 = slantHeight n) => (slant_at n v u hu).2 hv

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_point_sum :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := by
  intro slantPoint slantHeight
  exact fun (n : ℕ) (i : ℤ) => by
    simp only [slantPoint,slantHeight]
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_absent :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @P7R1.slant_vertex_bound
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @P7R1.slant_point_sum
  exact fun (n : ℕ) (j : ℤ) => by
    intro hp
    have hh := slant_vertex_bound hp
    rw [slant_point_sum] at hh
    dsimp [slantHeight] at hh
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outward_step :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ {n : ℕ} {i j : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
          ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @P7R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @P7R1.slant_point_sum
  exact fun {n : ℕ} {i j : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    have h := slant_neighbor_shape hu (slant_point_sum n i)
    by_cases ev : n%2=0
    · simp only [ev,if_true] at h hij
      rw [h.1,h.2]
      simp only [branchDirs,one_ne_zero,if_false,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one]
      omega
    · simp only [ev,if_false] at h hij
      rcases h with h|h <;> rw [h.1,h.2] <;>
        simp only [branchDirs,one_ne_zero,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false,
          Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_added :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := by
  intro slantPoint SlantLeaf
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @P7R1.slant_vertex_bound
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @P7R1.next_absent
  have outward_step : ∀ {n : ℕ} {i j : ℤ} {u : Point}
      (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
        ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := @P7R1.outward_step
  exact fun {n : ℕ} {i j : ℤ} (leaf : SlantLeaf n i)
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    obtain ⟨u, unique⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) (slantPoint n i) := by simp [unique]
    let s := slantPoint n i
    let t := slantPoint (n+1) j
    have hs : s ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hraw : mkEdge s t ∈ rawCandidates (structureAt n) := by
      refine (raw_witness _ _).2 ⟨s,hs,leaf,u,hu,_,outward_step hu hij,?_⟩
      simp [s,t]
    rw [no_same_stage_cross]
    refine Finset.mem_filter.mpr ⟨hraw,edge_absent (next_absent n j),?_⟩
    rintro ⟨hd,hx⟩
    change oppDiag (mkEdge s t) ∈ _ at hx
    rw [opp_mk] at hx
    apply edge_absent (p := (s.1,t.2)) (q := (t.1,s.2)) _ hx
    intro hv
    have bound := slant_vertex_bound hv
    simp only [diag_mk,Bool.and_eq_true,bne_iff_ne] at hd
    dsimp [s,t,slantPoint,slantHeight] at hd bound
    split at hij <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_neighbors :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔
          ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
            (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
  intro slantPoint SlantLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @P7R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @P7R1.slant_point_sum
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @P7R1.next_absent
  have slant_added : ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := @P7R1.slant_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (v : Point) => by
    constructor
    · intro hv
      have shape := slant_neighbor_shape hv (slant_point_sum (n+1) j)
      let i := v.1-(n:ℤ)/2
      have pos : v = slantPoint n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
        dsimp [slantPoint] at shape
        dsimp [i,slantPoint]
        simp only [Prod.ext_iff]
        split at shape <;> split <;> omega
      refine ⟨i,pos.1,?_,pos.2⟩
      have he := (neighbor_mk (structure_invariants _).2.1 _ _).1 hv
      rw [mk_swap, structure_next hn] at he
      rcases Finset.mem_union.mp he with ho|ha
      · exact False.elim (edge_absent (next_absent n j) ho)
      obtain ⟨w,hw,hdeg,u,hu,b,hb,eq⟩ := (raw_witness _ _).1 (added_raw ha)
      rcases in_mk_edge eq with ⟨h,_⟩|⟨h,_⟩
      · simpa [SlantLeaf,h,pos.1] using hdeg
      · exact False.elim (next_absent n j (h ▸ hw))
    · rintro ⟨i,rfl,hl,hij⟩
      apply (neighbor_mk (structure_invariants _).2.1 _ _).2
      rw [mk_swap,structure_next hn]
      exact Finset.mem_union_right _ (slant_added hl hij)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_next :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
          (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := by
  intro slantPoint SlantLeaf SlantNeighborLaw
  exact fun {n : ℕ} (law : SlantNeighborLaw n) (j : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) (slantPoint (n+1) j)
    change N.card = 1 ↔ _
    by_cases he : n%2=0
    · rw [if_pos he]
      let a := slantPoint n (j-1)
      let b := slantPoint n j
      have distinct : a ≠ b := by
        intro h
        have eq := congrArg Prod.snd h
        dsimp [a,b,slantPoint] at eq
        omega
      have mem (v : Point) : v ∈ N ↔
          (v = a ∧ SlantLeaf n (j-1)) ∨ (v = b ∧ SlantLeaf n j) := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp only [he, if_true]
        constructor
        · rintro ⟨i,rfl,l,h|h⟩
          · subst j
            exact Or.inr ⟨rfl,l⟩
          · have eq : i=j-1 := by omega
            exact Or.inl ⟨by rw [eq],eq ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨j-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨j,rfl,l,Or.inl rfl⟩
      have e : N = (if SlantLeaf n (j-1) then {a} else ∅) ∪ (if SlantLeaf n j then {b} else ∅) := by
        ext v
        by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [mem,l,r]
      rw [e]
      by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [Xor,l,r,distinct]
    · rw [if_neg he]
      have mem (v : Point) : v ∈ N ↔ v = slantPoint n j ∧ SlantLeaf n j := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp [he]
      by_cases l : SlantLeaf n j
      · have e : N = {slantPoint n j} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_one :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := by
  intro slantPoint SlantLeaf
  exact fun (i : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro h
      have leaf : (neighbors (structureAt 1) (slantPoint 1 i)).card = 1 := h
      have seen : (neighbors (structureAt 1) (slantPoint 1 i)).Nonempty := Finset.card_pos.mp (by omega)
      have mem := (vertex_iff _ _).mpr seen
      rw [vertices_one] at mem
      simp [slantPoint] at mem
      omega
    · rintro (rfl|rfl) <;> unfold SlantLeaf <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_iff_bit :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := by
  intro bit slantPoint SlantLeaf SlantNeighborLaw
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @P7R1.bit_at_power
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @P7R1.bit_succ_ne_zero
  have slantLeaf_next : ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
        (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := @P7R1.slantLeaf_next
  have slantLeaf_one : ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := @P7R1.slantLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base =>
      intro i
      have row := bit_at_power 0 (2*i-1)
      simp only [pow_zero] at row
      change SlantLeaf 1 i ↔ bit 1 (2*i-1) ≠ 0
      rw [slantLeaf_one,row]
      split_ifs <;> simp <;> omega
    | succ n hn ih =>
      intro i
      rw [slantLeaf_next (laws n hn)]
      by_cases he : n%2=0
      · rw [if_pos he,show (n+1+1)/2=(n+1)/2+1 by omega, bit_succ_ne_zero]
        simp only [Nat.cast_add, Nat.cast_one]
        have plus : 2*i-((((n+1)/2:ℕ):ℤ)+1)-1 = 2*(i-1)-(((n+1)/2:ℕ):ℤ) := by ring
        have minus : 2*i-((((n+1)/2:ℕ):ℤ)+1)+1 = 2*i-(((n+1)/2:ℕ):ℤ) := by ring
        rw [plus,minus]
        simp only [Xor,ih,not_not]
        tauto
      · rw [if_neg he,show (n+1+1)/2=(n+1)/2 by omega,ih]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_dyadic :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := by
  intro slantPoint SlantLeaf SlantNeighborLaw
  let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @P7R1.bit_at_power
  have slantLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := @P7R1.slantLeaf_iff_bit
  exact fun (laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (hk : 1 ≤ k) (i : ℤ) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have pos : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    have time : ((2:ℕ)^(j+1)+1)/2 = 2^j := by rw [pow_succ]; omega
    rw [slantLeaf_iff_bit laws pos, time, bit_at_power]
    push_cast
    change (if 2*i-(2:ℤ)^j = -(2:ℤ)^j ∨ 2*i-(2:ℤ)^j = (2:ℤ)^j then (1:ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs <;> simp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_face_dyadic :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := by
  intro slantPoint SlantLeaf
  let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
    v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
      v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
  have slant_neighbors : ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔
        ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
          (if n%2=0 then j=i ∨ j=i+1 else j=i) := @P7R1.slant_neighbors
  have slantLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := @P7R1.slantLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (i : ℤ) => slantLeaf_dyadic (fun _ hn => slant_neighbors hn) hk i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirror_degree :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (n : ℕ) (b : Bool) (p : Point), (neighbors (structureAt n) (mirror b p)).card = (neighbors (structureAt n) p).card := by
  intro mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @P7R1.mirror_twice
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @P7R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @P7R1.stage_reflection
  exact fun (n : ℕ) (b : Bool) (p : Point) => by
    rw [neighbors_mirror (stage_reflection b n) (structure_invariants n).2.1,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice b))]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem abs_degree :
    ∀ (n : ℕ) (x y : ℤ), (neighbors (structureAt n) (|x|,|y|)).card = (neighbors (structureAt n) (x,y)).card := by
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  have mirror_degree : ∀ (n : ℕ) (b : Bool) (p : Point), (neighbors (structureAt n) (mirror b p)).card = (neighbors (structureAt n) p).card := @P7R1.mirror_degree
  exact fun (n : ℕ) (x y : ℤ) => by
    have left : (neighbors (structureAt n) (|x|,y)).card = (neighbors (structureAt n) (x,y)).card := by
      by_cases h : 0 ≤ x
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (by omega : x < 0)]
        exact mirror_degree n false (x,y)
    rw [←left]
    by_cases h : 0 ≤ y
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (by omega : y < 0)]
      exact mirror_degree n true (|x|,y)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem seen_of_degree :
    ∀ {n : ℕ} {v : Point} (_h : (neighbors (structureAt n) v).card = 1), v ∈ vertices (structureAt n) := by
  exact fun {n : ℕ} {v : Point} (h : (neighbors (structureAt n) v).card = 1) => (vertex_iff _ _).mpr (Finset.card_pos.mp (by omega))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_slant_to_square :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {k : ℕ} (_hk : 1 ≤ k) (x y : ℤ)
        (_degree : (neighbors (structureAt (2^k)) (x,y)).card = 1)
        (_face : x+y=slantHeight (2^k)), x=((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) := by
  intro slantHeight
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
  let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
    (neighbors (structureAt n) (slantPoint n i)).card = 1
  have slant_face_dyadic : ∀ {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := @P7R1.slant_face_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (x y : ℤ)
      (degree : (neighbors (structureAt (2^k)) (x,y)).card = 1)
      (face : x+y=slantHeight (2^k)) => by
    let n : ℕ := 2^k
    let i := (n:ℤ)-y
    have coordinates : slantPoint n i = (x,y) := by
      apply Prod.ext <;> dsimp [slantPoint,i,n,slantHeight] at * <;> omega
    have h : SlantLeaf n i := by
      unfold SlantLeaf
      simpa only [coordinates] using degree
    have half : peak n = (2:ℤ)^(k-1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [n,peak,pow_succ]
    obtain hz|hh := (slant_face_dyadic hk i).mp h
    · right
      change (n:ℤ)-y=0 at hz
      change y=(n:ℤ)
      omega
    · rw [←half] at hh
      have he : x+y=slantHeight n := face
      dsimp [i,peak,slantHeight] at hh he
      have even : (n:ℤ)%2 = 0 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp [n,pow_succ]
      left
      change x=(n:ℤ)
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_interior_iff_not_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let StrictOctagon (n : ℕ) (p : Point) : Prop :=
      |p.1| < (n:ℤ) ∧ |p.2| < (n:ℤ) ∧ |p.1|+|p.2| < slantHeight n
    ∀ {k : ℕ} (_hk : 1 ≤ k) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1))), StrictOctagon (2^k) v ↔ v ∉ frontierTips (2^k) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips slantHeight StrictOctagon
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have rot_inj : Function.Injective rot := @P7R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @P7R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @P7R1.vertex_bound
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have dyadic_boundary_tip : ∀ {k : ℕ} (_hk : 1≤k) (x y : ℤ)
      (_degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
      (_face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)), (x,y) ∈ frontierTips (2^k) := @P7R1.dyadic_boundary_tip
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @P7R1.slant_vertex_bound
  have dyadic_slant_to_square : ∀ {k : ℕ} (_hk : 1 ≤ k) (x y : ℤ)
      (_degree : (neighbors (structureAt (2^k)) (x,y)).card = 1)
      (_face : x+y=slantHeight (2^k)), x=((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) := @P7R1.dyadic_slant_to_square
  exact fun {k : ℕ} (hk : 1 ≤ k) {v : Point}
      (hv : v ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1))) => by
    obtain ⟨x,y⟩ := v
    let n : ℕ := 2^k
    have degree : (neighbors (structureAt n) (x,y)).card = 1 := (mem_freshLeaves.mp hv).2.2
    have degAbs : (neighbors (structureAt n) (|x|,|y|)).card = 1 := (abs_degree n x y).trans degree
    have rotDeg : (neighbors (structureAt n) (-y,x)).card = 1 := by
      change (neighbors (structureAt n) (rot (x,y))).card = 1
      rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
        Finset.card_image_of_injective _ rot_inj,degree]
    have rotAbs := (abs_degree n (-y) x).trans rotDeg
    rw [abs_neg] at rotAbs
    have bx : |x| ≤ (n:ℤ) := (vertex_bound (seen_of_degree degAbs)).1
    have by' : |y| ≤ (n:ℤ) := (vertex_bound (seen_of_degree rotAbs)).1
    have bsum : |x| + |y| ≤ slantHeight n := slant_vertex_bound (seen_of_degree degAbs)
    change (|x| < (n:ℤ) ∧ |y| < (n:ℤ) ∧ |x|+|y| < slantHeight n) ↔ (x,y) ∉ frontierTips n
    constructor
    · intro h tip
      simp only [frontierTips,frontPoint,mirror,rot,neg_neg,Finset.mem_insert,Finset.mem_singleton,
        Prod.mk.injEq] at tip
      have hx := (abs_lt.mp h.1)
      have hy := (abs_lt.mp h.2.1)
      rcases tip with h|h|h|h|h|h|h|h <;> omega
    · intro away
      have off : ¬ (|x|=(n:ℤ) ∨ |y|=(n:ℤ)) := by
        intro he
        apply away
        apply dyadic_boundary_tip hk x y degree
        rcases he with h|h
        · by_cases hx : 0 ≤ x <;> simp [abs_of_nonneg, abs_of_neg, hx, show x < 0 ↔ ¬0 ≤ x by omega] at h <;> omega
        · by_cases hy : 0 ≤ y <;> simp [abs_of_nonneg, abs_of_neg, hy, show y < 0 ↔ ¬0 ≤ y by omega] at h <;> omega
      refine ⟨by omega, by omega, ?_⟩
      exact lt_of_le_of_ne bsum (fun e => off (dyadic_slant_to_square hk _ _ degAbs e))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem octagon_tests_iff_no_fresh_leaf :
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let StrictOctagon (n : ℕ) (p : Point) : Prop :=
      |p.1| < (n:ℤ) ∧ |p.2| < (n:ℤ) ∧ |p.1|+|p.2| < slantHeight n
    H1_x ∧ H2_x ↔
        ∀ k : ℕ, 1 ≤ k → ∀ w ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1)),
          ¬StrictOctagon (2^k) w := by
  intro freshLeaves slantHeight StrictOctagon
  let obstructed (S : Finset Edge) (e : Edge) : Prop :=
    isDiag e = true ∧ oppDiag e ∈ S
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @P7R1.mem_freshLeaves
  have birth_neighbor_iff : ∀ {m : ℕ} (_hm : 1 ≤ m) {w : Point} (_absent : w ∉ vertices (structureAt m))
      (u : Point), u ∈ neighbors (structureAt (m+1)) w ↔
      mkEdge w u ∈ rawCandidates (structureAt m) ∧ ¬obstructed (structureAt m) (mkEdge w u) := @P7R1.birth_neighbor_iff
  exact by
    have bound {k : ℕ} (hk : 1 ≤ k) : 2 ≤ (2:ℕ)^k := by
      calc 2 = 2^(1:ℕ) := by decide
           _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    have law {k : ℕ} (hk : 1 ≤ k) {w : Point} (absent : w ∉ vertices (structureAt (2^k-1))) (v : Point) :
        v ∈ neighbors (structureAt (2^k)) w ↔
        mkEdge w v ∈ rawCandidates (structureAt (2^k-1)) ∧ ¬obstructed (structureAt (2^k-1)) (mkEdge w v) := by
      have hn := bound hk
      simpa only [show 2^k-1+1 = (2:ℕ)^k by omega] using
        birth_neighbor_iff (m := 2^k-1) (by omega) absent v
    constructor
    · rintro ⟨single, collision⟩ k hk w fresh off
      obtain ⟨_,absent,degree⟩ := mem_freshLeaves.mp fresh
      obtain ⟨u, only⟩ := Finset.card_eq_one.mp degree
      have memu : u ∈ neighbors (structureAt (2^k)) w := by simp [only]
      obtain ⟨raw,clear⟩ := (law hk absent u).mp memu
      by_cases unique : ∀ v : Point, mkEdge w v ∈ rawCandidates (structureAt (2^k-1)) → v = u
      · exact clear (single k hk w off absent u raw unique)
      · push Not at unique
        obtain ⟨v,hv,diff⟩ := unique
        obtain ⟨t,ne,rt,ct⟩ := collision k hk w off absent u raw clear ⟨v,diff,hv⟩
        exact ne (by simpa [only] using (law hk absent t).mpr ⟨rt,ct⟩)
    · intro interiors
      have another {k : ℕ} (hk : 1 ≤ k) {w : Point} (off : StrictOctagon (2^k) w)
          (absent : w ∉ vertices (structureAt (2^k-1))) {u : Point}
          (hu : u ∈ neighbors (structureAt (2^k)) w) : ∃ t : Point, t ≠ u ∧ t ∈ neighbors (structureAt (2^k)) w := by
        by_contra! no
        have eq : neighbors (structureAt (2^k)) w = {u} := by
          ext t
          simp only [Finset.mem_singleton]
          exact ⟨fun ht => by_contra fun ne => no t ne ht,fun h => h ▸ hu⟩
        exact interiors k hk w (mem_freshLeaves.mpr ⟨(vertex_iff _ _).2 ⟨u,hu⟩,absent,by simp [eq]⟩) off
      constructor
      · intro k hk
        dsimp only
        intro w off absent u raw unique
        by_contra clear
        obtain ⟨v,ne,hv⟩ := another hk off absent ((law hk absent u).mpr ⟨raw,clear⟩)
        exact ne (unique v ((law hk absent v).mp hv).1)
      · intro k hk
        dsimp only
        intro w off absent u raw clear _
        obtain ⟨v,ne,hv⟩ := another hk off absent ((law hk absent u).mpr ⟨raw,clear⟩)
        exact ⟨v,ne,(law hk absent v).mp hv⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem octagon_registered_iff_tests :
    (∀ k : ℕ, 1 ≤ k → a (2^k+1)=16) ↔ H1_x ∧ H2_x := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let frontPoint (n : ℕ) : Point := (n,peak n)
  let freshLeaves (S old : Finset Edge) : Finset Point :=
    ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
  let frontierTips (n : ℕ) : Finset Point :=
    let v := frontPoint n
    let w := mirror true v
    {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  let StrictOctagon (n : ℕ) (p : Point) : Prop :=
    |p.1| < (n:ℤ) ∧ |p.2| < (n:ℤ) ∧ |p.1|+|p.2| < slantHeight n
  have dyadic_iff_no_other_tip : ∀ (k : ℕ) (_hk : 1 ≤ k), a (2^k+1) = 16 ↔
        freshLeaves (structureAt (2^k)) (structureAt (2^k-1)) ⊆ frontierTips (2^k) := @P7R1.dyadic_iff_no_other_tip
  have fresh_interior_iff_not_tip : ∀ {k : ℕ} (_hk : 1 ≤ k) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1))), StrictOctagon (2^k) v ↔ v ∉ frontierTips (2^k) := @P7R1.fresh_interior_iff_not_tip
  have octagon_tests_iff_no_fresh_leaf : H1_x ∧ H2_x ↔
      ∀ k : ℕ, 1 ≤ k → ∀ w ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1)),
        ¬StrictOctagon (2^k) w := @P7R1.octagon_tests_iff_no_fresh_leaf
  exact by
    rw [octagon_tests_iff_no_fresh_leaf]
    constructor
    · intro result k hk w fresh strict
      exact (fresh_interior_iff_not_tip hk fresh).mp strict
        ((dyadic_iff_no_other_tip k hk).mp (result k hk) fresh)
    · intro tests k hk
      apply (dyadic_iff_no_other_tip k hk).mpr
      intro w fresh
      by_contra outside
      exact tests k hk w fresh ((fresh_interior_iff_not_tip hk fresh).mpr outside)

theorem sector_rot :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    ∀ {p : Point} (_hne : p ≠ (0,0)), sector (-p.2,p.1) = sector p + 1 := by
  intro sector
  exact fun {p : Point} (hne : p ≠ (0,0)) => by
    obtain ⟨x,y⟩ := p
    have hn : ¬ (x=0 ∧ y=0) := fun ⟨hx,hy⟩ => hne (Prod.ext hx hy)
    simp only [sector]
    split_ifs <;> first | rfl | omega

theorem count_by_sectors :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ (S : Finset Edge) (f : Edge → Edge)
        (_closed : ∀ e ∈ S, f e ∈ S) (_inj : Set.InjOn f (S : Set Edge))
        (_step : ∀ e ∈ S, sector (doubleMid (f e)) = sector (doubleMid e) + 1), S.card = 4 * (sectorRepresentatives S).card := by
  intro sector doubleMid sectorRepresentatives
  exact fun (S : Finset Edge) (f : Edge → Edge)
      (closed : ∀ e ∈ S, f e ∈ S) (inj : Set.InjOn f (S : Set Edge))
      (step : ∀ e ∈ S, sector (doubleMid (f e)) = sector (doubleMid e) + 1) => by
    let q (e : Edge) := sector (doubleMid e)
    let L (i : Fin 4) := S.filter fun e => q e = i
    have inc (i : Fin 4) : (L i).card ≤ (L (i+1)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro e he
        obtain ⟨hs,hq⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨closed e hs,(step e hs).trans (congrArg (· + 1) hq)⟩
      · exact inj.mono (fun _ h => (Finset.mem_filter.mp h).1)
    have hi0 : (L 0).card ≤ (L 1).card := inc 0
    have hi1 : (L 1).card ≤ (L 2).card := inc 1
    have hi2 : (L 2).card ≤ (L 3).card := inc 2
    have hi3 : (L 3).card ≤ (L 0).card := inc 3
    have count := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=Finset.univ) (f:=q)
      (fun _ _ => Finset.mem_univ _)
    rw [Fin.sum_univ_four] at count
    change S.card = (L 0).card + (L 1).card + (L 2).card + (L 3).card at count
    change S.card = 4*(L 0).card
    omega

theorem doubleMid_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    ∀ (e : Edge), doubleMid (turn e) = rot (doubleMid e) := by
  intro rot turn doubleMid
  exact fun (e : Edge) => by
    rcases mk_cases (rot e.1) (rot e.2) with h | h
    all_goals
      unfold turn
      rw [h]
      apply Prod.ext <;> dsimp [doubleMid, rot] <;> omega

theorem card_eq_four_mul_representatives :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ (S : Finset Edge) (_closed : Closed S)
        (_canon : ∀ e ∈ S, Canonical e)
        (_nonzero : ∀ e ∈ S, (e.1.1+e.2.1,e.1.2+e.2.2) ≠ (0,0)), S.card = 4 * (sectorRepresentatives S).card := by
  intro rot turn Closed Canonical sector doubleMid sectorRepresentatives
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @P7R1.turn_four
  have sector_rot : ∀ {p : Point} (_hne : p ≠ (0,0)), sector (-p.2,p.1) = sector p + 1 := @P7R1.sector_rot
  have count_by_sectors : ∀ (S : Finset Edge) (f : Edge → Edge)
      (_closed : ∀ e ∈ S, f e ∈ S) (_inj : Set.InjOn f (S : Set Edge))
      (_step : ∀ e ∈ S, sector (doubleMid (f e)) = sector (doubleMid e) + 1), S.card = 4 * (sectorRepresentatives S).card := @P7R1.count_by_sectors
  have doubleMid_turn : ∀ (e : Edge), doubleMid (turn e) = rot (doubleMid e) := @P7R1.doubleMid_turn
  exact fun (S : Finset Edge) (closed : Closed S)
      (canon : ∀ e ∈ S, Canonical e)
      (nonzero : ∀ e ∈ S, (e.1.1+e.2.1,e.1.2+e.2.2) ≠ (0,0)) => by
    apply count_by_sectors S turn closed
    · intro a ha b hb hab
      have h := congrArg (fun e => turn (turn (turn e))) hab
      exact (turn_four a (canon a ha)).symm.trans (h.trans (turn_four b (canon b hb)))
    · intro e he
      rw [doubleMid_turn]
      exact sector_rot (nonzero e he)

theorem representatives_eq_filter :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ (S : Finset Edge), sectorRepresentatives S = S.filter (fun e =>
          0 < e.1.1+e.2.1 ∧ 0 ≤ e.1.2+e.2.2) := by
  intro sector doubleMid sectorRepresentatives
  exact fun (S : Finset Edge) => by
    have zero (p : Point) : sector p = 0 ↔ 0 < p.1 ∧ 0 ≤ p.2 := by
      unfold sector
      split_ifs <;> simp_all
    ext e
    unfold sectorRepresentatives
    rw [Finset.mem_filter, Finset.mem_filter]
    rw [zero]

theorem unit_mid :
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {e : Edge} (_h : UnitEdge e), doubleMid e ≠ (0,0) := by
  intro doubleMid UnitEdge
  exact fun {e : Edge} (h : UnitEdge e) => by
    simp only [UnitEdge,ne_eq,Prod.ext_iff] at h
    simp only [doubleMid,ne_eq,Prod.ext_iff]
    omega

theorem generation_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let generation : ℕ → Finset Edge := fun
      | 0 => ∅
      | 1 => initialCross
      | n+2 => addedEdges (structureAt (n+1))
    ∀ (n : ℕ), Invariants (generation n) := by
  intro rot turn Closed Canonical UnitEdge Invariants generation
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @P7R1.added_invariants
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  exact fun (n : ℕ) => by
    rcases n with _|_|n
    · exact structure_invariants 0
    · exact structure_invariants 1
    · exact added_invariants (structure_invariants (n+1))

theorem a_eq_four :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let generation : ℕ → Finset Edge := fun
      | 0 => ∅
      | 1 => initialCross
      | n+2 => addedEdges (structureAt (n+1))
    ∀ (n : ℕ), a n = 4 * (sectorRepresentatives (generation n)).card := by
  intro sector doubleMid sectorRepresentatives generation
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have card_eq_four_mul_representatives : ∀ (S : Finset Edge) (_closed : Closed S)
      (_canon : ∀ e ∈ S, Canonical e)
      (_nonzero : ∀ e ∈ S, (e.1.1+e.2.1,e.1.2+e.2.2) ≠ (0,0)), S.card = 4 * (sectorRepresentatives S).card := @P7R1.card_eq_four_mul_representatives
  have unit_mid : ∀ {e : Edge} (_h : UnitEdge e), doubleMid e ≠ (0,0) := @P7R1.unit_mid
  have generation_invariants : ∀ (n : ℕ), Invariants (generation n) := @P7R1.generation_invariants
  exact fun (n : ℕ) => by
    have ha : a n = (generation n).card := by rcases n with _|_|n <;> rfl
    rw [ha]
    obtain ⟨hc,hcan,hu⟩ := generation_invariants n
    exact card_eq_four_mul_representatives _ hc hcan (fun e he => unit_mid (hu e he))

theorem transpose_new :
    ∀ {n : ℕ} {p q : Point} (_he : mkEdge p q ∈ addedEdges (structureAt n)), mkEdge p.swap q.swap ∈ addedEdges (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7R1.turn_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @P7R1.added_invariants
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7R1.structure_invariants
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @P7R1.mirrored_mk
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @P7R1.added_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @P7R1.stage_reflection
  exact fun {n : ℕ} {p q : Point} (he : mkEdge p q ∈ addedEdges (structureAt n)) => by
    have hm : mirrored true (mkEdge p q) ∈ addedEdges (structureAt n) :=
      added_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 _ he
    have hm' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (mirrored_mk true p q)).mp hm
    have ht : turn (mkEdge (mirror true p) (mirror true q)) ∈ addedEdges (structureAt n) :=
      (added_invariants (structure_invariants n)).1 _ hm'
    have ht' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (turn_mk (mirror true p) (mirror true q))).mp ht
    simpa [rot,mirror,Prod.swap] using ht'

theorem middle_mk :
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    ∀ (p q : Point), doubleMid (mkEdge p q) = (p.1+q.1,p.2+q.2) := by
  intro doubleMid
  exact fun (p q : Point) => by
    rcases mk_cases p q with he|he <;> simp [he,doubleMid,add_comm]

theorem in_sector :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ {S : Finset Edge} {p q : Point} (_he : mkEdge p q ∈ S)
        (_hx : 0 < p.1 + q.1) (_hy : 0 ≤ p.2 + q.2), mkEdge p q ∈ sectorRepresentatives S := by
  intro sector doubleMid sectorRepresentatives
  have representatives_eq_filter : ∀ (S : Finset Edge), sectorRepresentatives S = S.filter (fun e =>
        0 < e.1.1+e.2.1 ∧ 0 ≤ e.1.2+e.2.2) := @P7R1.representatives_eq_filter
  have middle_mk : ∀ (p q : Point), doubleMid (mkEdge p q) = (p.1+q.1,p.2+q.2) := @P7R1.middle_mk
  exact fun {S : Finset Edge} {p q : Point} (he : mkEdge p q ∈ S)
      (hx : 0 < p.1 + q.1) (hy : 0 ≤ p.2 + q.2) => by
    rw [representatives_eq_filter, Finset.mem_filter]
    refine ⟨he, ?_⟩
    change 0 < (doubleMid (mkEdge p q)).1 ∧ 0 ≤ (doubleMid (mkEdge p q)).2
    rw [middle_mk]
    exact ⟨hx, hy⟩

theorem quartet_subset :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let transposedQuartet (p q r : Point) : Finset Edge :=
      {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
    let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
      sectorRepresentatives (addedEdges (structureAt n))
    ∀ {n : ℕ} {p q r : Point}
        (_hq : mkEdge p q ∈ addedEdges (structureAt n)) (_hr : mkEdge p r ∈ addedEdges (structureAt n))
        (_pos : 0 < p.1 + q.1 ∧ 0 < p.2 + q.2 ∧ 0 < p.1 + r.1 ∧ 0 < p.2 + r.2), transposedQuartet p q r ⊆ frontierQuadrantAdded n := by
  intro sector doubleMid sectorRepresentatives transposedQuartet frontierQuadrantAdded
  have in_sector : ∀ {S : Finset Edge} {p q : Point} (_he : mkEdge p q ∈ S)
      (_hx : 0 < p.1 + q.1) (_hy : 0 ≤ p.2 + q.2), mkEdge p q ∈ sectorRepresentatives S := @P7R1.in_sector
  exact fun {n : ℕ} {p q r : Point}
      (hq : mkEdge p q ∈ addedEdges (structureAt n)) (hr : mkEdge p r ∈ addedEdges (structureAt n))
      (pos : 0 < p.1 + q.1 ∧ 0 < p.2 + q.2 ∧ 0 < p.1 + r.1 ∧ 0 < p.2 + r.2) => by
    obtain ⟨qx,qy,rx,ry⟩ := pos
    simp only [transposedQuartet, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      frontierQuadrantAdded]
    exact ⟨in_sector hq qx qy.le, in_sector hr rx ry.le, in_sector (transpose_new hq) qy qx.le,
      in_sector (transpose_new hr) ry rx.le⟩

theorem quartet_card :
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let transposedQuartet (p q r : Point) : Finset Edge :=
      {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
    ∀ {p q r : Point}
        (_h : let a:=doubleMid (mkEdge p q); let b:=doubleMid (mkEdge p r)
             let c:=doubleMid (mkEdge p.swap q.swap); let d:=doubleMid (mkEdge p.swap r.swap)
             a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d), (transposedQuartet p q r).card = 4 := by
  intro doubleMid transposedQuartet
  exact fun {p q r : Point}
      (h : let a:=doubleMid (mkEdge p q); let b:=doubleMid (mkEdge p r)
           let c:=doubleMid (mkEdge p.swap q.swap); let d:=doubleMid (mkEdge p.swap r.swap)
           a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) => by
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
    have ne {a b : Edge} (h : doubleMid a ≠ doubleMid b) : a≠b := fun e => h (congrArg _ e)
    simp [transposedQuartet,ne ab,ne ac,ne ad,ne bc,ne bd,ne cd]

theorem frontier_four_spec :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let frontierPair (n : ℕ) : Prop :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
      else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
    let transposedQuartet (p q r : Point) : Finset Edge :=
      {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
    let frontierFour (n : ℕ) : Finset Edge :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then transposedQuartet (x,k) (x+1,k) (x,k+1)
      else transposedQuartet (x,k) (x+1,k+1) (x+1,k-1)
    let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
      sectorRepresentatives (addedEdges (structureAt n))
    ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), (frontierFour n).card = 4 ∧ frontierFour n ⊆ frontierQuadrantAdded n := by
  intro sector doubleMid sectorRepresentatives frontierPair transposedQuartet frontierFour frontierQuadrantAdded
  have middle_mk : ∀ (p q : Point), doubleMid (mkEdge p q) = (p.1+q.1,p.2+q.2) := @P7R1.middle_mk
  have quartet_subset : ∀ {n : ℕ} {p q r : Point}
      (_hq : mkEdge p q ∈ addedEdges (structureAt n)) (_hr : mkEdge p r ∈ addedEdges (structureAt n))
      (_pos : 0 < p.1 + q.1 ∧ 0 < p.2 + q.2 ∧ 0 < p.1 + r.1 ∧ 0 < p.2 + r.2), transposedQuartet p q r ⊆ frontierQuadrantAdded n := @P7R1.quartet_subset
  have quartet_card : ∀ {p q r : Point}
      (_h : let a:=doubleMid (mkEdge p q); let b:=doubleMid (mkEdge p r)
           let c:=doubleMid (mkEdge p.swap q.swap); let d:=doubleMid (mkEdge p.swap r.swap)
           a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d), (transposedQuartet p q r).card = 4 := @P7R1.quartet_card
  exact fun (n : ℕ) (hn : 2 ≤ n) (edges : frontierPair n) => by
    let x : ℤ := n
    let k := x/2
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn
    have hk : 1 ≤ k := by dsimp [k]; omega
    have small : k < x := by dsimp [k]; omega
    by_cases parity : n%2=0
    · simp only [frontierFour, if_pos parity]
      have e := edges
      simp only [frontierPair, if_pos parity] at e
      change mkEdge (x,k) (x+1,k) ∈ _ ∧ mkEdge (x,k) (x,k+1) ∈ _ at e
      change (transposedQuartet (x,k) (x+1,k) (x,k+1)).card=4 ∧ _
      constructor
      · apply quartet_card
        dsimp only
        simp only [middle_mk,Prod.swap]
        repeat' apply And.intro
        all_goals
          intro hh
          have h1 := congrArg Prod.fst hh
          have h2 := congrArg Prod.snd hh
          dsimp only at h1 h2
          omega
      · exact quartet_subset e.1 e.2 (by dsimp; omega)
    · simp only [frontierFour,if_neg parity]
      have e := edges
      simp only [frontierPair,if_neg parity] at e
      change mkEdge (x,k) (x+1,k+1) ∈ _ ∧ mkEdge (x,k) (x+1,k-1) ∈ _ at e
      change (transposedQuartet (x,k) (x+1,k+1) (x+1,k-1)).card=4 ∧ _
      constructor
      · apply quartet_card
        dsimp only
        simp only [middle_mk,Prod.swap]
        repeat' apply And.intro
        all_goals
          intro hh
          have h1 := congrArg Prod.fst hh
          have h2 := congrArg Prod.snd hh
          dsimp only at h1 h2
          omega
      · exact quartet_subset e.1 e.2 (by dsimp; omega)

theorem next_eq_quadrant :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
      sectorRepresentatives (addedEdges (structureAt n))
    ∀ (n : ℕ) (_hn : 2 ≤ n), a (n+1)=4*(frontierQuadrantAdded n).card := by
  intro sector doubleMid sectorRepresentatives frontierQuadrantAdded
  let generation : ℕ → Finset Edge := fun
    | 0 => ∅
    | 1 => initialCross
    | n+2 => addedEdges (structureAt (n+1))
  have a_eq_four : ∀ (n : ℕ), a n = 4 * (sectorRepresentatives (generation n)).card := @P7R1.a_eq_four
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    have g : generation (n+1)=addedEdges (structureAt n) := by cases n <;> first | omega | rfl
    simp only [a_eq_four,g,frontierQuadrantAdded]

theorem frontier_sixteen :
    let frontierPair (n : ℕ) : Prop :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
      else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
    ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), 16 ≤ a (n+1) := by
  intro frontierPair
  let sector (p : Point) : Fin 4 :=
    if 0 < p.1 ∧ 0 ≤ p.2 then 0
    else if p.1 ≤ 0 ∧ 0 < p.2 then 1
    else if p.1 < 0 ∧ p.2 ≤ 0 then 2
    else 3
  let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
  let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
    S.filter fun e => sector (doubleMid e) = 0
  let transposedQuartet (p q r : Point) : Finset Edge :=
    {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
  let frontierFour (n : ℕ) : Finset Edge :=
    let x : ℤ := n; let k := x/2
    if n % 2 = 0 then transposedQuartet (x,k) (x+1,k) (x,k+1)
    else transposedQuartet (x,k) (x+1,k+1) (x+1,k-1)
  let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
    sectorRepresentatives (addedEdges (structureAt n))
  have frontier_four_spec : ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), (frontierFour n).card = 4 ∧ frontierFour n ⊆ frontierQuadrantAdded n := @P7R1.frontier_four_spec
  have next_eq_quadrant : ∀ (n : ℕ) (_hn : 2 ≤ n), a (n+1)=4*(frontierQuadrantAdded n).card := @P7R1.next_eq_quadrant
  exact fun (n : ℕ) (hn : 2 ≤ n) (edges : frontierPair n) => by
    obtain ⟨size,sub⟩ := frontier_four_spec n hn edges
    have le := Finset.card_le_card sub
    rw [next_eq_quadrant n hn]; omega

theorem frontierPair_all :
    let frontierPair (n : ℕ) : Prop :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
      else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
    ∀ (m : ℕ) (_hm : 1 ≤ m), frontierPair m := by
  intro frontierPair
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let frontPoint (n : ℕ) : Point := (n,peak n)
  let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
  have diagonal_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @P7R1.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @P7R1.axial_tip
  have peak_link : ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := @P7R1.peak_link
  exact fun (m : ℕ) (hm : 1 ≤ m) => by
    unfold frontierPair
    dsimp only
    have h := peak_link m hm
    split
    next he =>
      exact ⟨by simpa [frontPoint] using axial_tip h he (1,0) (Or.inl rfl),
        by simpa [frontPoint] using axial_tip h he (0,1) (Or.inr rfl)⟩
    next ho =>
      exact ⟨diagonal_tip h ho 1 (Or.inl rfl),
        by simpa only [sub_eq_add_neg] using diagonal_tip h ho (-1) (Or.inr rfl)⟩

theorem sixteen_le_stage :
    ∀ (n : ℕ) (_hn : 3 ≤ n), 16 ≤ a n := by
  let frontierPair (n : ℕ) : Prop :=
    let x : ℤ := n; let k := x/2
    if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
      mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
    else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
      mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
  have frontier_sixteen : ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), 16 ≤ a (n+1) := @P7R1.frontier_sixteen
  have frontierPair_all : ∀ (m : ℕ) (_hm : 1 ≤ m), frontierPair m := @P7R1.frontierPair_all
  exact fun (n : ℕ) (hn : 3 ≤ n) => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact frontier_sixteen m (by omega) (frontierPair_all m (by omega))

private theorem main_x : H1_x → H2_x → ∀ k : ℕ, 1 ≤ k → a (2 ^ k + 1) = 16 :=
  fun single competing => octagon_registered_iff_tests.mpr ⟨single,competing⟩

end P7R1



/-!
# Stages 1–3: `noCrossBeam`, `AgreeW` (`WideEmbed`), and `a194441 (2 ^ k + 1) = 4`

Conditional ONLY on `P7R1.H1` and `P7R1.H2`
(all 8 leaf proofs are merged on `open-math-agents/main`!).

Zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace P7W

open P7X
open P7R1
open Finset

/-! ## Bridge between `Sym2 Pt` / `mid2` and `P7X.Edge` -/

private abbrev WPt := OMA.S_oeis_a194696.Pt

private def toSym (e : Edge) : Sym2 WPt := s(e.1, e.2)
private def edgeSetW (e : WPt × WPt) : Sym2 WPt := s(e.1, e.2)
private def edgesOfW (F : Set (WPt × WPt)) : Set (Sym2 WPt) := edgeSetW '' F

private def RW : Set WPt := {p | 2 * |p.1| ≤ p.2 + 2}
private def IW : Set (WPt × WPt) := {((0, 0), (0, 1)), ((0, 1), (0, 0))}
private def stW (t : ℕ) : Set (Sym2 WPt) × Set (WPt × WPt) :=
  (OMA.S_oeis_a194696.step RW)^[t - 1] (edgesOfW IW, IW)

private def IsUnitPair (a b : Point) : Prop :=
  -1 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 1 ∧ -1 ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ 1 ∧ a ≠ b

private lemma sym2_of_mkEdge (a b : Point) : toSym (mkEdge a b) = s(a, b) := by
  rcases mk_cases a b with h | h <;> simp [toSym, h, Sym2.eq_swap]

private lemma toSym_eq_iff {e f : Edge} (he : mkEdge e.1 e.2 = e) (hf : mkEdge f.1 f.2 = f) :
    toSym e = toSym f ↔ e = f := by
  constructor
  · intro h
    have h1 : s(e.1, e.2) = s(f.1, f.2) := h
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · rw [← he, ← hf, ha, hb, mk_swap]
  · intro h; rw [h]

private lemma mid2_eq_mk_iff {a b c d : Point}
    (hu1 : IsUnitPair a b) (hu2 : IsUnitPair c d) :
    OMA.S_oeis_a194696.mid2 s(a, b) = OMA.S_oeis_a194696.mid2 s(c, d) ↔
      mkEdge a b = mkEdge c d ∨ (isDiag (mkEdge a b) = true ∧ mkEdge c d = oppDiag (mkEdge a b)) := by
  have hm : OMA.S_oeis_a194696.mid2 s(a, b) = OMA.S_oeis_a194696.mid2 s(c, d) ↔
      a.1 + b.1 = c.1 + d.1 ∧ a.2 + b.2 = c.2 + d.2 := by
    change a + b = c + d ↔ _
    exact Prod.ext_iff
  rw [hm]
  rcases hu1 with ⟨hx1l, hx1r, hy1l, hy1r, hne1⟩
  rcases hu2 with ⟨hx2l, hx2r, hy2l, hy2r, hne2⟩
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hax : a.1 = b.1
    · have hcx : c.1 = a.1 ∧ d.1 = a.1 := by omega
      have hcy : (c.2 = a.2 ∧ d.2 = b.2) ∨ (c.2 = b.2 ∧ d.2 = a.2) := by
        have : a.2 ≠ b.2 := fun h => hne1 (Prod.ext hax h)
        omega
      left
      rcases hcy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · congr 1 <;> apply Prod.ext <;> omega
      · rw [show c = b from Prod.ext (by omega) h1, show d = a from Prod.ext (by omega) h2, mk_swap]
    · by_cases hay : a.2 = b.2
      · have hcy : c.2 = a.2 ∧ d.2 = a.2 := by omega
        have hcx : (c.1 = a.1 ∧ d.1 = b.1) ∨ (c.1 = b.1 ∧ d.1 = a.1) := by omega
        left
        rcases hcx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · congr 1 <;> apply Prod.ext <;> omega
        · rw [show c = b from Prod.ext h1 (by omega), show d = a from Prod.ext h2 (by omega), mk_swap]
      · have hcx : (c.1 = a.1 ∧ d.1 = b.1) ∨ (c.1 = b.1 ∧ d.1 = a.1) := by omega
        have hcy : (c.2 = a.2 ∧ d.2 = b.2) ∨ (c.2 = b.2 ∧ d.2 = a.2) := by omega
        rcases hcx with ⟨cx1, dx1⟩ | ⟨cx1, dx1⟩ <;> rcases hcy with ⟨cy1, dy1⟩ | ⟨cy1, dy1⟩
        · left; congr 1 <;> apply Prod.ext <;> omega
        · right
          refine ⟨by rw [diag_mk]; simp [hax, hay], ?_⟩
          rw [opp_mk]; rw [show c = (a.1, b.2) from Prod.ext cx1 cy1,
            show d = (b.1, a.2) from Prod.ext dx1 dy1]
        · right
          refine ⟨by rw [diag_mk]; simp [hax, hay], ?_⟩
          rw [opp_mk]; rw [show c = (b.1, a.2) from Prod.ext cx1 cy1,
            show d = (a.1, b.2) from Prod.ext dx1 dy1, mk_swap]
        · left
          rw [show c = b from Prod.ext cx1 cy1, show d = a from Prod.ext dx1 dy1, mk_swap]
  · rintro (heq | ⟨_, heq⟩)
    · have hs : s(a, b) = s(c, d) := by
        rw [← sym2_of_mkEdge, heq, sym2_of_mkEdge]
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [opp_mk] at heq
      have hs : s(c, d) = s((a.1, b.2), (b.1, a.2)) := by
        rw [← sym2_of_mkEdge, heq, sym2_of_mkEdge]
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma turn_iff_branchDirs_of_unit {o e : WPt × WPt} (hu : IsUnitPair o.1 o.2) :
    OMA.S_oeis_a194696.Turn o e ↔
      e.1 = o.2 ∧ (e.2 - e.1) ∈ branchDirs (o.2 - o.1) := by
  rcases hu with ⟨hxl, hxr, hyl, hyr, hne⟩
  set dx := o.2.1 - o.1.1
  set dy := o.2.2 - o.1.2
  have hdx : -1 ≤ dx ∧ dx ≤ 1 := by dsimp [dx]; omega
  have hdy : -1 ≤ dy ∧ dy ≤ 1 := by dsimp [dy]; omega
  have hnz : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h; push Not at h; apply hne; apply Prod.ext <;> dsimp [dx, dy] at h <;> omega
  constructor
  · rintro ⟨he1, hex, hey, hdot, hne'⟩
    refine ⟨he1, ?_⟩
    set ux := e.2.1 - e.1.1
    set uy := e.2.2 - e.1.2
    have hux : -1 ≤ ux ∧ ux ≤ 1 := abs_le.mp hex
    have huy : -1 ≤ uy ∧ uy ≤ 1 := abs_le.mp hey
    have hdot' : dx * ux + dy * uy = 1 := hdot
    have hne'' : ux ≠ dx ∨ uy ≠ dy := by
      by_contra h; push Not at h; apply hne'; exact Prod.ext h.1 h.2
    change (ux, uy) ∈ branchDirs (dx, dy)
    unfold branchDirs
    by_cases h1 : dx = 0
    · simp only [h1, if_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      simp only [h1, zero_mul, zero_add] at hdot'
      have hdy_c : dy = -1 ∨ dy = 1 := by omega
      rcases hdy_c with hdy' | hdy' <;> rw [hdy'] at hdot' hne'' ⊢ <;> omega
    · by_cases h2 : dy = 0
      · simp only [h1, h2, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        simp only [h2, zero_mul, add_zero] at hdot'
        have hdx_c : dx = -1 ∨ dx = 1 := by omega
        rcases hdx_c with hdx' | hdx' <;> rw [hdx'] at hdot' hne'' ⊢ <;> omega
      · simp only [h1, h2, if_false, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        have hdx_c : dx = -1 ∨ dx = 1 := by omega
        have hdy_c : dy = -1 ∨ dy = 1 := by omega
        rcases hdx_c with hdx' | hdx' <;> rcases hdy_c with hdy' | hdy' <;>
          rw [hdx', hdy'] at hdot' hne'' ⊢ <;> omega
  · rintro ⟨he1, hmem⟩
    change (e.2.1 - e.1.1, e.2.2 - e.1.2) ∈ branchDirs (dx, dy) at hmem
    unfold branchDirs at hmem
    set ux := e.2.1 - e.1.1
    set uy := e.2.2 - e.1.2
    refine ⟨he1, ?_⟩
    by_cases h1 : dx = 0
    · simp only [h1, if_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      have hdy_c : dy = -1 ∨ dy = 1 := by omega
      rcases hmem with ⟨hux, huy⟩ | ⟨hux, huy⟩ <;> rcases hdy_c with hdy' | hdy'
      all_goals
        refine ⟨by change |ux| ≤ 1; rw [hux]; norm_num,
          by change |uy| ≤ 1; rw [huy, hdy']; norm_num,
          by change dx * ux + dy * uy = 1; rw [h1, hdy', hux, huy, hdy']; norm_num, ?_⟩
        intro h; have := congrArg Prod.fst h; change ux = dx at this; omega
    · by_cases h2 : dy = 0
      · simp only [h1, h2, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        have hdx_c : dx = -1 ∨ dx = 1 := by omega
        rcases hmem with ⟨hux, huy⟩ | ⟨hux, huy⟩ <;> rcases hdx_c with hdx' | hdx'
        all_goals
          refine ⟨by change |ux| ≤ 1; rw [hux, hdx']; norm_num,
            by change |uy| ≤ 1; rw [huy]; norm_num,
            by change dx * ux + dy * uy = 1; rw [hdx', h2, hux, huy, hdx']; norm_num, ?_⟩
          intro h; have := congrArg Prod.snd h; change uy = dy at this; omega
      · simp only [h1, h2, if_false, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        have hdx_c : dx = -1 ∨ dx = 1 := by omega
        have hdy_c : dy = -1 ∨ dy = 1 := by omega
        rcases hmem with ⟨hux, huy⟩ | ⟨hux, huy⟩
        · rcases hdx_c with hdx' | hdx' <;> rcases hdy_c with hdy' | hdy'
          all_goals
            refine ⟨by change |ux| ≤ 1; rw [hux, hdx']; norm_num,
              by change |uy| ≤ 1; rw [huy]; norm_num,
              by change dx * ux + dy * uy = 1; rw [hdx', hdy', hux, huy, hdx']; norm_num, ?_⟩
            intro h; have := congrArg Prod.snd h; change uy = dy at this; omega
        · rcases hdx_c with hdx' | hdx' <;> rcases hdy_c with hdy' | hdy'
          all_goals
            refine ⟨by change |ux| ≤ 1; rw [hux]; norm_num,
              by change |uy| ≤ 1; rw [huy, hdy']; norm_num,
              by change dx * ux + dy * uy = 1; rw [hdx', hdy', hux, huy, hdy']; norm_num, ?_⟩
            intro h; have := congrArg Prod.fst h; change ux = dx at this; omega

private lemma branchDir_unit {o1 o2 d : Point} (hu : IsUnitPair o1 o2)
    (hd : d ∈ branchDirs (o2 - o1)) : IsUnitPair o2 (o2 + d) := by
  rcases hu with ⟨hxl, hxr, hyl, hyr, hne⟩
  change d ∈ branchDirs (o2.1 - o1.1, o2.2 - o1.2) at hd
  unfold branchDirs at hd
  dsimp only at hd
  by_cases h1 : o2.1 - o1.1 = 0
  · simp only [h1, if_true, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩ <;>
      (intro h; have := congrArg Prod.fst h; dsimp at this; omega)
  · by_cases h2 : o2.2 - o1.2 = 0
    · simp only [h1, h2, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩ <;>
        (intro h; have := congrArg Prod.snd h; dsimp at this; omega)
    · simp only [h1, h2, if_false, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
      · intro h; have := congrArg Prod.fst h; dsimp at this; omega
      · intro h; have := congrArg Prod.snd h; dsimp at this; omega

/-! ## Basic `X = P7X.structureAt` helpers -/

private lemma x_mono : Monotone structureAt := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n = 0
  · subst n; exact empty_subset _
  · rw [structure_next (by omega : 1 ≤ n)]; exact subset_union_left

private lemma planarHistory (n : ℕ) (p q : Point) (diag : isDiag (mkEdge p q) = true) :
    ¬(mkEdge p q ∈ structureAt n ∧ oppDiag (mkEdge p q) ∈ structureAt n) := by
  set e := mkEdge p q
  set f := oppDiag e
  have hturn : oppDiag f = e := by dsimp only [f, e]; rw [opp_mk, opp_mk]
  have hsec : isDiag f = true := opposite_is_diagonal diag
  induction n with
  | zero => simp [structureAt]
  | succ n ih =>
    by_cases base : n = 0
    · subst n
      have hseed : ∀ v ∈ initialCross, isDiag v = false := by decide +kernel
      intro both
      exact Bool.noConfusion (diag.symm.trans (hseed e both.1))
    · rw [structure_next (by omega : 1 ≤ n), no_same_stage_cross n]
      rintro ⟨he, hf⟩
      rcases mem_union.mp he with heO | heN <;> rcases mem_union.mp hf with hfO | hfN
      · exact ih ⟨heO, hfO⟩
      · exact (mem_filter.mp hfN).2.2 ⟨hsec, hturn ▸ heO⟩
      · exact (mem_filter.mp heN).2.2 ⟨diag, hfO⟩
      · -- Both in freeCandidates (structureAt n) = addedEdges (structureAt n)!
        have := no_same_stage_cross n
        have heA : e ∈ addedEdges (structureAt n) := this.symm ▸ heN
        exact (mem_filter.mp heA).2 ⟨diag, hfN⟩

private def D (p : Point) : Prop := 2 * p.1 ≤ p.2 ∧ -(2 * p.1) ≤ p.2
private def Deep (p : Point) : Prop := p.1 < p.2 / 2 ∧ -p.1 < p.2 / 2
private def beam (n : ℕ) : Point := (n, (n : ℤ) / 2)
private def rim (s : Bool) (n : ℕ) : Point := (if s then -((n : ℤ) / 2) else (n : ℤ) / 2, n)

private lemma x_rotate {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    (-q.2, q.1) ∈ neighbors (structureAt t) (-p.2, p.1) := by
  have a := structure_invariants t
  have b := neighbors_turn a.1 a.2.1 p
  dsimp only at b
  rw [b]
  exact Finset.mem_image.mpr ⟨q, h, rfl⟩

private lemma x_reflect {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    (q.1, -q.2) ∈ neighbors (structureAt t) (p.1, -p.2) := by
  have b := neighbors_mirror (b := true) (stage_reflection true t) (structure_invariants t).2.1 p
  dsimp only at b
  rw [b]
  exact Finset.mem_image.mpr ⟨q, h, rfl⟩

private lemma x_swap {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    (q.2, q.1) ∈ neighbors (structureAt t) (p.2, p.1) := by
  simpa only [neg_neg] using x_rotate (x_reflect h)

private lemma x_flip {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    (-q.1, q.2) ∈ neighbors (structureAt t) (-p.1, p.2) :=
  x_swap (x_reflect (x_swap h))

private lemma noCrossBeam {t : ℕ} {p q : Point} (pos : 1 ≤ q.1) (lower : p.2 < p.1 / 2)
    (upper : q.1 / 2 < q.2) (hnear : -1 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 1 ∧ -1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 1 ∧ p ≠ q) :
    mkEdge p q ∉ structureAt t := by
  intro present
  set a := q.1.toNat
  have hinc : p.1 = q.1 + 1 ∧ p.2 = q.2 - 1 ∧ p.1 / 2 = q.2 ∧ q.1 / 2 = p.2 := by omega
  have hlink : mkEdge (beam (a + 1)) (beam a) ∈ structureAt (a + 1) := by
    simpa [beam] using peak_link (a + 1) (by omega)
  have hacross : oppDiag (mkEdge p q) = mkEdge (beam (a + 1)) (beam a) := by
    rw [opp_mk]
    congr 1 <;> apply Prod.ext <;> dsimp [beam, a] <;> omega
  apply planarHistory (max t (a + 1)) p q (by rw [diag_mk]; simp; omega)
  exact ⟨x_mono (le_max_left ..) present, hacross ▸ x_mono (le_max_right ..) hlink⟩

private lemma isUnitPair_symm {a b : Point} (h : IsUnitPair a b) : IsUnitPair b a := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨by omega, by omega, by omega, by omega, h5.symm⟩

private lemma unit_of_neighbor {t : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt t) p) :
    IsUnitPair p q := by
  have hm := (neighbor_mk (structure_invariants t).2.1 p q).mp h
  have hu := (structure_invariants t).2.2 (mkEdge p q) hm
  rcases mk_cases p q with h1 | h1 <;> rw [h1] at hu
  · exact hu
  · exact isUnitPair_symm hu

private lemma interiorNeighbors {t : ℕ} {p q : Point} (hi : Deep p)
    (h : q ∈ neighbors (structureAt t) p) : D q := by
  have keep : ∀ {p q : Point}, q ∈ neighbors (structureAt t) p → 2 ≤ p.1 → p.2 < p.1 / 2 →
      q.2 ≤ q.1 / 2 := by
    intro p q hq hp1 hp2
    have a := structure_invariants t
    have hn := unit_of_neighbor hq
    have he := (neighbor_mk a.2.1 p q).mp hq
    by_contra! hgt
    exact noCrossBeam (t := t) (p := p) (q := q) (by rcases hn with ⟨_, _, _, _, _⟩; omega) hp2 hgt hn he
  have u := x_swap h
  have v := x_reflect u
  unfold Deep at hi
  have ha : q.1 ≤ q.2 / 2 := keep u (by dsimp; omega) hi.1
  have hb : -q.1 ≤ q.2 / 2 := keep v (by dsimp; omega) hi.2
  unfold D; omega

private lemma xSeenY {t : ℕ} {p : Point} (h : p ∈ vertices (structureAt t)) : p.2 ≤ t := by
  obtain ⟨q, hq⟩ := (vertex_iff _ _).mp h
  have a : (p.2, p.1) ∈ vertices (structureAt t) := (vertex_iff _ _).mpr ⟨_, x_swap hq⟩
  exact (vertex_bound a).1

private lemma xTip {s : Bool} {n : ℕ} (hn : 1 ≤ n) :
    neighbors (structureAt n) (rim s n) = {rim s (n - 1)} := by
  have hR : ∀ q, q ∈ neighbors (structureAt n) (rim false n) ↔ q = rim false (n - 1) := by
    intro q
    have a : neighbors (structureAt n) (n, (n : ℤ) / 2) = {((n : ℤ) - 1, ((n : ℤ) - 1) / 2)} :=
      tip_neighbors (peak_link n hn)
    have id : q ∈ neighbors (structureAt n) (rim false n) ↔
        (q.2, q.1) ∈ neighbors (structureAt n) (n, (n : ℤ) / 2) :=
      ⟨fun h => by simpa [rim] using x_swap h, fun h => by simpa [rim] using x_swap h⟩
    rw [id, a, mem_singleton]
    simp only [rim, Bool.false_eq_true, if_false, Prod.ext_iff]
    omega
  ext q; rw [mem_singleton]
  cases s
  · exact hR q
  · have id : q ∈ neighbors (structureAt n) (rim true n) ↔
        (-q.1, q.2) ∈ neighbors (structureAt n) (rim false n) :=
      ⟨fun h => by simpa [rim] using x_flip h, fun h => by simpa [rim] using x_flip h⟩
    rw [id, hR]
    simp only [rim, Bool.false_eq_true, if_false, if_true, Prod.ext_iff]
    omega

private lemma xEdge (s : Bool) {y n : ℕ} (hy : 1 ≤ y) (ht : y ≤ n) :
    mkEdge (rim s y) (rim s (y - 1)) ∈ structureAt n := by
  apply x_mono ht
  rw [← neighbor_mk (structure_invariants y).2.1, xTip hy]
  exact mem_singleton_self _

private lemma rim_D (s : Bool) (n : ℕ) : D (rim s n) := by
  cases s <;> simp [rim, D] <;> omega

private lemma rim_split {p : Point} (hd : D p) (hne : p ≠ (0, 0)) :
    Deep p ∨ ∃ (s : Bool) (y : ℕ), 1 ≤ y ∧ p = rim s y := by
  by_cases hi : Deep p
  · exact Or.inl hi
  right
  simp only [Deep] at hi
  simp only [D] at hd
  simp only [ne_eq, Prod.ext_iff] at hne
  by_cases hx : 0 ≤ p.1
  · exact ⟨false, p.2.toNat, by omega, by simp [rim, Prod.ext_iff]; omega⟩
  · exact ⟨true, p.2.toNat, by omega, by simp [rim, Prod.ext_iff]; omega⟩

private lemma rim_delta {n : ℕ} (hn : 1 ≤ n) (s : Bool) :
    rim s n - rim s (n - 1) = (if n % 2 = 0 then (if s then -1 else 1) else 0, 1) := by
  cases s <;> simp only [rim, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega

private lemma rim_dir {n : ℕ} (hn : 1 ≤ n) {s : Bool} {d : Point}
    (hd : d ∈ branchDirs (rim s n - rim s (n - 1))) :
    (n % 2 ≠ 0 ∧ (d = (1, 1) ∨ d = (-1, 1))) ∨
    (n % 2 = 0 ∧ (d = (if s then -1 else 1, 0) ∨ d = (0, 1))) := by
  rw [rim_delta hn] at hd
  by_cases h : n % 2 = 0
  · right; refine ⟨h, ?_⟩; cases s <;> simpa [h, branchDirs] using hd
  · exact Or.inl ⟨h, by simpa [h, branchDirs] using hd⟩

/-! ## Dead exterior stubs & exact `AgreeW n` -/

private def IsStub (n : ℕ) (e : Edge) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ n = 2 * m + 1 ∧
    (e = mkEdge (m, 2 * m) (m + 1, 2 * m) ∨ e = mkEdge (-m, 2 * m) (-m - 1, 2 * m))

private def IsStubOriented (n : ℕ) (o : WPt × WPt) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ n = 2 * m + 1 ∧
    (o = (((m : ℤ), 2 * (m : ℤ)), ((m : ℤ) + 1, 2 * (m : ℤ))) ∨
     o = ((-(m : ℤ), 2 * (m : ℤ)), (-(m : ℤ) - 1, 2 * (m : ℤ))))

private lemma stub_dead {n : ℕ} {o e : WPt × WPt} (hs : IsStubOriented n o)
    (ht : OMA.S_oeis_a194696.Turn o e) : e.2 ∉ RW := by
  rcases hs with ⟨m, hm, _, rfl | rfl⟩
  · have he1 : e.1 = ((m : ℤ) + 1, 2 * (m : ℤ)) := ht.1
    have hdot := ht.2.2.2.1; rw [he1] at hdot
    have hx : e.2.1 = (m : ℤ) + 2 := by dsimp at hdot; omega
    have hy : |e.2.2 - 2 * (m : ℤ)| ≤ 1 := by have := ht.2.2.1; rwa [he1] at this
    change ¬(2 * |e.2.1| ≤ e.2.2 + 2)
    rw [hx, abs_of_nonneg (by omega)]; linarith [abs_le.mp hy]
  · have he1 : e.1 = (-(m : ℤ) - 1, 2 * (m : ℤ)) := ht.1
    have hdot := ht.2.2.2.1; rw [he1] at hdot
    have hx : e.2.1 = -(m : ℤ) - 2 := by dsimp at hdot; omega
    have hy : |e.2.2 - 2 * (m : ℤ)| ≤ 1 := by have := ht.2.2.1; rwa [he1] at this
    change ¬(2 * |e.2.1| ≤ e.2.2 + 2)
    rw [hx, abs_of_nonpos (by omega)]; linarith [abs_le.mp hy]

private lemma stub_endpoint_not_D {n : ℕ} {o : WPt × WPt} (hs : IsStubOriented n o) : ¬D o.2 := by
  rcases hs with ⟨m, hm, _, rfl | rfl⟩ <;> simp [D] <;> omega

private lemma x_not_origin {n : ℕ} {p u : Point} (h : neighbors (structureAt n) p = {u}) :
    p ≠ (0, 0) := by
  intro heq; subst p
  by_cases hn : n = 0
  · subst n
    exact singleton_ne_empty u (h.symm.trans (by decide : neighbors (structureAt 0) (0, 0) = ∅))
  have a : ((1, 0) : Point) ∈ neighbors (structureAt n) (0, 0) := by
    have : ((1, 0) : Point) ∈ neighbors (structureAt 1) (0, 0) := by decide
    have := (neighbor_mk (structure_invariants 1).2.1 (0, 0) (1, 0)).mp this
    exact (neighbor_mk (structure_invariants n).2.1 (0, 0) (1, 0)).mpr (x_mono (by omega) this)
  have b : ((0, 1) : Point) ∈ neighbors (structureAt n) (0, 0) := by
    have : ((0, 1) : Point) ∈ neighbors (structureAt 1) (0, 0) := by decide
    have := (neighbor_mk (structure_invariants 1).2.1 (0, 0) (0, 1)).mp this
    exact (neighbor_mk (structure_invariants n).2.1 (0, 0) (0, 1)).mpr (x_mono (by omega) this)
  rw [h, mem_singleton] at a b
  exact (by decide : ((1, 0) : Point) ≠ (0, 1)) (a.trans b.symm)

private lemma rim_clear {s : Bool} {n : ℕ} (hn : 1 ≤ n) {d : Point}
    (hd : d ∈ branchDirs (rim s n - rim s (n - 1))) :
    ¬(isDiag (mkEdge (rim s n) (rim s n + d)) = true ∧
      oppDiag (mkEdge (rim s n) (rim s n + d)) ∈ structureAt n) := by
  rintro ⟨hdg, hx⟩
  rw [opp_mk] at hx
  have hy := xSeenY ((vertex_iff _ _).mpr ⟨_, (neighbor_mk (structure_invariants n).2.1 _ _).mpr hx⟩)
  rw [diag_mk] at hdg
  rcases rim_dir hn hd with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp [rim] at hy hdg

private lemma rim_step_in_D {s : Bool} {n : ℕ} (hn : 1 ≤ n) {d : Point}
    (hd : d ∈ branchDirs (rim s n - rim s (n - 1))) :
    D (rim s n + d) ∨
      (n % 2 = 0 ∧ d = (if s then -1 else 1, 0) ∧ IsStubOriented (n + 1) (rim s n, rim s n + d)) := by
  rcases rim_dir hn hd with ⟨_, rfl | rfl⟩ | ⟨he, rfl | rfl⟩
  · left; cases s <;> simp [rim, D] <;> omega
  · left; cases s <;> simp [rim, D] <;> omega
  · right
    refine ⟨he, rfl, n / 2, by omega, by omega, ?_⟩
    cases s
    · left; simp only [rim, Bool.false_eq_true, if_false]; apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
    · right; simp only [rim, if_true]; apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
  · left; cases s <;> simp [rim, D] <;> omega

private lemma stW_succ {t : ℕ} (ht : 1 ≤ t) : stW (t + 1) = OMA.S_oeis_a194696.step RW (stW t) := by
  unfold stW
  rw [show t + 1 - 1 = (t - 1) + 1 by omega, Function.iterate_succ_apply']

private lemma a194441_eq {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a194696.a194441 n = (edgesOfW (stW n).2).ncard := by
  unfold OMA.S_oeis_a194696.a194441 OMA.S_oeis_a194696.added stW RW IW edgesOfW edgeSetW
  simp [show n ≠ 0 by omega]

private lemma toSym_mem_of_mk {S : Set (Sym2 WPt)} {a b : Point} :
    s(a, b) ∈ S ↔ toSym (mkEdge a b) ∈ S := by
  rw [sym2_of_mkEdge]

private lemma inc_to_neighbors {n : ℕ} {S : Set (Sym2 WPt)}
    (hsub : ∀ e, toSym e ∈ S → e ∈ structureAt n)
    {p q : Point} (hp : s(p, q) ∈ S) : q ∈ neighbors (structureAt n) p := by
  have he := hsub (mkEdge p q) (by rwa [sym2_of_mkEdge])
  exact (neighbor_mk (structure_invariants n).2.1 p q).mpr he

private lemma exposed_of_neighbors {S : Set (Sym2 WPt)} {n : ℕ} {p : Point}
    (heq : ∀ q, s(p, q) ∈ S ↔ q ∈ neighbors (structureAt n) p)
    {u : Point} (hu : neighbors (structureAt n) p = {u}) :
    OMA.S_oeis_a194696.Exposed S p := by
  refine ⟨s(p, u), ⟨(heq u).mpr (by rw [hu]; simp), Sym2.mem_mk_left _ _⟩, ?_⟩
  rintro t ⟨ht, hpt⟩
  induction t using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hpt with h1 | h2
    · have hb : b ∈ neighbors (structureAt n) p := (heq b).mp (h1 ▸ ht)
      rw [hu, mem_singleton] at hb; rw [← h1, hb]
    · have ha : a ∈ neighbors (structureAt n) p := (heq a).mp (by rw [Sym2.eq_swap, h2]; exact ht)
      rw [hu, mem_singleton] at ha; rw [← h2, ha, Sym2.eq_swap]

private lemma neighbors_eq_of_exposed {S : Set (Sym2 WPt)} {n : ℕ} {p : Point}
    (hinc : ∀ q, s(p, q) ∈ S ↔ q ∈ neighbors (structureAt n) p)
    (hexp : OMA.S_oeis_a194696.Exposed S p) {u : Point} (hu : s(p, u) ∈ S) :
    neighbors (structureAt n) p = {u} := by
  ext q
  rw [mem_singleton, ← hinc q]
  constructor
  · intro hq
    rcases hexp with ⟨t, _, huniq⟩
    have heq := (huniq _ ⟨hq, Sym2.mem_mk_left _ _⟩).trans (huniq _ ⟨hu, Sym2.mem_mk_left _ _⟩).symm
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h'⟩
    · exact h
    · exfalso
      have hpu : q = p := h'
      rw [hpu] at hq
      exact (unit_of_neighbor ((hinc p).mp hq)).2.2.2.2 rfl
  · rintro rfl; exact hu

/-- The exact embedding invariant linking `a194441` (`stW n`) to `A194432` (`structureAt n`). -/
private structure AgreeW (n : ℕ) : Prop where
  subX : ∀ e, e ∈ (stW n).1 → ∃ t ∈ structureAt n, toSym t = e
  backD : ∀ p q, D p → D q → mkEdge p q ∈ structureAt n → s(p, q) ∈ (stW n).1
  frontSub : ∀ o ∈ (stW n).2,
    (D o.2 ∧ o.2 ≠ (0, 0) ∧
      (OMA.S_oeis_a194696.Exposed (stW n).1 o.2 → neighbors (structureAt n) o.2 = {o.1})) ∨
    IsStubOriented n o
  frontCov : ∀ p u, D p → p ∉ vertices (structureAt (n - 1)) →
    neighbors (structureAt n) p = {u} → (u, p) ∈ (stW n).2
  edgeInW : ∀ o ∈ (stW n).2, s(o.1, o.2) ∈ (stW n).1

private lemma agreeW_two : AgreeW 2 := by
  have h1 : (stW 1).1 = {s((0, 0), (0, 1))} := by
    ext u; simp [stW, edgesOfW, edgeSetW, IW, Sym2.eq_swap, eq_comm]
  have h1f : (stW 1).2 = IW := rfl
  have h2_front : (stW 2).2 = {((0, 1), (-1, 2)), ((0, 1), (1, 2))} := by
    rw [stW_succ le_rfl]; dsimp [OMA.S_oeis_a194696.step]
    ext e
    have hcand : ∀ c, c ∈ OMA.S_oeis_a194696.cand RW (stW 1) ↔
        c = ((0, 1), (-1, 2)) ∨ c = ((0, 1), (1, 2)) := by
      intro c
      constructor
      · rintro ⟨o, ho, _, ht, hreg, _⟩
        rw [h1f] at ho; rcases ho with rfl | rfl
        · have he1 : c.1 = (0, 1) := ht.1
          have hdot := ht.2.2.2.1; rw [he1] at hdot
          have hdx := ht.2.1; rw [he1] at hdx
          have hne := ht.2.2.2.2; rw [he1] at hne
          have hcy : c.2.2 = 2 := by dsimp at hdot; omega
          have hcx : c.2.1 = -1 ∨ c.2.1 = 1 := by
            rcases abs_le.mp hdx with ⟨hl, hr⟩
            dsimp at hl hr
            by_cases h0 : c.2.1 = 0
            · exfalso; apply hne; apply Prod.ext <;> simp [h0, hcy]
            · omega
          rcases hcx with hx | hx
          · left; exact Prod.ext he1 (Prod.ext hx hcy)
          · right; exact Prod.ext he1 (Prod.ext hx hcy)
        · exfalso
          have he1 : c.1 = (0, 0) := ht.1
          have hdot := ht.2.2.2.1; rw [he1] at hdot
          have hdx := ht.2.1; rw [he1] at hdx
          have hne := ht.2.2.2.2; rw [he1] at hne
          have hcy : c.2.2 = -1 := by dsimp at hdot; omega
          have hcx : c.2.1 = -1 ∨ c.2.1 = 1 := by
            rcases abs_le.mp hdx with ⟨hl, hr⟩
            dsimp at hl hr
            by_cases h0 : c.2.1 = 0
            · exfalso; apply hne; apply Prod.ext <;> simp [h0, hcy]
            · omega
          change 2 * |c.2.1| ≤ c.2.2 + 2 at hreg
          rcases hcx with hx | hx <;> (rw [hx, hcy] at hreg; norm_num at hreg)
      · rintro (rfl | rfl)
        · refine ⟨((0, 0), (0, 1)), Or.inl rfl, ?_, by simp [OMA.S_oeis_a194696.Turn], by simp [RW], ?_⟩
          · rw [h1]; exact ⟨s((0, 0), (0, 1)), ⟨rfl, Sym2.mem_mk_right _ _⟩, fun _ h => h.1⟩
          · rw [h1]; intro t ht; subst ht; decide
        · refine ⟨((0, 0), (0, 1)), Or.inl rfl, ?_, by simp [OMA.S_oeis_a194696.Turn], by simp [RW], ?_⟩
          · rw [h1]; exact ⟨s((0, 0), (0, 1)), ⟨rfl, Sym2.mem_mk_right _ _⟩, fun _ h => h.1⟩
          · rw [h1]; intro t ht; subst ht; decide
    simp only [Set.mem_setOf_eq, hcand, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl) <;> refine ⟨by tauto, fun f hf hm => ?_⟩ <;>
        rcases hf with rfl | rfl <;> first | rfl | (exfalso; revert hm; decide)
  have h2_edges : (stW 2).1 = {s((0, 0), (0, 1)), s((0, 1), (-1, 2)), s((0, 1), (1, 2))} := by
    rw [stW_succ le_rfl]; dsimp [OMA.S_oeis_a194696.step]
    change (stW 1).1 ∪ edgesOfW (stW 2).2 = _
    rw [h1, h2_front]; ext u; simp [edgesOfW, edgeSetW, eq_comm]
  have hX2 : structureAt 2 = {
      mkEdge (0, 0) (1, 0), mkEdge (0, 0) (-1, 0), mkEdge (0, 0) (0, 1), mkEdge (0, 0) (0, -1),
      mkEdge (1, 0) (2, 1), mkEdge (1, 0) (2, -1),
      mkEdge (-1, 0) (-2, 1), mkEdge (-1, 0) (-2, -1),
      mkEdge (0, 1) (1, 2), mkEdge (0, 1) (-1, 2),
      mkEdge (0, -1) (1, -2), mkEdge (0, -1) (-1, -2)} := by decide +kernel
  constructor
  · intro e he; rw [h2_edges] at he; rw [hX2]
    rcases he with rfl | rfl | rfl
    · exact ⟨mkEdge (0, 0) (0, 1), by simp, sym2_of_mkEdge _ _⟩
    · exact ⟨mkEdge (0, 1) (-1, 2), by simp, sym2_of_mkEdge _ _⟩
    · exact ⟨mkEdge (0, 1) (1, 2), by simp, sym2_of_mkEdge _ _⟩
  · intro p q hp hq hm
    rw [h2_edges]
    rw [hX2] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    all_goals
      have hs : s(p, q) = toSym (mkEdge p q) := (sym2_of_mkEdge p q).symm
      rw [hm] at hs
      simp only [toSym, sym2_of_mkEdge] at hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | (simp [mkEdge, ptLe]; done) | (exfalso; simp [mkEdge, ptLe, D] at hp hq; try omega)
  · intro o ho; rw [h2_front] at ho
    rcases ho with rfl | rfl
    · left; refine ⟨by simp [D], by decide, fun _ => ?_⟩
      change neighbors (structureAt 2) (-1, 2) = {(0, 1)}; decide +kernel
    · left; refine ⟨by simp [D], by decide, fun _ => ?_⟩
      change neighbors (structureAt 2) (1, 2) = {(0, 1)}; decide +kernel
  · intro p u hp hold hnb
    have hV1 : vertices (structureAt 1) = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} := by decide +kernel
    have hV2 : vertices (structureAt 2) = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1),
      (2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (-1, 2), (1, -2), (-1, -2)} := by decide +kernel
    have hp2 : p ∈ vertices (structureAt 2) := (vertex_iff _ _).mpr ⟨u, by rw [hnb]; simp⟩
    rw [hV2] at hp2; rw [hV1] at hold
    rw [h2_front]
    simp only [mem_insert, mem_singleton] at hp2 hold
    rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try (exfalso; apply hold; simp; done)
      try (simp [D] at hp; done)
    · have : u = (0, 1) := by
        have := (show (0, 1) ∈ neighbors (structureAt 2) (1, 2) by decide +kernel)
        rw [hnb, mem_singleton] at this; exact this.symm
      rw [this]; exact Or.inr rfl
    · have : u = (0, 1) := by
        have := (show (0, 1) ∈ neighbors (structureAt 2) (-1, 2) by decide +kernel)
        rw [hnb, mem_singleton] at this; exact this.symm
      rw [this]; exact Or.inl rfl
  · intro o ho; rw [h2_front] at ho; rw [h2_edges]
    rcases ho with rfl | rfl <;> simp

private lemma agreeW_step {n : ℕ} (hn : 2 ≤ n) (ih : AgreeW n) : AgreeW (n + 1) := by
  have hinv := structure_invariants n
  have hcan : ∀ e ∈ structureAt n, mkEdge e.1 e.2 = e := hinv.2.1
  have hunitX : ∀ e ∈ structureAt n, IsUnitPair e.1 e.2 := hinv.2.2
  have hinv1 := structure_invariants (n + 1)
  have hcan1 : ∀ e ∈ structureAt (n + 1), mkEdge e.1 e.2 = e := hinv1.2.1
  have hdeep_nbr : ∀ {p : Point}, D p → Deep p →
      ∀ q, s(p, q) ∈ (stW n).1 ↔ q ∈ neighbors (structureAt n) p := by
    intro p hp hi q
    constructor
    · intro hs
      obtain ⟨t, ht, hts⟩ := ih.subX _ hs
      have heq : t = mkEdge p q := (toSym_eq_iff (hcan t ht) (canon_mk p q)).mp
        (hts.trans (sym2_of_mkEdge p q).symm)
      exact (neighbor_mk hcan p q).mpr (heq ▸ ht)
    · intro hq
      have hdq : D q := interiorNeighbors hi hq
      exact ih.backD p q hp hdq ((neighbor_mk hcan p q).mp hq)
  have hlocate : ∀ {o : WPt × WPt}, o ∈ (stW n).2 →
      OMA.S_oeis_a194696.Exposed (stW n).1 o.2 →
      IsStubOriented n o ∨
      (D o.2 ∧ o.2 ≠ (0, 0) ∧ neighbors (structureAt n) o.2 = {o.1} ∧
        (Deep o.2 ∨ ∃ s : Bool, o.2 = rim s n ∧ o.1 = rim s (n - 1))) := by
    intro o ho hexp
    rcases ih.frontSub o ho with ⟨hd, hne, hnb_fn⟩ | hs
    · have hnb := hnb_fn hexp
      right
      refine ⟨hd, hne, hnb, ?_⟩
      rcases rim_split hd hne with hi | ⟨s, y, hy, hpy⟩
      · exact Or.inl hi
      · right
        have hy_le : y ≤ n := by
          have := xSeenY ((vertex_iff _ _).mpr ⟨o.1, by rw [hnb]; simp⟩)
          rw [hpy] at this; dsimp [rim] at this; omega
        have he1 : mkEdge (rim s y) (rim s (y - 1)) ∈ structureAt n := xEdge s hy hy_le
        have ha : rim s (y - 1) ∈ neighbors (structureAt n) o.2 := by
          rw [hpy]; exact (neighbor_mk hcan _ _).mpr he1
        rw [hnb, mem_singleton] at ha
        have hy_eq : y = n := by
          by_contra hlt
          have hyl : y + 1 ≤ n := by omega
          have he2 : s(o.2, rim s (y + 1)) ∈ (stW n).1 := by
            rw [hpy]; exact ih.backD _ _ (rim_D s y) (rim_D s (y + 1))
              (by rw [mk_swap]; simpa using xEdge s (by omega : 1 ≤ y + 1) hyl)
          have he0 : s(o.2, o.1) ∈ (stW n).1 := by
            rw [Sym2.eq_swap]; exact ih.edgeInW o ho
          rcases hexp with ⟨t, _, huniq⟩
          have heq := (huniq _ ⟨he2, Sym2.mem_mk_left _ _⟩).trans
            (huniq _ ⟨he0, Sym2.mem_mk_left _ _⟩).symm
          rw [Sym2.eq_iff] at heq
          have hpt : rim s (y + 1) = o.1 := by
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exfalso; have := congrArg Prod.snd h; have h2 := congrArg Prod.snd ha; rw [hpy] at this; simp [rim] at this h2; omega
          rw [← ha] at hpt
          have := congrArg Prod.snd hpt; simp [rim] at this; omega
        subst hy_eq
        exact ⟨s, hpy, by simpa using ha.symm⟩
    · exact Or.inl hs
  -- Helper: any edge of X(n) has canonical unit endpoints, so mid2 collision iff eq or oppDiag
  have hmid_free : ∀ {a b : Point}, IsUnitPair a b →
      ((∀ t ∈ (stW n).1, OMA.S_oeis_a194696.mid2 t ≠ OMA.S_oeis_a194696.mid2 s(a, b)) ↔
        mkEdge a b ∉ structureAt n ∧ ¬(isDiag (mkEdge a b) = true ∧ oppDiag (mkEdge a b) ∈ structureAt n)) →
      True := fun _ _ => trivial
  have hmid_fwd : ∀ {a b : Point}, IsUnitPair a b →
      (∀ t ∈ (stW n).1, OMA.S_oeis_a194696.mid2 t ≠ OMA.S_oeis_a194696.mid2 s(a, b)) →
      (D a ∧ (D b ∨ IsStubOriented (n + 1) (a, b))) →
      (Deep a ∨ ∃ s : Bool, a = rim s n ∧ (b - a) ∈ branchDirs (rim s n - rim s (n - 1))) →
      mkEdge a b ∉ structureAt n ∧ ¬(isDiag (mkEdge a b) = true ∧ oppDiag (mkEdge a b) ∈ structureAt n) := by
    intro a b hu hmid ⟨hda, hdb⟩ hwhere
    constructor
    · intro hmem
      rcases hdb with hb | hs
      · exact hmid s(a, b) (ih.backD a b hda hb hmem) rfl
      · rcases hs with ⟨m, hm, hm_eq, heq | heq⟩ <;>
          simp only [Prod.mk.injEq] at heq <;> rcases heq with ⟨rfl, rfl⟩
        · have htip : neighbors (structureAt (2 * m)) ((m : ℤ), 2 * (m : ℤ)) = {((m : ℤ) - 1, 2 * (m : ℤ) - 1)} := by
            have := xTip (s := false) (n := 2 * m) (by omega)
            simpa only [rim, Bool.false_eq_true, if_false, Nat.cast_mul, Nat.cast_ofNat,
              show (2 * (m : ℤ)) / 2 = (m : ℤ) by omega,
              show ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 by omega,
              show (2 * (m : ℤ) - 1) / 2 = (m : ℤ) - 1 by omega] using this
          have hmem' : mkEdge ((m : ℤ), 2 * (m : ℤ)) ((m : ℤ) + 1, 2 * (m : ℤ)) ∈ structureAt (2 * m) := by
            rwa [show n = 2 * m by omega] at hmem
          have hnb := (neighbor_mk (structure_invariants (2 * m)).2.1 _ _).mpr hmem'
          rw [htip, mem_singleton] at hnb
          have := congrArg Prod.snd hnb; omega
        · have htip : neighbors (structureAt (2 * m)) (-(m : ℤ), 2 * (m : ℤ)) = {(-((m : ℤ) - 1), 2 * (m : ℤ) - 1)} := by
            have := xTip (s := true) (n := 2 * m) (by omega)
            simpa only [rim, if_true, Nat.cast_mul, Nat.cast_ofNat,
              show (2 * (m : ℤ)) / 2 = (m : ℤ) by omega,
              show ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 by omega,
              show (2 * (m : ℤ) - 1) / 2 = (m : ℤ) - 1 by omega] using this
          have hmem' : mkEdge (-(m : ℤ), 2 * (m : ℤ)) (-(m : ℤ) - 1, 2 * (m : ℤ)) ∈ structureAt (2 * m) := by
            rwa [show n = 2 * m by omega] at hmem
          have hnb := (neighbor_mk (structure_invariants (2 * m)).2.1 _ _).mpr hmem'
          rw [htip, mem_singleton] at hnb
          have := congrArg Prod.snd hnb; omega
    · rintro ⟨hdg, hopp⟩
      rcases hwhere with hi | ⟨s, rfl, hdir⟩
      · have hda1 : D (a.1, b.2) := by
          unfold Deep at hi; unfold D; rcases hu with ⟨_, _, _, _, _⟩; dsimp; omega
        have hdb1 : D (b.1, a.2) := by
          unfold Deep at hi; unfold D; rcases hu with ⟨_, _, _, _, _⟩; dsimp; omega
        rw [opp_mk] at hopp
        apply hmid s((a.1, b.2), (b.1, a.2)) (ih.backD _ _ hda1 hdb1 hopp)
        exact Prod.ext (by dsimp [OMA.S_oeis_a194696.mid2])
          (by dsimp [OMA.S_oeis_a194696.mid2]; omega)
      · have hb_eq : rim s n + (b - rim s n) = b := by apply Prod.ext <;> simp
        exact rim_clear (s := s) (n := n) (by omega) hdir ⟨by rwa [hb_eq], by rwa [hb_eq]⟩
  -- Helper: any exposed vertex v ∈ D of X(n) with v ≠ (0,0) and (u,v) ∈ (stW n).2 is exposed in (stW n).1
  have hX_exp_to_W : ∀ {v u : Point}, D v → neighbors (structureAt n) v = {u} →
      (u, v) ∈ (stW n).2 → OMA.S_oeis_a194696.Exposed (stW n).1 v := by
    intro v u hdv hnb huv
    refine ⟨s(u, v), ⟨ih.edgeInW (u, v) huv, Sym2.mem_mk_right _ _⟩, ?_⟩
    rintro t ⟨ht, hvt⟩
    obtain ⟨e, he, rfl⟩ := ih.subX t ht
    change v ∈ s(e.1, e.2) at hvt
    rcases Sym2.mem_iff.mp hvt with h1 | h2
    · have hb : e.2 ∈ neighbors (structureAt n) v :=
        (neighbor_mk hcan v e.2).mpr (by rw [h1, hcan e he]; exact he)
      rw [hnb, mem_singleton] at hb; change s(e.1, e.2) = s(u, v); rw [← h1, hb, Sym2.eq_swap]
    · have ha : e.1 ∈ neighbors (structureAt n) v :=
        (neighbor_mk hcan v e.1).mpr (by rw [h2, mk_swap, hcan e he]; exact he)
      rw [hnb, mem_singleton] at ha; change s(e.1, e.2) = s(u, v); rw [← h2, ha]
  -- Forward direction of cand characterization
  have hcand_fwd : ∀ e : WPt × WPt,
      e ∈ OMA.S_oeis_a194696.cand RW (stW n) →
      mkEdge e.1 e.2 ∈ addedEdges (structureAt n) ∧
      D e.1 ∧ (D e.2 ∨ IsStubOriented (n + 1) e) := by
    intro e ⟨o, ho, hexp, ht, hreg, hmid⟩
    rcases hlocate ho hexp with hs | ⟨hd, _, hnb, hwhere⟩
    · exact False.elim (stub_dead hs ht hreg)
    · have hu_o : IsUnitPair o.1 o.2 :=
        isUnitPair_symm (unit_of_neighbor (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt n) o.2))
      obtain ⟨he1, hdir⟩ := (turn_iff_branchDirs_of_unit hu_o).mp ht
      set d : Point := e.2 - e.1
      have he2 : e.2 = o.2 + d := by
        apply Prod.ext <;> dsimp [d] <;> rw [he1] <;> omega
      have hu_e : IsUnitPair e.1 e.2 := by
        rw [he1, he2]; exact branchDir_unit hu_o hdir
      have hD_e1 : D e.1 := he1 ▸ hd
      have hD_e2 : D e.2 ∨ IsStubOriented (n + 1) e := by
        rcases hwhere with hi | ⟨s, hrim, hrim1⟩
        · left
          by_contra hnotD
          have he1_y : e.1.2 ≤ n :=
            xSeenY ((vertex_iff _ _).mpr ⟨o.1, by rw [he1, hnb]; simp⟩)
          have hbe : (e.1.2 % 2 = 0) ∧
              ((e.1.1 = e.1.2 / 2 - 1 ∧ e.2.1 = e.1.2 / 2 ∧ e.2.2 = e.1.2 - 1) ∨
               (e.1.1 = -(e.1.2 / 2) + 1 ∧ e.2.1 = -(e.1.2 / 2) ∧ e.2.2 = e.1.2 - 1)) := by
            unfold Deep at hi; unfold D at hnotD; rcases hu_e with ⟨_, _, _, _, _⟩
            rw [he1] at *; dsimp at *; omega
          rcases hbe.2 with ⟨hx1, hx2, hy2⟩ | ⟨hx1, hx2, hy2⟩
          · have he1_pos : 1 ≤ e.1.2 := by unfold Deep at hi; rw [he1] at *; omega
            have hrim_ed := xEdge false (y := e.1.2.toNat) (n := n) (by omega) (by omega)
            have hs_mem := ih.backD _ _ (rim_D false e.1.2.toNat) (rim_D false (e.1.2.toNat - 1)) hrim_ed
            apply hmid s(rim false e.1.2.toNat, rim false (e.1.2.toNat - 1)) hs_mem
            apply Prod.ext <;> simp [OMA.S_oeis_a194696.mid2, rim] <;> omega
          · have he1_pos : 1 ≤ e.1.2 := by unfold Deep at hi; rw [he1] at *; omega
            have hrim_ed := xEdge true (y := e.1.2.toNat) (n := n) (by omega) (by omega)
            have hs_mem := ih.backD _ _ (rim_D true e.1.2.toNat) (rim_D true (e.1.2.toNat - 1)) hrim_ed
            apply hmid s(rim true e.1.2.toNat, rim true (e.1.2.toNat - 1)) hs_mem
            apply Prod.ext <;> simp [OMA.S_oeis_a194696.mid2, rim] <;> omega
        · have hdir' : d ∈ branchDirs (rim s n - rim s (n - 1)) := by
            rw [hrim, hrim1] at hdir; exact hdir
          rcases rim_step_in_D (s := s) (n := n) (by omega) hdir' with hD | ⟨_, _, hs'⟩
          · left; change D e.2; rw [he2, hrim]; exact hD
          · right; convert hs' using 1; exact Prod.ext (he1.trans hrim) (he2.trans (by rw [hrim]))
      have hwhere_e : Deep e.1 ∨ ∃ s : Bool, e.1 = rim s n ∧ (e.2 - e.1) ∈ branchDirs (rim s n - rim s (n - 1)) := by
        rcases hwhere with hi | ⟨s, hrim, hrim1⟩
        · exact Or.inl (he1 ▸ hi)
        · exact Or.inr ⟨s, he1.trans hrim, by rwa [hrim, hrim1] at hdir⟩
      obtain ⟨hnotmem, hnotopp⟩ := hmid_fwd hu_e hmid ⟨hD_e1, hD_e2⟩ hwhere_e
      have hraw : mkEdge e.1 e.2 ∈ rawCandidates (structureAt n) := by
        refine (raw_witness _ _).mpr ⟨e.1, (vertex_iff _ _).mpr ⟨o.1, by rw [he1, hnb]; simp⟩,
          by rw [he1, hnb, card_singleton], o.1, by rw [he1, hnb]; simp, d, by rwa [he1], ?_⟩
        congr 1; apply Prod.ext <;> dsimp [d] <;> omega
      refine ⟨?_, hD_e1, hD_e2⟩
      rw [no_same_stage_cross n]
      exact mem_filter.mpr ⟨hraw, hnotmem, hnotopp⟩
  -- Reverse direction: every added edge of X(n) with both ends in D comes from some cand in W(n)
  have hcand_back : ∀ p q, D p → D q → mkEdge p q ∈ addedEdges (structureAt n) →
      ∃ e ∈ OMA.S_oeis_a194696.cand RW (stW n), mkEdge e.1 e.2 = mkEdge p q := by
    intro p q hdp hdq hadd
    rw [no_same_stage_cross n] at hadd
    obtain ⟨hraw, hnotmem, hnotopp⟩ := mem_filter.mp hadd
    obtain ⟨v, _, hcard, u, hu, d, hd_dir, hmk⟩ := (raw_witness _ _).mp hraw
    have hfresh : v ∉ vertices (structureAt (n - 1)) :=
      stage_age n hn v (mkEdge p q) ⟨hcard, u, hu, d, hd_dir, hmk⟩ (mem_filter.mpr ⟨hraw, hnotmem, hnotopp⟩)
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have hu_eq : u = w := mem_singleton.mp (hw ▸ hu); subst hu_eq
    have hD_v : D v := by
      have hs : s(v, v + d) = s(p, q) := by
        rw [← sym2_of_mkEdge, show v + d = (v.1 + d.1, v.2 + d.2) from rfl, hmk, sym2_of_mkEdge]
      rw [Sym2.eq_iff] at hs; rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hD_vd : D (v + d) := by
      have hs : s(v, v + d) = s(p, q) := by
        rw [← sym2_of_mkEdge, show v + d = (v.1 + d.1, v.2 + d.2) from rfl, hmk, sym2_of_mkEdge]
      rw [Sym2.eq_iff] at hs; rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have huv : (u, v) ∈ (stW n).2 := ih.frontCov v u hD_v hfresh hw
    have hexp_v : OMA.S_oeis_a194696.Exposed (stW n).1 v := hX_exp_to_W hD_v hw huv
    have hu_uv : IsUnitPair u v :=
      isUnitPair_symm (unit_of_neighbor (by rw [hw]; simp : u ∈ neighbors (structureAt n) v))
    have hturn : OMA.S_oeis_a194696.Turn (u, v) (v, v + d) :=
      (turn_iff_branchDirs_of_unit hu_uv).mpr ⟨rfl, by
        rw [show v + d - v = d by apply Prod.ext <;> simp, show v - u = (v.1 - u.1, v.2 - u.2) from rfl]
        exact hd_dir⟩
    have hreg : v + d ∈ RW := by
      change 2 * |(v + d).1| ≤ (v + d).2 + 2
      unfold D at hD_vd
      by_cases hx : 0 ≤ (v + d).1
      · rw [abs_of_nonneg hx]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hmid : ∀ t ∈ (stW n).1, OMA.S_oeis_a194696.mid2 t ≠ OMA.S_oeis_a194696.mid2 s(v, v + d) := by
      intro t ht hm
      obtain ⟨e', he', rfl⟩ := ih.subX t ht
      have hue' : IsUnitPair e'.1 e'.2 := hunitX e' he'
      have huvd : IsUnitPair v (v + d) := branchDir_unit hu_uv (by
        rw [show v - u = (v.1 - u.1, v.2 - u.2) from rfl]; exact hd_dir)
      have hm' : OMA.S_oeis_a194696.mid2 s(v, v + d) = OMA.S_oeis_a194696.mid2 s(e'.1, e'.2) := hm.symm
      have hmk' : mkEdge v (v + d) = mkEdge p q := hmk
      rcases (mid2_eq_mk_iff huvd hue').mp hm' with heq | ⟨hdg, hopp⟩
      · exact hnotmem (by rw [← hmk', heq, hcan e' he']; exact he')
      · exact hnotopp ⟨by rwa [← hmk'], by rw [← hmk', ← hopp, hcan e' he']; exact he'⟩
    exact ⟨(v, v + d), ⟨(u, v), huv, hexp_v, hturn, hreg, hmid⟩, hmk⟩
  have hplaced_eq : ∀ e : WPt × WPt,
      e ∈ OMA.S_oeis_a194696.cand RW (stW n) →
      (∀ f ∈ OMA.S_oeis_a194696.cand RW (stW n),
        OMA.S_oeis_a194696.mid2 s(f.1, f.2) = OMA.S_oeis_a194696.mid2 s(e.1, e.2) →
        s(f.1, f.2) = s(e.1, e.2)) := by
    intro e he f hf hmid
    obtain ⟨heX, _, _⟩ := hcand_fwd e he
    obtain ⟨hfX, _, _⟩ := hcand_fwd f hf
    have hue : IsUnitPair e.1 e.2 := by
      have := (structure_invariants (n + 1)).2.2 (mkEdge e.1 e.2)
        (by rw [structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ heX)
      rcases mk_cases e.1 e.2 with h | h <;> rw [h] at this
      · exact this
      · exact isUnitPair_symm this
    have huf : IsUnitPair f.1 f.2 := by
      have := (structure_invariants (n + 1)).2.2 (mkEdge f.1 f.2)
        (by rw [structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ hfX)
      rcases mk_cases f.1 f.2 with h | h <;> rw [h] at this
      · exact this
      · exact isUnitPair_symm this
    rcases (mid2_eq_mk_iff hue huf).mp hmid.symm with heq | ⟨hdg, hopp⟩
    · rw [← sym2_of_mkEdge f.1 f.2, ← sym2_of_mkEdge e.1 e.2, heq]
    · exfalso
      have h1 : mkEdge e.1 e.2 ∈ structureAt (n + 1) := by
        rw [structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ heX
      have h2 : oppDiag (mkEdge e.1 e.2) ∈ structureAt (n + 1) := by
        rw [← hopp, structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ hfX
      exact planarHistory (n + 1) e.1 e.2 hdg ⟨h1, h2⟩
  have hfront_eq : (stW (n + 1)).2 = OMA.S_oeis_a194696.cand RW (stW n) := by
    rw [stW_succ (by omega : 1 ≤ n)]; dsimp [OMA.S_oeis_a194696.step]
    ext e; exact ⟨fun h => h.1, fun h => ⟨h, hplaced_eq e h⟩⟩
  have hS_eq : (stW (n + 1)).1 = (stW n).1 ∪ edgesOfW (stW (n + 1)).2 := by
    rw [stW_succ (by omega : 1 ≤ n)]; rfl
  have hsubX1 : ∀ e, e ∈ (stW (n + 1)).1 → ∃ t ∈ structureAt (n + 1), toSym t = e := by
    intro e he
    rw [hS_eq] at he
    rcases he with hold | ⟨o, ho, rfl⟩
    · obtain ⟨t, ht, hts⟩ := ih.subX e hold
      exact ⟨t, x_mono (by omega : n ≤ n + 1) ht, hts⟩
    · rw [hfront_eq] at ho
      obtain ⟨hadd, _, _⟩ := hcand_fwd o ho
      refine ⟨mkEdge o.1 o.2, ?_, sym2_of_mkEdge o.1 o.2⟩
      rw [structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ hadd
  have hbackD1 : ∀ p q, D p → D q → mkEdge p q ∈ structureAt (n + 1) → s(p, q) ∈ (stW (n + 1)).1 := by
    intro p q hp hq hm
    rw [hS_eq]
    rw [structure_next (by omega : 1 ≤ n)] at hm
    rcases mem_union.mp hm with hold | hnew
    · exact Or.inl (ih.backD p q hp hq hold)
    · obtain ⟨e, he, hmk⟩ := hcand_back p q hp hq hnew
      refine Or.inr ⟨e, hfront_eq.symm ▸ he, ?_⟩
      change s(e.1, e.2) = s(p, q)
      rw [← sym2_of_mkEdge e.1 e.2, hmk, sym2_of_mkEdge]
  refine ⟨hsubX1, hbackD1, ?_, ?_, ?_⟩
  · intro o ho
    rw [hfront_eq] at ho
    obtain ⟨hadd, hd1, hd2⟩ := hcand_fwd o ho
    rcases hd2 with hd2 | hs
    · left
      refine ⟨hd2, ?_, ?_⟩
      · intro h0
        have hu_o : IsUnitPair o.1 o.2 := by
          have := hinv1.2.2 (mkEdge o.1 o.2) (by rw [structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ hadd)
          rcases mk_cases o.1 o.2 with h | h <;> rw [h] at this
          · exact this
          · exact isUnitPair_symm this
        have ho1 : o.1 = (0, 1) := by
          rcases hu_o with ⟨hx1, hx2, hy1, hy2, hne⟩
          unfold D at hd1; rw [h0] at hx1 hx2 hy1 hy2 hne; dsimp at hx1 hx2 hy1 hy2
          have hy_eq : o.1.2 = 1 := by
            by_contra h1
            have hy0 : o.1.2 = 0 := by omega
            have hx0 : o.1.1 = 0 := by omega
            exact hne (Prod.ext hx0 hy0)
          exact Prod.ext (by omega) hy_eq
        have hmem1 : mkEdge o.1 o.2 ∈ structureAt 1 := by
          rw [ho1, h0]; decide
        have hmemn : mkEdge o.1 o.2 ∈ structureAt n := x_mono (by omega : 1 ≤ n) hmem1
        rw [no_same_stage_cross n] at hadd
        exact (mem_filter.mp hadd).2.1 hmemn
      · intro hexp
        have ho2_ne : o.2 ≠ (0, 0) := by
          intro h0
          have hu_o : IsUnitPair o.1 o.2 := by
            have := hinv1.2.2 (mkEdge o.1 o.2) (by rw [structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ hadd)
            rcases mk_cases o.1 o.2 with h | h <;> rw [h] at this
            · exact this
            · exact isUnitPair_symm this
          have ho1 : o.1 = (0, 1) := by
            rcases hu_o with ⟨hx1, hx2, hy1, hy2, hne⟩
            unfold D at hd1; rw [h0] at hx1 hx2 hy1 hy2 hne; dsimp at hx1 hx2 hy1 hy2
            have hy_eq : o.1.2 = 1 := by
              by_contra h1
              have hy0 : o.1.2 = 0 := by omega
              have hx0 : o.1.1 = 0 := by omega
              exact hne (Prod.ext hx0 hy0)
            exact Prod.ext (by omega) hy_eq
          have hmemn : mkEdge o.1 o.2 ∈ structureAt n := x_mono (by omega : 1 ≤ n) (by rw [ho1, h0]; decide)
          rw [no_same_stage_cross n] at hadd
          exact (mem_filter.mp hadd).2.1 hmemn
        rcases rim_split hd2 ho2_ne with hi | ⟨s, y, hy, hpy⟩
        · have hinc : ∀ q, s(o.2, q) ∈ (stW (n + 1)).1 ↔ q ∈ neighbors (structureAt (n + 1)) o.2 := by
            intro q
            constructor
            · intro hsq
              obtain ⟨t, ht, hts⟩ := hsubX1 _ hsq
              have heq := (toSym_eq_iff (hcan1 t ht) (canon_mk o.2 q)).mp
                (hts.trans (sym2_of_mkEdge o.2 q).symm)
              exact (neighbor_mk hcan1 o.2 q).mpr (heq ▸ ht)
            · intro hq
              exact hbackD1 o.2 q hd2 (interiorNeighbors hi hq) ((neighbor_mk hcan1 o.2 q).mp hq)
          exact neighbors_eq_of_exposed hinc hexp (by
            rw [hS_eq]; exact Or.inr ⟨o, hfront_eq.symm ▸ ho, Sym2.eq_swap⟩)
        · have hy_le : y ≤ n + 1 := by
            have := xSeenY ((vertex_iff _ _).mpr ⟨o.1, (neighbor_mk hcan1 _ _).mpr (by
              rw [mk_swap, structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ hadd)⟩)
            rw [hpy] at this; dsimp [rim] at this; omega
          by_cases hyeq : y = n + 1
          · subst hyeq
            have htip := xTip (s := s) (n := n + 1) (by omega)
            rw [← hpy] at htip
            have hmem : o.1 ∈ neighbors (structureAt (n + 1)) o.2 :=
              (neighbor_mk hcan1 o.2 o.1).mpr (by
                rw [mk_swap, structure_next (by omega : 1 ≤ n)]; exact mem_union_right _ hadd)
            rw [htip, mem_singleton] at hmem
            rw [htip, hmem]
          · exfalso
            have hb1 := hbackD1 o.2 (rim s (y - 1)) hd2 (rim_D s (y - 1)) (by rw [hpy]; exact xEdge s hy (by omega))
            have hb2 := hbackD1 o.2 (rim s (y + 1)) hd2 (rim_D s (y + 1))
              (by rw [hpy, mk_swap]; simpa using xEdge s (by omega : 1 ≤ y + 1) (by omega))
            rcases hexp with ⟨t, _, huniq⟩
            have heq := (huniq _ ⟨hb1, Sym2.mem_mk_left _ _⟩).trans (huniq _ ⟨hb2, Sym2.mem_mk_left _ _⟩).symm
            rw [Sym2.eq_iff] at heq
            have hpt : rim s (y - 1) = rim s (y + 1) := by
              rcases heq with ⟨_, h⟩ | ⟨_, h'⟩
              · exact h
              · exfalso; have := congrArg Prod.snd h'; rw [hpy] at this; simp [rim] at this; omega
            have := congrArg Prod.snd hpt; dsimp [rim] at this; omega
    · exact Or.inr hs
  · intro p u hdp hfresh hnb
    have hmem : mkEdge p u ∈ structureAt (n + 1) := (neighbor_mk hcan1 p u).mp (by rw [hnb]; simp)
    have hnew : mkEdge p u ∈ addedEdges (structureAt n) := by
      rw [structure_next (by omega : 1 ≤ n)] at hmem
      rcases mem_union.mp hmem with hold | hnew
      · exfalso; exact hfresh ((vertex_iff _ _).mpr ⟨u, (neighbor_mk hcan p u).mpr hold⟩)
      · exact hnew
    have hdu : D u := by
      have hp_ne : p ≠ (0, 0) := by
        intro h0; subst h0
        exact hfresh ((vertex_iff _ _).mpr ⟨(1, 0), (neighbor_mk hcan (0, 0) (1, 0)).mpr
          (x_mono (by omega : 1 ≤ n) (by decide : mkEdge (0, 0) (1, 0) ∈ structureAt 1))⟩)
      rcases rim_split hdp hp_ne with hi | ⟨s, y, hy, hpy⟩
      · exact interiorNeighbors hi (by rw [hnb]; simp : u ∈ neighbors (structureAt (n + 1)) p)
      · have hy_le : y ≤ n + 1 := by
          have := xSeenY ((vertex_iff _ _).mpr ⟨u, by rw [hnb]; simp⟩)
          rw [hpy] at this; dsimp [rim] at this; omega
        by_cases hyeq : y = n + 1
        · subst hyeq
          have htip := xTip (s := s) (n := n + 1) (by omega)
          rw [← hpy] at htip
          have hu_eq : u = rim s n := by
            have := (by rw [hnb]; simp : u ∈ neighbors (structureAt (n + 1)) p)
            rw [htip, mem_singleton] at this; exact this
          rw [hu_eq]; exact rim_D s n
        · exfalso
          exact hfresh ((vertex_iff _ _).mpr ⟨rim s (y - 1),
            (neighbor_mk hcan _ _).mpr (by rw [hpy]; exact xEdge s hy (by omega))⟩)
    obtain ⟨e, he, hmk⟩ := hcand_back p u hdp hdu hnew
    have hmk_s : s(e.1, e.2) = s(p, u) := by rw [← sym2_of_mkEdge e.1 e.2, hmk, sym2_of_mkEdge]
    have he1_old : e.1 ∈ vertices (structureAt n) := by
      rcases he with ⟨o, ho, _, htr, _, _⟩
      obtain ⟨t, ht, hts⟩ := ih.subX _ (ih.edgeInW o ho)
      have hmem_t : e.1 ∈ s(t.1, t.2) := by
        change e.1 ∈ toSym t; rw [hts, htr.1]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hmem_t with h1 | h2
      · exact (vertex_iff _ _).mpr ⟨t.2, (neighbor_mk hcan e.1 t.2).mpr (by rw [h1, hcan t ht]; exact ht)⟩
      · exact (vertex_iff _ _).mpr ⟨t.1, (neighbor_mk hcan e.1 t.1).mpr (by rw [h2, mk_swap, hcan t ht]; exact ht)⟩
    rw [Sym2.eq_iff] at hmk_s
    have he_eq : e = (u, p) := by
      rcases hmk_s with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact False.elim (hfresh (h1 ▸ he1_old))
      · exact Prod.ext h1 h2
    rw [hfront_eq, ← he_eq]; exact he
  · intro o ho
    rw [hS_eq]; exact Or.inr ⟨o, ho, rfl⟩

private lemma agreeW_all {n : ℕ} (hn : 2 ≤ n) : AgreeW n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact agreeW_two
      | succ k => exact agreeW_step (by omega) (ih (by omega))

/-! ## Stage 3: `a194441 (2 ^ k + 1) = 4` for ALL `k ≥ 1` -/

private theorem a194441_pow2_succ_eq_four (h1 : H1_x) (h2 : H2_x) (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_oeis_a194696.a194441 (2 ^ k + 1) = 4 := by
  set T := 2 ^ k
  set h := 2 ^ (k - 1)
  have hT2 : 2 ≤ T := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have hT_eq : T = 2 * h := by
    dsimp [T, h]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hA16 : a (T + 1) = 16 := P7R1.main_x h1 h2 k hk
  have htips := (dyadic_iff_no_other_tip k hk).mp hA16
  have hW : AgreeW T := agreeW_all hT2
  have hW1 : AgreeW (T + 1) := agreeW_all (by omega)
  have hT_even : T % 2 = 0 := by omega
  -- Exact 4 edges at stage T + 1
  set E4 : Set (Sym2 WPt) := {
    s((-(h : ℤ), (T : ℤ)), (-(h : ℤ), (T : ℤ) + 1)),
    s(((h : ℤ), (T : ℤ)), ((h : ℤ), (T : ℤ) + 1)),
    s((-(h : ℤ), (T : ℤ)), (-(h : ℤ) - 1, (T : ℤ))),
    s(((h : ℤ), (T : ℤ)), ((h : ℤ) + 1, (T : ℤ)))}
  have hE4_card : E4.ncard = 4 := by
    have hne : ∀ (a b : Sym2 WPt), OMA.S_oeis_a194696.mid2 a ≠ OMA.S_oeis_a194696.mid2 b → a ≠ b :=
      fun _ _ hm heq => hm (congrArg OMA.S_oeis_a194696.mid2 heq)
    rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hne _ _ ?_, hne _ _ ?_, hne _ _ ?_⟩ <;> simp [OMA.S_oeis_a194696.mid2] <;> omega),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hne _ _ ?_, hne _ _ ?_⟩ <;> simp [OMA.S_oeis_a194696.mid2] <;> omega),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_singleton_iff]
        exact hne _ _ (by simp [OMA.S_oeis_a194696.mid2]; omega)),
      Set.ncard_singleton]
  -- Show edgesOfW (stW (T + 1)).2 = E4
  have hrim_eq : ∀ s : Bool, rim s T = (if s then -(h : ℤ) else (h : ℤ), (T : ℤ)) := by
    intro s; cases s <;> simp [rim] <;> omega
  have hEq : edgesOfW (stW (T + 1)).2 = E4 := by
    ext u
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [stW_succ (by omega : 1 ≤ T)] at he
      rcases he.1 with ⟨o, ho, hexp, ht, hreg, hmid⟩
      rcases hW.frontSub o ho with ⟨hdo, _, hnb_fn⟩ | hs
      · have hnb := hnb_fn hexp
        have hv_mem : o.2 ∈ vertices (structureAt T) := (vertex_iff _ _).mpr ⟨o.1, by rw [hnb]; simp⟩
        have hraw_e : mkEdge e.1 e.2 ∈ freeCandidates (structureAt T) := by
          have hu_o : IsUnitPair o.1 o.2 :=
            isUnitPair_symm (unit_of_neighbor (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2))
          obtain ⟨he1, hdir⟩ := (turn_iff_branchDirs_of_unit hu_o).mp ht
          set d := e.2 - e.1
          have he2 : e.2 = o.2 + d := by apply Prod.ext <;> dsimp [d] <;> rw [he1] <;> omega
          have hraw' : mkEdge e.1 e.2 ∈ rawCandidates (structureAt T) :=
            (raw_witness _ _).mpr ⟨e.1, he1 ▸ hv_mem, by rw [he1, hnb, card_singleton],
              o.1, by rw [he1, hnb]; simp, d, by rwa [he1], by
                congr 1; apply Prod.ext <;> dsimp [d] <;> omega⟩
          -- Use hW to show free!
          have hu_e := branchDir_unit hu_o hdir
          have hwhere : Deep e.1 ∨ ∃ s : Bool, e.1 = rim s T := by
            rcases rim_split (he1 ▸ hdo) (by
              intro h0; have := x_not_origin hnb; exact this (he1.symm.trans h0)) with hi | ⟨s, y, hy, hpy⟩
            · exact Or.inl hi
            · right
              have hy_le : y ≤ T := by
                have := xSeenY (he1 ▸ hv_mem); rw [hpy] at this; dsimp [rim] at this; omega
              by_cases hyeq : y = T
              · exact ⟨s, by rwa [hyeq] at hpy⟩
              · exfalso
                have hb1 := hW.backD e.1 (rim s (y - 1)) (he1 ▸ hdo) (rim_D s (y - 1))
                  (by rw [hpy]; exact xEdge s hy (by omega))
                have hb2 := hW.backD e.1 (rim s (y + 1)) (he1 ▸ hdo) (rim_D s (y + 1))
                  (by rw [hpy, mk_swap]; simpa using xEdge s (by omega : 1 ≤ y + 1) (by omega))
                rcases hexp with ⟨t, _, huniq⟩
                have heq := (huniq _ ⟨hb1, he1 ▸ Sym2.mem_mk_left _ _⟩).trans
                  (huniq _ ⟨hb2, he1 ▸ Sym2.mem_mk_left _ _⟩).symm
                rw [Sym2.eq_iff] at heq
                have hpt : rim s (y - 1) = rim s (y + 1) := by
                  rcases heq with ⟨_, h'⟩ | ⟨_, h''⟩
                  · exact h'
                  · exfalso; have := congrArg Prod.snd h''; rw [hpy] at this; simp [rim] at this; omega
                have := congrArg Prod.snd hpt; dsimp [rim] at this; omega
          refine mem_filter.mpr ⟨hraw', ?_, ?_⟩
          · intro hmem
            rcases hwhere with hi | ⟨s, hrim⟩
            · have hDe2 := interiorNeighbors hi ((neighbor_mk (structure_invariants T).2.1 e.1 e.2).mpr hmem)
              exact hmid s(e.1, e.2) (hW.backD e.1 e.2 (he1 ▸ hdo) hDe2 hmem) rfl
            · have htip' := xTip (s := s) (n := T) (by omega)
              rw [← hrim] at htip'
              have ho1_eq : o.1 = rim s (T - 1) := by
                have := (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2)
                rw [← he1, htip', mem_singleton] at this; exact this
              have hdir' : d ∈ branchDirs (rim s T - rim s (T - 1)) := by
                have ho2_eq : o.2 = rim s T := he1.symm.trans hrim
                dsimp only [d]; rw [ho2_eq, ho1_eq] at hdir; exact hdir
              rcases rim_step_in_D (s := s) (n := T) (by omega) hdir' with hD2 | ⟨_, _, hs'⟩
              · exact hmid s(e.1, e.2) (hW.backD e.1 e.2 (he1 ▸ hdo) (by change D e.2; rw [he2, he1.symm.trans hrim]; exact hD2) hmem) rfl
              · have hnb' := (neighbor_mk (structure_invariants T).2.1 e.1 e.2).mpr hmem
                rw [htip', mem_singleton] at hnb'
                have := congrArg Prod.snd hnb'; rcases hs' with ⟨m, _, hmT, heq | heq⟩ <;>
                  (have heq2 := congrArg Prod.snd heq; dsimp only at heq2; rw [he2, he1.symm.trans hrim, heq2] at this; dsimp [rim] at this; omega)
          · rintro ⟨hdg, hopp⟩
            rcases hwhere with hi | ⟨s, hrim⟩
            · have hda1 : D (e.1.1, e.2.2) := by
                unfold Deep at hi; unfold D; rw [he1, he2] at *; have := hi.1; have := hi.2
                rcases hu_e with ⟨_, _, _, _, _⟩; dsimp at *; omega
              have hdb1 : D (e.2.1, e.1.2) := by
                unfold Deep at hi; unfold D; rw [he1, he2] at *; have := hi.1; have := hi.2
                rcases hu_e with ⟨_, _, _, _, _⟩; dsimp at *; omega
              rw [opp_mk] at hopp
              apply hmid s((e.1.1, e.2.2), (e.2.1, e.1.2)) (hW.backD _ _ hda1 hdb1 hopp)
              exact Prod.ext (by dsimp [OMA.S_oeis_a194696.mid2])
                (by dsimp [OMA.S_oeis_a194696.mid2]; omega)
            · have htip' := xTip (s := s) (n := T) (by omega)
              rw [← hrim] at htip'
              have ho1_eq : o.1 = rim s (T - 1) := by
                have := (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2)
                rw [← he1, htip', mem_singleton] at this; exact this
              have hdir' : d ∈ branchDirs (rim s T - rim s (T - 1)) := by
                have ho2_eq : o.2 = rim s T := he1.symm.trans hrim
                dsimp only [d]; rw [ho2_eq, ho1_eq] at hdir; exact hdir
              have he2_eq : rim s T + d = e.2 := by rw [← he1.symm.trans hrim, ← he2]
              exact rim_clear (s := s) (n := T) (by omega) hdir' ⟨by rwa [he2_eq, ← hrim], by rwa [he2_eq, ← hrim]⟩
        have hfresh : o.2 ∉ vertices (structureAt (T - 1)) := by
          have hu_o : IsUnitPair o.1 o.2 :=
            isUnitPair_symm (unit_of_neighbor (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2))
          obtain ⟨he1, hdir⟩ := (turn_iff_branchDirs_of_unit hu_o).mp ht
          exact stage_age T hT2 o.2 (mkEdge e.1 e.2)
            ⟨by rw [hnb, card_singleton], o.1, by rw [hnb]; simp, e.2 - e.1, by
              rw [show o.2 - o.1 = (o.2.1 - o.1.1, o.2.2 - o.1.2) from rfl] at hdir; exact hdir,
              by rw [show o.2 = e.1 from he1.symm]; congr 1; apply Prod.ext <;> simp⟩ hraw_e
        have hin_tips := htips ((mem_freshLeaves).mpr ⟨hv_mem, hfresh, by rw [hnb, card_singleton]⟩)
        have hcoord := (frontierTips_coordinates T o.2.1 o.2.2).mp hin_tips
        have hcases : o.2 = (-(h : ℤ), (T : ℤ)) ∨ o.2 = ((h : ℤ), (T : ℤ)) := by
          have hT_z : (T : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hT_eq
          unfold D at hdo; rcases hcoord with ⟨hx, hy⟩ | ⟨hy, hx⟩
          · dsimp only at hx hy; exfalso; rcases hx with hx | hx <;> omega
          · dsimp only at hx hy; rcases hy with hy | hy <;> rcases hx with hx | hx
            · right; exact Prod.ext (by omega) hy
            · left; exact Prod.ext (by omega) hy
            · exfalso; omega
            · exfalso; omega
        rcases hcases with ho2 | ho2
        · have htip' : neighbors (structureAt T) o.2 = {rim true (T - 1)} := by
            have hr : rim true T = (-(h : ℤ), (T : ℤ)) := by simpa using hrim_eq true
            rw [ho2, ← hr]; exact xTip (by omega)
          have hu_eq : o.1 = rim true (T - 1) := by
            have := (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2)
            rw [htip', mem_singleton] at this; exact this
          have hdir : e.2 - e.1 ∈ branchDirs (rim true T - rim true (T - 1)) := by
            have hu_o : IsUnitPair o.1 o.2 :=
              isUnitPair_symm (unit_of_neighbor (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2))
            have := ((turn_iff_branchDirs_of_unit hu_o).mp ht).2
            have hr : rim true T = (-(h : ℤ), (T : ℤ)) := by simpa using hrim_eq true
            rw [hu_eq, ho2, ← hr] at this; exact this
          rcases rim_dir (by omega : 1 ≤ T) hdir with ⟨ho, _⟩ | ⟨_, hd1 | hd1⟩
          · omega
          · right; right; left; change s(e.1, e.2) = _
            have h1 : e.1 = (-(h : ℤ), (T : ℤ)) := ht.1.trans ho2
            have h2 : e.2 = (-(h : ℤ) - 1, (T : ℤ)) := by
              have hx := congrArg Prod.fst hd1
              have hy := congrArg Prod.snd hd1
              apply Prod.ext <;> dsimp at hx hy <;> rw [h1] at hx hy <;> omega
            rw [h1, h2]
          · left; change s(e.1, e.2) = _
            have h1 : e.1 = (-(h : ℤ), (T : ℤ)) := ht.1.trans ho2
            have h2 : e.2 = (-(h : ℤ), (T : ℤ) + 1) := by
              have hx := congrArg Prod.fst hd1
              have hy := congrArg Prod.snd hd1
              apply Prod.ext <;> dsimp at hx hy <;> rw [h1] at hx hy <;> omega
            rw [h1, h2]
        · have htip' : neighbors (structureAt T) o.2 = {rim false (T - 1)} := by
            have hr : rim false T = ((h : ℤ), (T : ℤ)) := by simpa using hrim_eq false
            rw [ho2, ← hr]; exact xTip (by omega)
          have hu_eq : o.1 = rim false (T - 1) := by
            have := (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2)
            rw [htip', mem_singleton] at this; exact this
          have hdir : e.2 - e.1 ∈ branchDirs (rim false T - rim false (T - 1)) := by
            have hu_o : IsUnitPair o.1 o.2 :=
              isUnitPair_symm (unit_of_neighbor (by rw [hnb]; simp : o.1 ∈ neighbors (structureAt T) o.2))
            have := ((turn_iff_branchDirs_of_unit hu_o).mp ht).2
            have hr : rim false T = ((h : ℤ), (T : ℤ)) := by simpa using hrim_eq false
            rw [hu_eq, ho2, ← hr] at this; exact this
          rcases rim_dir (by omega : 1 ≤ T) hdir with ⟨ho, _⟩ | ⟨_, hd1 | hd1⟩
          · omega
          · right; right; right; change s(e.1, e.2) = _
            have h1 : e.1 = ((h : ℤ), (T : ℤ)) := ht.1.trans ho2
            have h2 : e.2 = ((h : ℤ) + 1, (T : ℤ)) := by
              have hx := congrArg Prod.fst hd1
              have hy := congrArg Prod.snd hd1
              apply Prod.ext <;> dsimp at hx hy <;> rw [h1] at hx hy <;> omega
            rw [h1, h2]
          · right; left; change s(e.1, e.2) = _
            have h1 : e.1 = ((h : ℤ), (T : ℤ)) := ht.1.trans ho2
            have h2 : e.2 = ((h : ℤ), (T : ℤ) + 1) := by
              have hx := congrArg Prod.fst hd1
              have hy := congrArg Prod.snd hd1
              apply Prod.ext <;> dsimp at hx hy <;> rw [h1] at hx hy <;> omega
            rw [h1, h2]
      · exact False.elim (stub_dead hs ht hreg)
    · -- Reverse: all 4 edges of E4 are in edgesOfW (stW (T+1)).2
      intro hu
      have hsub_add : ∀ (s : Bool) (d : Point), d ∈ branchDirs (rim s T - rim s (T - 1)) →
          s(rim s T, rim s T + d) ∈ edgesOfW (stW (T + 1)).2 := by
        intro s d hdir
        have htip_s := xTip (s := s) (n := T) (by omega)
        have hfresh_s : rim s T ∉ vertices (structureAt (T - 1)) := by
          intro hold
          have := xSeenY hold; dsimp [rim] at this; omega
        have hov : (rim s (T - 1), rim s T) ∈ (stW T).2 :=
          hW.frontCov (rim s T) (rim s (T - 1)) (rim_D s T) hfresh_s htip_s
        have hexp_s : OMA.S_oeis_a194696.Exposed (stW T).1 (rim s T) := by
          refine ⟨s(rim s (T - 1), rim s T), ⟨hW.edgeInW _ hov, Sym2.mem_mk_right _ _⟩, ?_⟩
          rintro t ⟨ht, hp⟩
          obtain ⟨e', he', rfl⟩ := hW.subX t ht
          change rim s T ∈ s(e'.1, e'.2) at hp
          rcases Sym2.mem_iff.mp hp with h1 | h2
          · have hb := (neighbor_mk (structure_invariants T).2.1 (rim s T) e'.2).mpr
              (by rw [h1, (structure_invariants T).2.1 e' he']; exact he')
            rw [htip_s, mem_singleton] at hb; change s(e'.1, e'.2) = _; rw [← h1, hb, Sym2.eq_swap]
          · have ha := (neighbor_mk (structure_invariants T).2.1 (rim s T) e'.1).mpr
              (by rw [h2, mk_swap, (structure_invariants T).2.1 e' he']; exact he')
            rw [htip_s, mem_singleton] at ha; change s(e'.1, e'.2) = _; rw [← h2, ha]
        have hunit_s : IsUnitPair (rim s (T - 1)) (rim s T) :=
          isUnitPair_symm (unit_of_neighbor (by rw [htip_s]; simp : rim s (T - 1) ∈ neighbors (structureAt T) (rim s T)))
        have hturn_s : OMA.S_oeis_a194696.Turn (rim s (T - 1), rim s T) (rim s T, rim s T + d) :=
          (turn_iff_branchDirs_of_unit hunit_s).mpr ⟨rfl, by simpa using hdir⟩
        have hreg_s : rim s T + d ∈ RW := by
          rcases rim_step_in_D (s := s) (n := T) (by omega) hdir with hD | ⟨_, _, hs'⟩
          · change 2 * |(rim s T + d).1| ≤ (rim s T + d).2 + 2
            unfold D at hD
            by_cases hx : 0 ≤ (rim s T + d).1
            · rw [abs_of_nonneg hx]; omega
            · rw [abs_of_neg (by omega)]; omega
          · rcases rim_dir (by omega : 1 ≤ T) hdir with ⟨ho, _⟩ | ⟨_, rfl | rfl⟩
            · omega
            · cases s
              · simp only [RW, Set.mem_ofPred_eq, rim, Bool.false_eq_true, if_false, Prod.fst_add, Prod.snd_add]
                rw [abs_of_nonneg (by omega)]; omega
              · simp only [RW, Set.mem_ofPred_eq, rim, if_true, Prod.fst_add, Prod.snd_add]
                rw [abs_of_nonpos (by omega)]; omega
            · cases s
              · simp only [RW, Set.mem_ofPred_eq, rim, Bool.false_eq_true, if_false, Prod.fst_add, Prod.snd_add]
                rw [abs_of_nonneg (by omega)]; omega
              · simp only [RW, Set.mem_ofPred_eq, rim, if_true, Prod.fst_add, Prod.snd_add]
                rw [abs_of_nonpos (by omega)]; omega
        have hmid_s : ∀ t ∈ (stW T).1, OMA.S_oeis_a194696.mid2 t ≠ OMA.S_oeis_a194696.mid2 s(rim s T, rim s T + d) := by
          intro t ht hm
          obtain ⟨e', he', rfl⟩ := hW.subX t ht
          have he'_y : ∀ p ∈ s(e'.1, e'.2), p.2 ≤ T := fun p hp => by
            rcases Sym2.mem_iff.mp hp with h1 | h2
            · exact xSeenY ((vertex_iff _ _).mpr ⟨e'.2, (neighbor_mk (structure_invariants T).2.1 p e'.2).mpr
                (by rw [h1, (structure_invariants T).2.1 e' he']; exact he')⟩)
            · exact xSeenY ((vertex_iff _ _).mpr ⟨e'.1, (neighbor_mk (structure_invariants T).2.1 p e'.1).mpr
                (by rw [h2, mk_swap, (structure_invariants T).2.1 e' he']; exact he')⟩)
          have ha := he'_y e'.1 (Sym2.mem_mk_left _ _)
          have hb := he'_y e'.2 (Sym2.mem_mk_right _ _)
          have hmy := congrArg Prod.snd hm
          rcases rim_dir (by omega : 1 ≤ T) hdir with ⟨ho, _⟩ | ⟨_, rfl | rfl⟩
          · omega
          · have heq := (mid2_eq_mk_iff (branchDir_unit hunit_s hdir) ((structure_invariants T).2.2 _ he')).mp hm.symm
            rcases heq with heq | ⟨hdg, _⟩
            · have hnb := (neighbor_mk (structure_invariants T).2.1 (rim s T) (rim s T + (if s then -1 else 1, 0))).mpr
                (by rw [heq, (structure_invariants T).2.1 _ he']; exact he')
              rw [htip_s, mem_singleton] at hnb
              have := congrArg Prod.snd hnb; cases s <;> simp [rim] at this <;> omega
            · rw [diag_mk] at hdg; cases s <;> simp [rim] at hdg
          · change e'.1.2 + e'.2.2 = (rim s T).2 + (rim s T + (0, 1)).2 at hmy
            simp [rim] at hmy; omega
        have hcand_s : (rim s T, rim s T + d) ∈ OMA.S_oeis_a194696.cand RW (stW T) :=
          ⟨(rim s (T - 1), rim s T), hov, hexp_s, hturn_s, hreg_s, hmid_s⟩
        have hplaced_s : (rim s T, rim s T + d) ∈ (stW (T + 1)).2 := by
          rw [stW_succ (by omega : 1 ≤ T)]; dsimp [OMA.S_oeis_a194696.step]
          refine ⟨hcand_s, fun f hf hm => ?_⟩
          -- Crossings impossible in X (same proof as agreeW_step hplaced_eq)
          have hf_y : f.1.2 ≤ T := by
            rcases hf with ⟨o', ho', _, htr', _, _⟩
            obtain ⟨t', ht', hts'⟩ := hW.subX _ (hW.edgeInW o' ho')
            have := xSeenY ((vertex_iff _ _).mpr ⟨o'.1, by
              have := (toSym_eq_iff ((structure_invariants T).2.1 _ ht') (canon_mk o'.1 o'.2)).mp
                (hts'.trans (sym2_of_mkEdge o'.1 o'.2).symm)
              exact (neighbor_mk (structure_invariants T).2.1 o'.2 o'.1).mpr (by rw [mk_swap, ← this]; exact ht')⟩)
            rwa [← htr'.1] at this
          have hdy : |f.2.2 - f.1.2| ≤ 1 := by rcases hf with ⟨_, _, _, htr', _, _⟩; exact htr'.2.2.1
          have hdx : |f.2.1 - f.1.1| ≤ 1 := by rcases hf with ⟨_, _, _, htr', _, _⟩; exact htr'.2.1
          have hmy := congrArg Prod.snd hm
          have hmx := congrArg Prod.fst hm
          rcases rim_dir (by omega : 1 ≤ T) hdir with ⟨ho, _⟩ | ⟨_, rfl | rfl⟩
          · omega
          · -- Horizontal stub: mid2.2 = 2T ⇒ f.1.2 = T, f.2.2 = T; by hW.frontSub + htips, f.1 ∈ {(±h, T)}
            rw [hrim_eq s] at hmx hmy
            simp [OMA.S_oeis_a194696.mid2] at hmx hmy
            rcases abs_le.mp hdy with ⟨hdyl, hdyr⟩
            rcases abs_le.mp hdx with ⟨hdxl, hdxr⟩
            have hf1y : f.1.2 = T := by omega
            have hf2y : f.2.2 = T := by omega
            rcases hf with ⟨o', ho', _, htr', hreg', _⟩
            rcases hW.frontSub o' ho' with ⟨hd', _, _⟩ | hs'
            · have hf1_in : D f.1 := htr'.1 ▸ hd'
              have hf1x : -(h : ℤ) ≤ f.1.1 ∧ f.1.1 ≤ (h : ℤ) := by unfold D at hf1_in; omega
              have hsame : f.1 = rim s T := by
                rw [hrim_eq s]; apply Prod.ext <;> cases s <;> simp at hmx ⊢ <;> omega
              have hf2_eq : f.2 = rim s T + (if s then -1 else 1, 0) := by
                rw [hrim_eq s]; apply Prod.ext <;> cases s <;> simp at hmx hmy hsame ⊢ <;> omega
              rw [hsame, hf2_eq]
            · exact False.elim (stub_dead hs' htr' hreg')
          · rw [hrim_eq s] at hmx hmy
            simp [OMA.S_oeis_a194696.mid2] at hmx hmy
            rcases abs_le.mp hdy with ⟨hdyl, hdyr⟩
            rcases abs_le.mp hdx with ⟨hdxl, hdxr⟩
            have hf1y : f.1.2 = T := by omega
            have hf2y : f.2.2 = T + 1 := by omega
            rcases hf with ⟨o', ho', _, htr', hreg', _⟩
            rcases hW.frontSub o' ho' with ⟨hd', _, _⟩ | hs'
            · have hf1_in : D f.1 := htr'.1 ▸ hd'
              have hf1x : -(h : ℤ) ≤ f.1.1 ∧ f.1.1 ≤ (h : ℤ) := by unfold D at hf1_in; omega
              have hsame : f.1 = rim s T := by
                rw [hrim_eq s]; apply Prod.ext <;> cases s <;> simp at hmx ⊢ <;> omega
              have hf2_eq : f.2 = rim s T + (0, 1) := by
                rw [hrim_eq s]; apply Prod.ext <;> cases s <;> simp at hmx hmy hsame ⊢ <;> omega
              rw [hsame, hf2_eq]
            · exact False.elim (stub_dead hs' htr' hreg')
        exact ⟨(rim s T, rim s T + d), hplaced_s, rfl⟩
      rcases hu with rfl | rfl | rfl | rfl
      · simpa [hrim_eq true] using hsub_add true (0, 1) (by rw [rim_delta (by omega)]; simp [hT_even, branchDirs])
      · simpa [hrim_eq false] using hsub_add false (0, 1) (by rw [rim_delta (by omega)]; simp [hT_even, branchDirs])
      · simpa [hrim_eq true, sub_eq_add_neg] using hsub_add true (-1, 0) (by rw [rim_delta (by omega)]; simp [hT_even, branchDirs])
      · simpa [hrim_eq false] using hsub_add false (1, 0) (by rw [rim_delta (by omega)]; simp [hT_even, branchDirs])
  rw [a194441_eq (by omega : 1 ≤ T + 1), hEq, hE4_card]

end P7W



/-!
# Stage 4: Minimal Weakest `ResetHyp → Main` Conditional Reduction (`oeis-a194696`)

Proves:
  `a194441 (2 ^ k + 1) = 4  →  ∀ n, 1 ≤ n ≤ 2 ^ (k - 1) + 1 → a194441 (2 ^ k + n) = 2 * a194693 n`
and hence
  `(∀ᶠ k in Filter.atTop, a194441 (2 ^ k + 1) = 4) → type_of% @OMA.S_oeis_a194696.main`.

Zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace P7S4

open OMA.S_oeis_a194696

/-! ## Definitions -/

private def R_W : Set Pt := {p | 2 * |p.1| ≤ p.2 + 2}
private def R_C : Set Pt := {p | 0 ≤ 2 * p.1 + p.2 + 2}

private def I_W : Set (Pt × Pt) := {((0, 0), (0, 1)), ((0, 1), (0, 0))}
private def I_C : Set (Pt × Pt) := {((0, 0), (-1, 0)), ((0, 0), (0, 1))}

private def B_C : Set (Sym2 Pt) :=
  {t | ∃ i : ℤ, 0 ≤ i ∧ (t = s((2 * i, 0), (2 * i + 1, -1)) ∨
    t = s((2 * i + 1, -1), (2 * i + 2, 0)))}

private def edgeSet (e : Pt × Pt) : Sym2 Pt := s(e.1, e.2)
private def edgesOf (F : Set (Pt × Pt)) : Set (Sym2 Pt) := edgeSet '' F

private def stW (t : ℕ) : Set (Sym2 Pt) × Set (Pt × Pt) :=
  (step R_W)^[t - 1] (edgesOf I_W, I_W)

private def stC (n : ℕ) : Set (Sym2 Pt) × Set (Pt × Pt) :=
  (step R_C)^[n - 1] (B_C ∪ edgesOf I_C, I_C)

private def A_C : ℕ → Set (Sym2 Pt)
  | 0 => ∅
  | 1 => edgesOf I_C
  | n + 2 => A_C (n + 1) ∪ edgesOf (stC (n + 2)).2

private def placed (R : Set Pt) (st : Set (Sym2 Pt) × Set (Pt × Pt)) : Set (Pt × Pt) :=
  {e | e ∈ cand R st ∧
    ∀ f ∈ cand R st, mid2 s(f.1, f.2) = mid2 s(e.1, e.2) → s(f.1, f.2) = s(e.1, e.2)}

private lemma step_eq (R : Set Pt) (st : Set (Sym2 Pt) × Set (Pt × Pt)) :
    step R st = (st.1 ∪ edgesOf (placed R st), placed R st) := rfl

private lemma stW_succ {t : ℕ} (ht : 1 ≤ t) : stW (t + 1) = step R_W (stW t) := by
  unfold stW
  have : t + 1 - 1 = (t - 1) + 1 := by omega
  rw [this, Function.iterate_succ_apply']

private lemma stC_succ {n : ℕ} (hn : 1 ≤ n) : stC (n + 1) = step R_C (stC n) := by
  unfold stC
  have : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [this, Function.iterate_succ_apply']

private lemma a194441_eq {n : ℕ} (hn : 1 ≤ n) :
    a194441 n = (edgesOf (stW n).2).ncard := by
  unfold a194441 added stW R_W I_W edgesOf edgeSet
  have hne : n ≠ 0 := by omega
  simp [hne]

private lemma a194693_eq {n : ℕ} (hn : 1 ≤ n) :
    a194693 n = (edgesOf (stC n).2).ncard := by
  unfold a194693 added stC R_C B_C I_C edgesOf edgeSet
  have hne : n ≠ 0 := by omega
  simp [hne]

private lemma mid2_mk (a b : Pt) : mid2 s(a, b) = (a.1 + b.1, a.2 + b.2) := by
  change a + b = (a.1 + b.1, a.2 + b.2)
  rfl

private lemma sym2_mem_eq {a b p : Pt} : p ∈ s(a, b) ↔ p = a ∨ p = b := by
  simp [Sym2.mem_iff]

/-! ## Lemma 1: Basic Invariants, Finiteness, and Affine Symmetries -/

private lemma iter_invariants (R : Set Pt) (S₀ : Set (Sym2 Pt)) (F₀ : Set (Pt × Pt))
    (h0 : edgesOf F₀ ⊆ S₀) :
    ∀ m : ℕ, S₀ ⊆ ((step R)^[m] (S₀, F₀)).1 ∧
      edgesOf ((step R)^[m] (S₀, F₀)).2 ⊆ ((step R)^[m] (S₀, F₀)).1 := by
  intro m
  induction m with
  | zero => exact ⟨subset_rfl, h0⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', step_eq]
    exact ⟨ih.1.trans Set.subset_union_left, Set.subset_union_right⟩

private lemma front_sub_stW {t : ℕ} : edgesOf (stW t).2 ⊆ (stW t).1 :=
  (iter_invariants R_W (edgesOf I_W) I_W subset_rfl (t - 1)).2

private lemma stW_mono {t : ℕ} (ht : 1 ≤ t) : (stW t).1 ⊆ (stW (t + 1)).1 := by
  rw [stW_succ ht, step_eq]
  exact Set.subset_union_left

private lemma stC_edges_eq {n : ℕ} (hn : 1 ≤ n) : (stC n).1 = B_C ∪ A_C n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change B_C ∪ edgesOf I_C = B_C ∪ edgesOf I_C
      rfl
    | succ m =>
      rw [stC_succ (by omega : 1 ≤ m + 1), step_eq]
      change (stC (m + 1)).1 ∪ edgesOf (placed R_C (stC (m + 1))) =
        B_C ∪ (A_C (m + 1) ∪ edgesOf (stC (m + 2)).2)
      have hpl : placed R_C (stC (m + 1)) = (stC (m + 2)).2 := by
        rw [stC_succ (by omega : 1 ≤ m + 1), step_eq]
      rw [hpl, ih (by omega), Set.union_assoc]

private lemma B_C_sub_stC {n : ℕ} (hn : 1 ≤ n) : B_C ⊆ (stC n).1 := by
  rw [stC_edges_eq hn]; exact Set.subset_union_left

private lemma A_C_sub_stC {n : ℕ} (hn : 1 ≤ n) : A_C n ⊆ (stC n).1 := by
  rw [stC_edges_eq hn]; exact Set.subset_union_right

private lemma I_C_sub_stC {n : ℕ} (_hn : 1 ≤ n) : edgesOf I_C ⊆ (stC n).1 :=
  (iter_invariants R_C (B_C ∪ edgesOf I_C) I_C Set.subset_union_right (n - 1)).1.trans'
    Set.subset_union_right

private lemma turn_finite (o : Pt × Pt) : {e : Pt × Pt | Turn o e}.Finite := by
  let S : Set Pt := Set.Icc (o.2.1 - 1) (o.2.1 + 1) ×ˢ Set.Icc (o.2.2 - 1) (o.2.2 + 1)
  have hS : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hsub : {e : Pt × Pt | Turn o e} ⊆ (fun p : Pt => (o.2, p)) '' S := by
    intro e he
    refine ⟨e.2, ?_, Prod.ext he.1.symm rfl⟩
    rcases he with ⟨he1, hx, hy, _, _⟩
    have hx' : |e.2.1 - o.2.1| ≤ 1 := by rwa [← he1]
    have hy' : |e.2.2 - o.2.2| ≤ 1 := by rwa [← he1]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_le.mp hx', abs_le.mp hy']
  exact (hS.image _).subset hsub

private lemma cand_finite (R : Set Pt) (st : Set (Sym2 Pt) × Set (Pt × Pt))
    (hF : st.2.Finite) : (cand R st).Finite := by
  have hsub : cand R st ⊆ ⋃ o ∈ st.2, {e : Pt × Pt | Turn o e} := by
    intro e he
    rcases he with ⟨o, ho, _, ht, _, _⟩
    exact Set.mem_biUnion ho ht
  exact (hF.biUnion fun o _ => turn_finite o).subset hsub

private lemma placed_finite (R : Set Pt) (st : Set (Sym2 Pt) × Set (Pt × Pt))
    (hF : st.2.Finite) : (placed R st).Finite :=
  (cand_finite R st hF).subset fun _ he => he.1

private lemma iter_front_finite (R : Set Pt) (S₀ : Set (Sym2 Pt)) (F₀ : Set (Pt × Pt))
    (hF₀ : F₀.Finite) : ∀ m : ℕ, ((step R)^[m] (S₀, F₀)).2.Finite := by
  intro m
  induction m with
  | zero => exact hF₀
  | succ m ih =>
    rw [Function.iterate_succ_apply', step_eq]
    exact placed_finite R _ ih

private lemma stW_front_finite (t : ℕ) : (stW t).2.Finite :=
  iter_front_finite R_W (edgesOf I_W) I_W (by unfold I_W; simp) (t - 1)

private lemma stC_front_finite (n : ℕ) : (stC n).2.Finite :=
  iter_front_finite R_C (B_C ∪ edgesOf I_C) I_C (by unfold I_C; simp) (n - 1)

private lemma turn_cases {o e : Pt × Pt} (h : Turn o e) :
    e.1 = o.2 ∧
    let dx := o.2.1 - o.1.1; let dy := o.2.2 - o.1.2
    let ex := e.2.1 - e.1.1; let ey := e.2.2 - e.1.2
    |ex| ≤ 1 ∧ |ey| ≤ 1 ∧ dx * ex + dy * ey = 1 ∧ (ex, ey) ≠ (dx, dy) := by
  rcases h with ⟨h1, hx, hy, hd, hne⟩
  refine ⟨h1, hx, hy, hd, ?_⟩
  intro heq
  apply hne
  apply Prod.ext
  · have := congrArg Prod.fst heq; dsimp at this ⊢; exact this
  · have := congrArg Prod.snd heq; dsimp at this ⊢; exact this

/-! ### Affine embeddings φ_L and φ_R -/

private def phi (h : ℤ) (s : Bool) (p : Pt) : Pt :=
  if s then (h - p.1, p.2 + 2 * h) else (p.1 - h, p.2 + 2 * h)

private def phiE (h : ℤ) (s : Bool) (e : Pt × Pt) : Pt × Pt :=
  (phi h s e.1, phi h s e.2)

private def phiS (h : ℤ) (s : Bool) : Sym2 Pt → Sym2 Pt :=
  Sym2.map (phi h s)

private lemma phiS_mk (h : ℤ) (s : Bool) (a b : Pt) :
    phiS h s s(a, b) = s(phi h s a, phi h s b) := rfl

private lemma phi_inj (h : ℤ) (s : Bool) : Function.Injective (phi h s) := by
  intro a b hab
  cases s <;> simp only [phi, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hab <;>
    apply Prod.ext <;> omega

private lemma phiE_inj (h : ℤ) (s : Bool) : Function.Injective (phiE h s) := by
  intro a b hab
  have h1 := phi_inj h s (congrArg Prod.fst hab)
  have h2 := phi_inj h s (congrArg Prod.snd hab)
  exact Prod.ext h1 h2

private lemma phiS_inj (h : ℤ) (s : Bool) : Function.Injective (phiS h s) := by
  intro a b hab
  exact Sym2.map.injective (phi_inj h s) hab

private lemma turn_phiE (h : ℤ) (s : Bool) (o e : Pt × Pt) :
    Turn (phiE h s o) (phiE h s e) ↔ Turn o e := by
  cases s <;>
    simp only [Turn, phiE, phi, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq]
  · constructor <;> intro ⟨h1, h2, h3, h4, h5⟩
    · refine ⟨Prod.ext (by omega) (by omega), ?_, ?_, by linarith, ?_⟩
      · convert h2 using 2; ring
      · convert h3 using 2; ring
      · intro heq; apply h5; apply Prod.ext <;>
          [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at this ⊢ <;> omega
    · refine ⟨⟨by have := congrArg Prod.fst h1; omega, by have := congrArg Prod.snd h1; omega⟩,
        ?_, ?_, by linarith, ?_⟩
      · convert h2 using 2; ring
      · convert h3 using 2; ring
      · intro heq; apply h5; apply Prod.ext <;>
          [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at this ⊢ <;> omega
  · constructor <;> intro ⟨h1, h2, h3, h4, h5⟩
    · refine ⟨Prod.ext (by omega) (by omega), ?_, ?_, by linarith, ?_⟩
      · have : h - e.2.1 - (h - e.1.1) = -(e.2.1 - e.1.1) := by ring
        rw [this, abs_neg] at h2; exact h2
      · convert h3 using 2; ring
      · intro heq; apply h5; apply Prod.ext <;>
          [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at this ⊢ <;> omega
    · refine ⟨⟨by have := congrArg Prod.fst h1; omega, by have := congrArg Prod.snd h1; omega⟩,
        ?_, ?_, by linarith, ?_⟩
      · have : h - e.2.1 - (h - e.1.1) = -(e.2.1 - e.1.1) := by ring
        rw [this, abs_neg]; exact h2
      · convert h3 using 2; ring
      · intro heq; apply h5; apply Prod.ext <;>
          [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at this ⊢ <;> omega

private lemma mid2_phiS_eq (h : ℤ) (s : Bool) (t u : Sym2 Pt) :
    mid2 (phiS h s t) = mid2 (phiS h s u) ↔ mid2 t = mid2 u := by
  induction t using Sym2.ind with
  | _ a b =>
    induction u using Sym2.ind with
    | _ c d =>
      cases s <;>
        simp only [phiS_mk, mid2_mk, phi, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] <;>
        omega

private lemma phi_region {h : ℤ} {s : Bool} {p : Pt} (hp : p.1 ≤ h) :
    phi h s p ∈ R_W ↔ p ∈ R_C := by
  cases s <;>
    simp only [phi, R_W, R_C, Set.mem_ofPred_eq, Bool.false_eq_true, if_false, if_true]
  · rw [abs_of_nonpos (by omega : p.1 - h ≤ 0)]; omega
  · rw [abs_of_nonneg (by omega : 0 ≤ h - p.1)]; omega

private lemma mid2_phiS_mk (h : ℤ) (s : Bool) (a b : Pt) :
    mid2 (phiS h s s(a, b)) =
      if s then (2 * h - (a.1 + b.1), 4 * h + (a.2 + b.2))
      else (a.1 + b.1 - 2 * h, 4 * h + (a.2 + b.2)) := by
  cases s <;> simp [phiS_mk, mid2_mk, phi] <;> omega

/-! ## Lemma 2: Unconditional Height Bound & Rule 90 Upper-Front Zigzag -/

private lemma wide_height_bound {t : ℕ} (ht : 1 ≤ t) :
    ∀ e ∈ (stW t).1, ∀ p ∈ e, p.2 ≤ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      intro e he p hp
      change e ∈ edgesOf I_W at he
      rcases he with ⟨⟨a, b⟩, hab, rfl⟩
      simp only [I_W, Set.mem_insert_iff, Set.mem_singleton_iff] at hab
      rcases hab with hab | hab <;>
        simp only [Prod.mk.injEq] at hab <;>
        rcases hab with ⟨rfl, rfl⟩ <;>
        rcases sym2_mem_eq.mp hp with rfl | rfl <;> norm_num
    | succ m =>
      rw [stW_succ (by omega : 1 ≤ m + 1), step_eq]
      intro e he p hp
      rcases he with hold | hnew
      · have := ih (by omega) e hold p hp; omega
      · rcases hnew with ⟨⟨a, b⟩, ⟨⟨o, ho, _, hturn, _, _⟩, _⟩, rfl⟩
        have h1 : a = o.2 := hturn.1
        have ha_mem : a ∈ edgeSet o := by
          rw [h1]; exact Sym2.mem_mk_right o.1 o.2
        have ha_le : a.2 ≤ m + 1 :=
          ih (by omega) (edgeSet o) (front_sub_stW ⟨o, ho, rfl⟩) a ha_mem
        have hdy : |b.2 - a.2| ≤ 1 := hturn.2.2.1
        rcases sym2_mem_eq.mp hp with rfl | rfl <;> push_cast <;> linarith [abs_le.mp hdy]

private def P : ℕ → Set ℤ
  | 0 => {0}
  | m + 1 => {x | Xor (x + 1 ∈ P m) (x - 1 ∈ P m)}

private lemma odd_add_iff_xor {a b : ℕ} :
    Odd (a + b) ↔ Xor (Odd a) (Odd b) := by
  rw [Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]
  unfold Xor
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simp [ha, hb]; omega
  · simp [ha, hb]; omega
  · simp [ha, hb]; omega
  · simp [ha, hb]; omega

private lemma mem_P_iff (m : ℕ) (x : ℤ) :
    x ∈ P m ↔ ∃ j : ℕ, j ≤ m ∧ x = 2 * j - m ∧ Odd (Nat.choose m j) := by
  induction m generalizing x with
  | zero =>
    simp only [P, Set.mem_singleton_iff, Nat.le_zero, Nat.cast_zero, sub_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, by decide, by decide⟩
    · rintro ⟨j, rfl, rfl, _⟩; rfl
  | succ m ih =>
    change Xor (x + 1 ∈ P m) (x - 1 ∈ P m) ↔ _
    rw [ih (x + 1), ih (x - 1)]
    constructor
    · intro hx
      rcases hx with ⟨⟨j, hj, hx1, ho⟩, hno⟩ | ⟨⟨j, hj, hx1, ho⟩, hno⟩
      · by_cases hj0 : j = 0
        · subst hj0
          refine ⟨0, Nat.zero_le _, by omega, by simp⟩
        · refine ⟨j, by omega, by omega, ?_⟩
          have hj_eq : j = (j - 1).succ := by omega
          rw [hj_eq, Nat.choose_succ_succ, odd_add_iff_xor]
          right
          refine ⟨hj_eq ▸ ho, ?_⟩
          intro hodd; apply hno; exact ⟨j - 1, by omega, by omega, hodd⟩
      · by_cases hjm : j = m
        · subst hjm
          refine ⟨j + 1, le_rfl, by omega, by simp⟩
        · refine ⟨j + 1, by omega, by omega, ?_⟩
          rw [Nat.choose_succ_succ, odd_add_iff_xor]
          left
          refine ⟨ho, ?_⟩
          intro hodd; apply hno; exact ⟨j + 1, by omega, by omega, hodd⟩
    · rintro ⟨j, hj, hx, ho⟩
      by_cases hj0 : j = 0
      · subst hj0
        left
        refine ⟨⟨0, Nat.zero_le _, by omega, by simp⟩, ?_⟩
        rintro ⟨j', hj', hx', _⟩; omega
      · by_cases hjm : j = m + 1
        · subst hjm
          right
          refine ⟨⟨m, le_rfl, by omega, by simp⟩, ?_⟩
          rintro ⟨j', hj', hx', _⟩; omega
        · have hj_eq : j = (j - 1).succ := by omega
          rw [hj_eq, Nat.choose_succ_succ, odd_add_iff_xor] at ho
          rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right
            refine ⟨⟨j - 1, by omega, by omega, h1⟩, ?_⟩
            rintro ⟨j', hj', hx', ho'⟩
            have : j' = j := by omega
            subst this; exact h2 (hj_eq ▸ ho')
          · left
            refine ⟨⟨j, by omega, by omega, hj_eq ▸ h1⟩, ?_⟩
            rintro ⟨j', hj', hx', ho'⟩
            have : j' = j - 1 := by omega
            subst this; exact h2 ho'

private lemma P_bound_parity {m : ℕ} {x : ℤ} (hx : x ∈ P m) :
    |x| ≤ m ∧ (x + m) % 2 = 0 := by
  rcases (mem_P_iff m x).mp hx with ⟨j, hj, rfl, _⟩
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma even_choose_two_pow (r j : ℕ) (h1 : 1 ≤ j) (h2 : j < 2 ^ r) :
    Even (Nat.choose (2 ^ r) j) := by
  have hpoly : ∀ n : ℕ,
      (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ n) = Polynomial.X ^ (2 ^ n) + 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih]
      have h2p : (2 : Polynomial (ZMod 2)) = 0 := by
        simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)
      calc (Polynomial.X ^ (2 ^ n) + 1) ^ 2
          = (Polynomial.X ^ (2 ^ n)) ^ 2 + 2 * Polynomial.X ^ (2 ^ n) + 1 := by ring
        _ = Polynomial.X ^ (2 ^ n * 2) + 1 := by rw [← pow_mul, h2p]; simp
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) (hpoly r)
  rw [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_one] at hcoeff
  simp [show j ≠ 2 ^ r by omega, show j ≠ 0 by omega] at hcoeff
  have hdvd : 2 ∣ Nat.choose (2 ^ r) j := (ZMod.natCast_eq_zero_iff _ 2).mp hcoeff
  exact Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd hdvd)

private lemma odd_choose_two_pow_pred (r j : ℕ) (hj : j < 2 ^ r) :
    Odd (Nat.choose (2 ^ r - 1) j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hsucc : Nat.choose (2 ^ r - 1) j + Nat.choose (2 ^ r - 1) (j + 1) =
        Nat.choose (2 ^ r) (j + 1) := by
      have h1 := Nat.choose_succ_succ (2 ^ r - 1) j
      have h2 : (2 ^ r - 1).succ = 2 ^ r := by omega
      rw [h2] at h1
      exact h1.symm
    have heven := even_choose_two_pow r (j + 1) (by omega) hj
    have hprev := ih (by omega)
    rw [Nat.odd_iff] at hprev ⊢
    rw [Nat.even_iff] at heven
    omega

private lemma P_two_pow_pred {k : ℕ} (_hk : 1 ≤ k) (x : ℤ) :
    x ∈ P (2 ^ (k - 1) - 1) ↔
      ∃ j : ℕ, j < 2 ^ (k - 1) ∧ x = 2 * j - ((2 ^ (k - 1) : ℤ) - 1) := by
  have hh : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
  have hcast : ((2 ^ (k - 1) - 1 : ℕ) : ℤ) = (2 ^ (k - 1) : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (k - 1))]; push_cast; rfl
  rw [mem_P_iff]
  constructor
  · rintro ⟨j, hj, hx, _⟩
    rw [hcast] at hx
    exact ⟨j, by omega, hx⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨j, by omega, by rwa [hcast], odd_choose_two_pow_pred (k - 1) j hj⟩

private def OddTop (m : ℕ) : Prop :=
  (∀ e, e ∈ (stW (2 * m + 1)).1 ∧ (∃ p ∈ e, p.2 = 2 * m + 1) ↔
      ∃ x ∈ P m, e = s((x, (2 * m : ℤ)), (x, (2 * m + 1 : ℤ)))) ∧
  (∀ o, o ∈ (stW (2 * m + 1)).2 ∧ o.2.2 = 2 * m + 1 ↔
      ∃ x ∈ P m, o = ((x, (2 * m : ℤ)), (x, (2 * m + 1 : ℤ))))

private def EvenTop (m : ℕ) : Prop :=
  (∀ e, e ∈ (stW (2 * m + 2)).1 ∧ (∃ p ∈ e, p.2 = 2 * m + 2) ↔
      ∃ x ∈ P m, e = s((x, (2 * m + 1 : ℤ)), (x - 1, (2 * m + 2 : ℤ))) ∨
        e = s((x, (2 * m + 1 : ℤ)), (x + 1, (2 * m + 2 : ℤ)))) ∧
  (∀ o, o ∈ (stW (2 * m + 2)).2 ∧ o.2.2 = 2 * m + 2 ↔
      ∃ x ∈ P m, o = ((x, (2 * m + 1 : ℤ)), (x - 1, (2 * m + 2 : ℤ))) ∨
        o = ((x, (2 * m + 1 : ℤ)), (x + 1, (2 * m + 2 : ℤ))))

private lemma odd_top_zero : OddTop 0 := by
  constructor
  · intro e
    change e ∈ edgesOf I_W ∧ (∃ p ∈ e, p.2 = 1) ↔ ∃ x ∈ ({0} : Set ℤ), e = s((x, 0), (x, 1))
    simp only [edgesOf, edgeSet, I_W, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_left]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, _⟩
      rcases hab with hab | hab <;> simp only [Prod.mk.injEq] at hab <;>
        rcases hab with ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · rintro rfl
      exact ⟨⟨((0, 0), (0, 1)), Or.inl rfl, rfl⟩, (0, 1), Sym2.mem_mk_right _ _, rfl⟩
  · intro o
    change o ∈ I_W ∧ o.2.2 = 1 ↔ ∃ x ∈ ({0} : Set ℤ), o = ((x, 0), (x, 1))
    simp only [I_W, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro ⟨rfl | rfl, hy⟩
      · rfl
      · norm_num at hy
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩

private lemma odd_to_even (m : ℕ) (hO : OddTop m) : EvenTop m := by
  set t := 2 * m + 1
  have ht : 1 ≤ t := by omega
  have ht1 : 2 * m + 2 = t + 1 := by omega
  -- Helper: every (x, t) with x ∈ P m is exposed in stW t
  have hexp : ∀ x ∈ P m, Exposed (stW t).1 (x, (t : ℤ)) := by
    intro x hx
    refine ⟨s((x, (2 * m : ℤ)), (x, (t : ℤ))), ⟨?_, Sym2.mem_mk_right _ _⟩, ?_⟩
    · exact ((hO.1 _).mpr ⟨x, hx, by push_cast [t]; rfl⟩).1
    · rintro e ⟨he, hp⟩
      rcases (hO.1 e).mp ⟨he, (x, t), hp, by push_cast [t]; rfl⟩ with ⟨x', hx', rfl⟩
      rcases sym2_mem_eq.mp hp with h1 | h2
      · have := congrArg Prod.snd h1; dsimp [t] at this; omega
      · have := congrArg Prod.fst h2; dsimp at this; subst this; rfl
  -- Helper: every candidate in cand R_W (stW t) with e.2.2 = t + 1 comes from P m
  have hcand_iff : ∀ e : Pt × Pt,
      (e ∈ cand R_W (stW t) ∧ e.2.2 = t + 1) ↔
        ∃ x ∈ P m, e = ((x, (t : ℤ)), (x - 1, (t + 1 : ℤ))) ∨
          e = ((x, (t : ℤ)), (x + 1, (t + 1 : ℤ))) := by
    intro e
    constructor
    · rintro ⟨⟨o, ho, _, hturn, _, _⟩, hy2⟩
      have ho_y1 : o.2.2 ≤ t :=
        wide_height_bound ht (edgeSet o) (front_sub_stW ⟨o, ho, rfl⟩) o.2 (Sym2.mem_mk_right _ _)
      have hdy : |e.2.2 - e.1.2| ≤ 1 := hturn.2.2.1
      have he1_y : e.1.2 = o.2.2 := congrArg Prod.snd hturn.1
      have ho_y : o.2.2 = 2 * m + 1 := by
        rw [he1_y] at hdy; push_cast [t] at ho_y1 hy2; linarith [abs_le.mp hdy]
      rcases (hO.2 o).mp ⟨ho, ho_y⟩ with ⟨x, hx, rfl⟩
      have he1 : e.1 = (x, (t : ℤ)) := by simpa [t] using hturn.1
      have hdot : 1 * (e.2.2 - (t : ℤ)) = 1 := by
        have hd := hturn.2.2.2.1
        rw [he1] at hd; dsimp [t] at hd ⊢; linarith
      have hxabs : |e.2.1 - x| ≤ 1 := by
        have := hturn.2.1; rwa [he1] at this
      have he2y : e.2.2 = (t + 1 : ℤ) := by omega
      have hne : e.2 - e.1 ≠ (0, 1) := by
        have := hturn.2.2.2.2
        have ho_d : ((x, (2 * m + 1 : ℤ)) - (x, (2 * m : ℤ)) : Pt) = (0, 1) := by
          apply Prod.ext <;> simp
        rwa [ho_d] at this
      have hdx_ne : e.2.1 ≠ x := by
        intro heq; apply hne
        apply Prod.ext <;> rw [he1] <;> simp [heq, he2y]
      have hdx_cases : e.2.1 = x - 1 ∨ e.2.1 = x + 1 := by
        rcases abs_le.mp hxabs with ⟨hl, hr⟩; omega
      refine ⟨x, hx, ?_⟩
      rcases hdx_cases with hx1 | hx1
      · left; exact Prod.ext he1 (Prod.ext hx1 he2y)
      · right; exact Prod.ext he1 (Prod.ext hx1 he2y)
    · rintro ⟨x, hx, rfl | rfl⟩
      · refine ⟨⟨((x, (2 * m : ℤ)), (x, (t : ℤ))), ((hO.2 _).mpr ⟨x, hx, by push_cast [t]; rfl⟩).1,
          hexp x hx, ?_, ?_, ?_⟩, rfl⟩
        · refine ⟨rfl, by dsimp [t]; norm_num, by dsimp [t]; norm_num, by dsimp [t]; norm_num, ?_⟩
          intro h; have := congrArg Prod.fst h; simp at this
        · have hb := (P_bound_parity hx).1
          change 2 * |x - 1| ≤ (t + 1 : ℤ) + 2
          have : |x - 1| ≤ m + 1 := abs_le.mpr ⟨by linarith [abs_le.mp hb], by linarith [abs_le.mp hb]⟩
          push_cast [t]; linarith
        · intro u hu hmid
          have h1 : ∀ p ∈ u, p.2 ≤ t := wide_height_bound ht u hu
          induction u using Sym2.ind with
          | _ a b =>
            have ha := h1 a (Sym2.mem_mk_left _ _)
            have hb := h1 b (Sym2.mem_mk_right _ _)
            have hmy := congrArg Prod.snd hmid
            simp only [mid2_mk] at hmy; omega
      · refine ⟨⟨((x, (2 * m : ℤ)), (x, (t : ℤ))), ((hO.2 _).mpr ⟨x, hx, by push_cast [t]; rfl⟩).1,
          hexp x hx, ?_, ?_, ?_⟩, rfl⟩
        · refine ⟨rfl, by dsimp [t]; norm_num, by dsimp [t]; norm_num, by dsimp [t]; norm_num, ?_⟩
          intro h; have := congrArg Prod.fst h; simp at this
        · have hb := (P_bound_parity hx).1
          change 2 * |x + 1| ≤ (t + 1 : ℤ) + 2
          have : |x + 1| ≤ m + 1 := abs_le.mpr ⟨by linarith [abs_le.mp hb], by linarith [abs_le.mp hb]⟩
          push_cast [t]; linarith
        · intro u hu hmid
          have h1 : ∀ p ∈ u, p.2 ≤ t := wide_height_bound ht u hu
          induction u using Sym2.ind with
          | _ a b =>
            have ha := h1 a (Sym2.mem_mk_left _ _)
            have hb := h1 b (Sym2.mem_mk_right _ _)
            have hmy := congrArg Prod.snd hmid
            simp only [mid2_mk] at hmy; omega
  -- Helper: no same-stage mid2 collision for e.2.2 = t + 1
  have hplaced_iff : ∀ o : Pt × Pt,
      (o ∈ (stW (t + 1)).2 ∧ o.2.2 = t + 1) ↔
        ∃ x ∈ P m, o = ((x, (t : ℤ)), (x - 1, (t + 1 : ℤ))) ∨
          o = ((x, (t : ℤ)), (x + 1, (t + 1 : ℤ))) := by
    intro o
    rw [stW_succ ht, step_eq]
    constructor
    · rintro ⟨⟨hc, _⟩, hy⟩
      exact (hcand_iff o).mp ⟨hc, hy⟩
    · intro h
      have ⟨hc, hy⟩ := (hcand_iff o).mpr h
      refine ⟨⟨hc, ?_⟩, hy⟩
      intro f hf hmid
      have hf_y1 : f.1.2 ≤ t := by
        rcases hf with ⟨o', ho', _, htr, _, _⟩
        have := wide_height_bound ht (edgeSet o') (front_sub_stW ⟨o', ho', rfl⟩) o'.2 (Sym2.mem_mk_right _ _)
        rwa [← htr.1] at this
      have hf_dy : |f.2.2 - f.1.2| ≤ 1 := by
        rcases hf with ⟨_, _, _, htr, _, _⟩; exact htr.2.2.1
      have hmy := congrArg Prod.snd hmid
      have hmx := congrArg Prod.fst hmid
      simp only [mid2_mk] at hmx hmy
      rcases h with ⟨x, hx, rfl | rfl⟩
      · have hf_y2 : f.2.2 = t + 1 := by dsimp at hmy; linarith [abs_le.mp hf_dy]
        rcases (hcand_iff f).mp ⟨hf, hf_y2⟩ with ⟨x', hx', rfl | rfl⟩
        · have : x' = x := by dsimp at hmx; omega
          subst this; rfl
        · exfalso
          have hp := (P_bound_parity hx).2
          have hp' := (P_bound_parity hx').2
          dsimp at hmx; omega
      · have hf_y2 : f.2.2 = t + 1 := by dsimp at hmy; linarith [abs_le.mp hf_dy]
        rcases (hcand_iff f).mp ⟨hf, hf_y2⟩ with ⟨x', hx', rfl | rfl⟩
        · exfalso
          have hp := (P_bound_parity hx).2
          have hp' := (P_bound_parity hx').2
          dsimp at hmx; omega
        · have : x' = x := by dsimp at hmx; omega
          subst this; rfl
  constructor
  · intro e
    have ht_eq : 2 * m + 2 = t + 1 := by omega
    rw [ht_eq]
    constructor
    · rintro ⟨he, p, hp, hpy⟩
      rw [stW_succ ht, step_eq] at he
      rcases he with hold | ⟨o, ho, rfl⟩
      · have := wide_height_bound ht e hold p hp; omega
      · have ho_y1 : o.1.2 ≤ t := by
          rcases ho.1 with ⟨o', ho', _, htr, _, _⟩
          have := wide_height_bound ht (edgeSet o') (front_sub_stW ⟨o', ho', rfl⟩) o'.2 (Sym2.mem_mk_right _ _)
          rwa [← htr.1] at this
        have ho_y2 : o.2.2 = t + 1 := by
          rcases sym2_mem_eq.mp hp with rfl | rfl <;> omega
        have ho_mem : o ∈ (stW (t + 1)).2 := by rw [stW_succ ht, step_eq]; exact ho
        rcases (hplaced_iff o).mp ⟨ho_mem, ho_y2⟩ with ⟨x, hx, rfl | rfl⟩
        · exact ⟨x, hx, Or.inl (by change s((x, (t : ℤ)), (x - 1, (t + 1 : ℤ))) = _; push_cast [t]; rfl)⟩
        · exact ⟨x, hx, Or.inr (by change s((x, (t : ℤ)), (x + 1, (t + 1 : ℤ))) = _; push_cast [t]; rfl)⟩
    · rintro ⟨x, hx, rfl | rfl⟩
      · have ho := (hplaced_iff ((x, (t : ℤ)), (x - 1, (t + 1 : ℤ)))).mpr ⟨x, hx, Or.inl rfl⟩
        refine ⟨?_, (x - 1, (t + 1 : ℤ)), Sym2.mem_mk_right _ _, by push_cast [t]; rfl⟩
        have hsub : s((x, (t : ℤ)), (x - 1, (t + 1 : ℤ))) ∈ (stW (t + 1)).1 :=
          front_sub_stW ⟨_, ho.1, rfl⟩
        convert hsub using 1; dsimp [t]; push_cast; congr 1 <;> apply Prod.ext <;> ring
      · have ho := (hplaced_iff ((x, (t : ℤ)), (x + 1, (t + 1 : ℤ)))).mpr ⟨x, hx, Or.inr rfl⟩
        refine ⟨?_, (x + 1, (t + 1 : ℤ)), Sym2.mem_mk_right _ _, by push_cast [t]; rfl⟩
        have hsub : s((x, (t : ℤ)), (x + 1, (t + 1 : ℤ))) ∈ (stW (t + 1)).1 :=
          front_sub_stW ⟨_, ho.1, rfl⟩
        convert hsub using 1; dsimp [t]; push_cast; congr 1 <;> apply Prod.ext <;> ring
  · intro o
    have ht_eq : 2 * m + 2 = t + 1 := by omega
    rw [ht_eq]
    simpa only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_assoc, one_add_one_eq_two]
      using hplaced_iff o

private lemma even_to_odd (m : ℕ) (hE : EvenTop m) : OddTop (m + 1) := by
  set t := 2 * m + 2
  have ht : 1 ≤ t := by omega
  -- Helper: exposedness of (y, t) in stW t is equivalent to y ∈ P (m + 1)
  have hexp_iff : ∀ y : ℤ,
      ((∃ o ∈ (stW t).2, o.2 = (y, (t : ℤ))) ∧ Exposed (stW t).1 (y, (t : ℤ))) ↔
        y ∈ P (m + 1) := by
    intro y
    have hL : s((y - 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))) ∈ (stW t).1 ↔ y - 1 ∈ P m := by
      constructor
      · intro hmem
        rcases (hE.1 _).mp ⟨hmem, (y, t), Sym2.mem_mk_right _ _, by push_cast [t]; rfl⟩ with ⟨x, hx, he | he⟩
        · have h1 : s((y - 1, (2 * m + 1 : ℤ)), (y, (2 * m + 2 : ℤ))) =
              s((x, (2 * m + 1 : ℤ)), (x - 1, (2 * m + 2 : ℤ))) := by simpa [t] using he
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have := congrArg Prod.fst ha; have := congrArg Prod.fst hb; dsimp at *; omega
          · have := congrArg Prod.snd ha; dsimp at *; omega
        · have h1 : s((y - 1, (2 * m + 1 : ℤ)), (y, (2 * m + 2 : ℤ))) =
              s((x, (2 * m + 1 : ℤ)), (x + 1, (2 * m + 2 : ℤ))) := by simpa [t] using he
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have := congrArg Prod.fst ha; dsimp at this; rwa [this]
          · have := congrArg Prod.snd ha; dsimp at *; omega
      · intro hmem
        exact ((hE.1 _).mpr ⟨y - 1, hmem, Or.inr (by congr 1; apply Prod.ext <;> dsimp [t] <;> omega)⟩).1
    have hR : s((y + 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))) ∈ (stW t).1 ↔ y + 1 ∈ P m := by
      constructor
      · intro hmem
        rcases (hE.1 _).mp ⟨hmem, (y, t), Sym2.mem_mk_right _ _, by push_cast [t]; rfl⟩ with ⟨x, hx, he | he⟩
        · have h1 : s((y + 1, (2 * m + 1 : ℤ)), (y, (2 * m + 2 : ℤ))) =
              s((x, (2 * m + 1 : ℤ)), (x - 1, (2 * m + 2 : ℤ))) := by simpa [t] using he
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have := congrArg Prod.fst ha; dsimp at this; rwa [this]
          · have := congrArg Prod.snd ha; dsimp at *; omega
        · have h1 : s((y + 1, (2 * m + 1 : ℤ)), (y, (2 * m + 2 : ℤ))) =
              s((x, (2 * m + 1 : ℤ)), (x + 1, (2 * m + 2 : ℤ))) := by simpa [t] using he
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have := congrArg Prod.fst ha; have := congrArg Prod.fst hb; dsimp at *; omega
          · have := congrArg Prod.snd ha; dsimp at *; omega
      · intro hmem
        exact ((hE.1 _).mpr ⟨y + 1, hmem, Or.inl (by congr 1; apply Prod.ext <;> dsimp [t] <;> omega)⟩).1
    have hne_LR : s((y - 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))) ≠
        s((y + 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        [have := congrArg Prod.fst ha; have := congrArg Prod.snd ha] <;>
        dsimp [t] at this <;> omega
    have hinc : ∀ e ∈ (stW t).1, (y, (t : ℤ)) ∈ e →
        e = s((y - 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))) ∨
        e = s((y + 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))) := by
      intro e he hp
      rcases (hE.1 e).mp ⟨he, (y, t), hp, by push_cast [t]; rfl⟩ with ⟨x, _, rfl | rfl⟩
      · rcases sym2_mem_eq.mp hp with h1 | h2
        · have := congrArg Prod.snd h1; dsimp [t] at this; omega
        · have hx : x = y + 1 := by have := congrArg Prod.fst h2; dsimp at this; omega
          right; subst hx; congr 1; apply Prod.ext <;> dsimp [t] <;> omega
      · rcases sym2_mem_eq.mp hp with h1 | h2
        · have := congrArg Prod.snd h1; dsimp [t] at this; omega
        · have hx : x = y - 1 := by have := congrArg Prod.fst h2; dsimp at this; omega
          left; subst hx; congr 1; apply Prod.ext <;> dsimp [t] <;> omega
    constructor
    · rintro ⟨_, ⟨e, ⟨he, hp⟩, huniq⟩⟩
      change Xor (y + 1 ∈ P m) (y - 1 ∈ P m)
      rcases hinc e he hp with rfl | rfl
      · right
        refine ⟨hL.mp he, fun hRp => ?_⟩
        exact hne_LR (huniq _ ⟨hR.mpr hRp, Sym2.mem_mk_right _ _⟩).symm
      · left
        refine ⟨hR.mp he, fun hLp => ?_⟩
        exact hne_LR (huniq _ ⟨hL.mpr hLp, Sym2.mem_mk_right _ _⟩)
    · intro hy
      change Xor (y + 1 ∈ P m) (y - 1 ∈ P m) at hy
      rcases hy with ⟨hRp, hnL⟩ | ⟨hLp, hnR⟩
      · refine ⟨⟨((y + 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))),
          ((hE.2 _).mpr ⟨y + 1, hRp, Or.inl (by congr 1; apply Prod.ext <;> dsimp [t] <;> omega)⟩).1, rfl⟩,
          ⟨s((y + 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))), ⟨hR.mpr hRp, Sym2.mem_mk_right _ _⟩, ?_⟩⟩
        rintro e ⟨he, hp⟩
        rcases hinc e he hp with rfl | rfl
        · exact False.elim (hnL (hL.mp he))
        · rfl
      · refine ⟨⟨((y - 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))),
          ((hE.2 _).mpr ⟨y - 1, hLp, Or.inr (by congr 1; apply Prod.ext <;> dsimp [t] <;> omega)⟩).1, rfl⟩,
          ⟨s((y - 1, (2 * m + 1 : ℤ)), (y, (t : ℤ))), ⟨hL.mpr hLp, Sym2.mem_mk_right _ _⟩, ?_⟩⟩
        rintro e ⟨he, hp⟩
        rcases hinc e he hp with rfl | rfl
        · rfl
        · exact False.elim (hnR (hR.mp he))
  have hcand_iff : ∀ e : Pt × Pt,
      (e ∈ cand R_W (stW t) ∧ e.2.2 = t + 1) ↔
        ∃ y ∈ P (m + 1), e = ((y, (t : ℤ)), (y, (t + 1 : ℤ))) := by
    intro e
    constructor
    · rintro ⟨⟨o, ho, hexp, hturn, _, _⟩, hy2⟩
      have ho_y1 : o.2.2 ≤ t :=
        wide_height_bound ht (edgeSet o) (front_sub_stW ⟨o, ho, rfl⟩) o.2 (Sym2.mem_mk_right _ _)
      have hdy : |e.2.2 - e.1.2| ≤ 1 := hturn.2.2.1
      have he1_y : e.1.2 = o.2.2 := congrArg Prod.snd hturn.1
      have ho_y : o.2.2 = 2 * m + 2 := by
        rw [he1_y] at hdy; push_cast [t] at ho_y1 hy2; linarith [abs_le.mp hdy]
      set y := o.2.1
      have ho2_eq : o.2 = (y, (t : ℤ)) := Prod.ext rfl (by push_cast [t]; exact ho_y)
      have hy_mem : y ∈ P (m + 1) := (hexp_iff y).mp ⟨⟨o, ho, ho2_eq⟩, ho2_eq ▸ hexp⟩
      have he1 : e.1 = (y, (t : ℤ)) := hturn.1.trans ho2_eq
      rcases (hE.2 o).mp ⟨ho, ho_y⟩ with ⟨x, _, rfl | rfl⟩
      · have hdot := hturn.2.2.2.1
        rw [he1] at hdot
        have hxy : y = x - 1 := by have := congrArg Prod.fst ho2_eq; exact this
        have hdy_e : e.2.2 - (t : ℤ) = 1 := by omega
        have hdx_e : e.2.1 - y = 0 := by dsimp [y] at hdot ⊢; omega
        exact ⟨y, hy_mem, Prod.ext he1 (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
      · have hdot := hturn.2.2.2.1
        rw [he1] at hdot
        have hxy : y = x + 1 := by have := congrArg Prod.fst ho2_eq; exact this
        have hdy_e : e.2.2 - (t : ℤ) = 1 := by omega
        have hdx_e : e.2.1 - y = 0 := by dsimp [y] at hdot ⊢; omega
        exact ⟨y, hy_mem, Prod.ext he1 (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
    · rintro ⟨y, hy_mem, rfl⟩
      obtain ⟨⟨o, ho, ho2⟩, hexp⟩ := (hexp_iff y).mpr hy_mem
      have hturn : Turn o ((y, (t : ℤ)), (y, (t + 1 : ℤ))) := by
        have ho_y : o.2.2 = 2 * m + 2 := by
          have := congrArg Prod.snd ho2; push_cast [t] at this; exact this
        rcases (hE.2 o).mp ⟨ho, ho_y⟩ with ⟨x, _, rfl | rfl⟩ <;>
          have hx := congrArg Prod.fst ho2 <;> dsimp at hx <;>
          refine ⟨ho2.symm, by simp, by simp, by dsimp [t]; omega, ?_⟩ <;>
          (intro h; have := congrArg Prod.fst h; simp at this)
      have hb := (P_bound_parity hy_mem).1
      have hreg : (y, (t + 1 : ℤ)) ∈ R_W := by
        change 2 * |y| ≤ (t + 1 : ℤ) + 2
        push_cast [t] at hb ⊢; omega
      have hmid : ∀ u ∈ (stW t).1, mid2 u ≠ mid2 s((y, (t : ℤ)), (y, (t + 1 : ℤ))) := by
        intro u hu hmid
        have h1 : ∀ p ∈ u, p.2 ≤ t := wide_height_bound ht u hu
        induction u using Sym2.ind with
        | _ a b =>
          have ha := h1 a (Sym2.mem_mk_left _ _)
          have hb := h1 b (Sym2.mem_mk_right _ _)
          have hmy := congrArg Prod.snd hmid
          simp only [mid2_mk] at hmy; omega
      exact ⟨⟨o, ho, ho2 ▸ hexp, hturn, hreg, hmid⟩, rfl⟩
  have hplaced_iff : ∀ o : Pt × Pt,
      (o ∈ (stW (t + 1)).2 ∧ o.2.2 = t + 1) ↔
        ∃ y ∈ P (m + 1), o = ((y, (t : ℤ)), (y, (t + 1 : ℤ))) := by
    intro o
    rw [stW_succ ht, step_eq]
    constructor
    · rintro ⟨⟨hc, _⟩, hy⟩; exact (hcand_iff o).mp ⟨hc, hy⟩
    · intro h
      have ⟨hc, hy⟩ := (hcand_iff o).mpr h
      refine ⟨⟨hc, ?_⟩, hy⟩
      intro f hf hmid
      have hf_y1 : f.1.2 ≤ t := by
        rcases hf with ⟨o', ho', _, htr, _, _⟩
        have := wide_height_bound ht (edgeSet o') (front_sub_stW ⟨o', ho', rfl⟩) o'.2 (Sym2.mem_mk_right _ _)
        rwa [← htr.1] at this
      have hf_dy : |f.2.2 - f.1.2| ≤ 1 := by
        rcases hf with ⟨_, _, _, htr, _, _⟩; exact htr.2.2.1
      have hmy := congrArg Prod.snd hmid
      have hmx := congrArg Prod.fst hmid
      simp only [mid2_mk] at hmx hmy
      rcases h with ⟨y, hy_mem, rfl⟩
      have hf_y2 : f.2.2 = t + 1 := by dsimp at hmy; linarith [abs_le.mp hf_dy]
      rcases (hcand_iff f).mp ⟨hf, hf_y2⟩ with ⟨y', _, rfl⟩
      simp only at hmx
      have : y' = y := by omega
      subst this; rfl
  constructor
  · intro e
    have ht_eq : 2 * (m + 1) + 1 = t + 1 := by omega
    rw [ht_eq]
    constructor
    · rintro ⟨he, p, hp, hpy⟩
      rw [stW_succ ht, step_eq] at he
      rcases he with hold | ⟨o, ho, rfl⟩
      · have := wide_height_bound ht e hold p hp; omega
      · have ho_y1 : o.1.2 ≤ t := by
          rcases ho.1 with ⟨o', ho', _, htr, _, _⟩
          have := wide_height_bound ht (edgeSet o') (front_sub_stW ⟨o', ho', rfl⟩) o'.2 (Sym2.mem_mk_right _ _)
          rwa [← htr.1] at this
        have ho_y2 : o.2.2 = t + 1 := by
          rcases sym2_mem_eq.mp hp with rfl | rfl <;> omega
        have ho_mem : o ∈ (stW (t + 1)).2 := by rw [stW_succ ht, step_eq]; exact ho
        rcases (hplaced_iff o).mp ⟨ho_mem, ho_y2⟩ with ⟨y, hy_mem, rfl⟩
        exact ⟨y, hy_mem, by change s((y, (t : ℤ)), (y, (t + 1 : ℤ))) = _; push_cast [t]; congr 1 <;> apply Prod.ext <;> ring⟩
    · rintro ⟨y, hy_mem, rfl⟩
      have ho := (hplaced_iff ((y, (t : ℤ)), (y, (t + 1 : ℤ)))).mpr ⟨y, hy_mem, rfl⟩
      refine ⟨?_, (y, (t + 1 : ℤ)), Sym2.mem_mk_right _ _, by push_cast [t]; ring⟩
      have hsub := front_sub_stW ⟨_, ho.1, rfl⟩
      change s((y, (2 * ((m + 1 : ℕ) : ℤ))), (y, (2 * ((m + 1 : ℕ) : ℤ) + 1))) ∈ (stW (t + 1)).1
      convert hsub using 1
      change s((y, (2 * ((m + 1 : ℕ) : ℤ))), (y, (2 * ((m + 1 : ℕ) : ℤ) + 1))) =
        s((y, (t : ℤ)), (y, (t + 1 : ℤ)))
      push_cast [t]; congr 1 <;> apply Prod.ext <;> ring
  · intro o
    have ht_eq : 2 * (m + 1) + 1 = t + 1 := by omega
    rw [ht_eq]
    simpa only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one, add_assoc]
      using hplaced_iff o

private lemma even_top_all (m : ℕ) : EvenTop m := by
  apply odd_to_even
  induction m with
  | zero => exact odd_top_zero
  | succ m ih => exact even_to_odd m (odd_to_even m ih)

private def Z (h : ℕ) : Set (Sym2 Pt) :=
  {t | ∃ i : ℕ, i < h ∧
    (t = s((-(h : ℤ) + 2 * i, (2 * h : ℤ)), (-(h : ℤ) + 2 * i + 1, (2 * h - 1 : ℤ))) ∨
     t = s((-(h : ℤ) + 2 * i + 1, (2 * h - 1 : ℤ)), (-(h : ℤ) + 2 * i + 2, (2 * h : ℤ))))}

private lemma wide_at_pow2 {k : ℕ} (hk : 1 ≤ k) :
    let h : ℕ := 2 ^ (k - 1)
    let T : ℕ := 2 ^ k
    Z h ⊆ (stW T).1 ∧
    (∀ t ∈ (stW T).1, t ∉ Z h → ∀ p ∈ t, p.2 ≤ (T : ℤ) - 1) ∧
    ((-(h : ℤ) + 1, (T : ℤ) - 1), (-(h : ℤ), (T : ℤ))) ∈ (stW T).2 ∧
    (((h : ℤ) - 1, (T : ℤ) - 1), ((h : ℤ), (T : ℤ))) ∈ (stW T).2 ∧
    Exposed (stW T).1 (-(h : ℤ), (T : ℤ)) ∧
    Exposed (stW T).1 ((h : ℤ), (T : ℤ)) ∧
    (∀ o ∈ (stW T).2, o.2.2 = (T : ℤ) → Exposed (stW T).1 o.2 →
      o.2 = (-(h : ℤ), (T : ℤ)) ∨ o.2 = ((h : ℤ), (T : ℤ))) := by
  intro h T
  have hh : 0 < h := Nat.two_pow_pos (k - 1)
  have hT_eq : T = 2 * h := by
    dsimp [T, h]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hT_m : T = 2 * (h - 1) + 2 := by omega
  have hh_cast : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by
    rw [Nat.cast_sub hh]; push_cast; rfl
  have hcast_z : ((2 ^ (k - 1) - 1 : ℕ) : ℤ) = (2 ^ (k - 1) : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.two_pow_pos (k - 1))]; push_cast; rfl
  have hhh_z : (h : ℤ) = (2 ^ (k - 1) : ℤ) := by push_cast [h]; rfl
  have hT_z : (T : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hT_eq
  have hTz : (2 ^ k : ℤ) = 2 * (2 ^ (k - 1) : ℤ) := by exact_mod_cast hT_eq
  have hE := even_top_all (h - 1)
  have hP := P_two_pow_pred hk
  have hZ_iff : ∀ e, e ∈ (stW T).1 ∧ (∃ p ∈ e, p.2 = (T : ℤ)) ↔ e ∈ Z h := by
    intro e
    rw [hT_m]
    rw [show ((2 * (h - 1) + 2 : ℕ) : ℤ) = 2 * ((h - 1 : ℕ) : ℤ) + 2 by push_cast; ring]
    rw [hE.1 e]
    constructor
    · rintro ⟨x, hx, rfl | rfl⟩
      · rcases (hP x).mp hx with ⟨i, hi, hx_eq⟩
        refine ⟨i, hi, Or.inl ?_⟩
        rw [Sym2.eq_swap]; congr 1 <;> apply Prod.ext <;>
          simp only [hh_cast, hhh_z] at hx_eq ⊢ <;> omega
      · rcases (hP x).mp hx with ⟨i, hi, hx_eq⟩
        refine ⟨i, hi, Or.inr ?_⟩
        congr 1 <;> apply Prod.ext <;>
          simp only [hh_cast, hhh_z] at hx_eq ⊢ <;> omega
    · rintro ⟨i, hi, rfl | rfl⟩
      · refine ⟨-(h : ℤ) + 2 * i + 1, (hP _).mpr ⟨i, hi, by rw [hhh_z]; omega⟩, Or.inl ?_⟩
        rw [Sym2.eq_swap]; congr 1 <;> apply Prod.ext <;> omega
      · refine ⟨-(h : ℤ) + 2 * i + 1, (hP _).mpr ⟨i, hi, by rw [hhh_z]; omega⟩, Or.inr ?_⟩
        congr 1 <;> apply Prod.ext <;> omega
  have hZ_sub : Z h ⊆ (stW T).1 := fun e he => ((hZ_iff e).mpr he).1
  have hbelow : ∀ t ∈ (stW T).1, t ∉ Z h → ∀ p ∈ t, p.2 ≤ (T : ℤ) - 1 := by
    intro t ht hnz p hp
    have hle := wide_height_bound (by omega : 1 ≤ T) t ht p hp
    by_contra hgt
    have hpy : p.2 = (T : ℤ) := by omega
    exact hnz ((hZ_iff t).mp ⟨ht, p, hp, hpy⟩)
  have hoL : ((-(h : ℤ) + 1, (T : ℤ) - 1), (-(h : ℤ), (T : ℤ))) ∈ (stW T).2 := by
    have hstep := (hE.2 ((-(h : ℤ) + 1, (T : ℤ) - 1), (-(h : ℤ), (T : ℤ)))).mpr
      ⟨-(h : ℤ) + 1, (hP _).mpr ⟨0, hh, by rw [hhh_z]; omega⟩, Or.inl (by
        apply Prod.ext <;> apply Prod.ext <;> simp only [hT_z, hh_cast] <;> omega)⟩
    have : 2 * (h - 1) + 2 = T := hT_m.symm
    exact (this ▸ hstep.1)
  have hoR : (((h : ℤ) - 1, (T : ℤ) - 1), ((h : ℤ), (T : ℤ))) ∈ (stW T).2 := by
    have hstep := (hE.2 (((h : ℤ) - 1, (T : ℤ) - 1), ((h : ℤ), (T : ℤ)))).mpr
      ⟨(h : ℤ) - 1, (hP _).mpr ⟨h - 1, by omega, by rw [hh_cast, hhh_z]; omega⟩, Or.inr (by
        apply Prod.ext <;> apply Prod.ext <;> simp only [hT_z, hh_cast] <;> omega)⟩
    have : 2 * (h - 1) + 2 = T := hT_m.symm
    exact (this ▸ hstep.1)
  have hexpL : Exposed (stW T).1 (-(h : ℤ), (T : ℤ)) := by
    refine ⟨s((-(h : ℤ), (T : ℤ)), (-(h : ℤ) + 1, (T : ℤ) - 1)),
      ⟨hZ_sub ⟨0, hh, Or.inl (by congr 1 <;> apply Prod.ext <;> omega)⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro e ⟨he, hp⟩
    rcases (hZ_iff e).mp ⟨he, (-(h : ℤ), T), hp, rfl⟩ with ⟨i, hi, rfl | rfl⟩
    · rcases sym2_mem_eq.mp hp with h1 | h2
      · have hi0 : i = 0 := by have := congrArg Prod.fst h1; omega
        subst hi0; congr 1 <;> apply Prod.ext <;> omega
      · have := congrArg Prod.snd h2; omega
    · rcases sym2_mem_eq.mp hp with h1 | h2
      · have := congrArg Prod.snd h1; omega
      · have := congrArg Prod.fst h2; omega
  have hexpR : Exposed (stW T).1 ((h : ℤ), (T : ℤ)) := by
    refine ⟨s(((h : ℤ) - 1, (T : ℤ) - 1), ((h : ℤ), (T : ℤ))),
      ⟨hZ_sub ⟨h - 1, by omega, Or.inr (by congr 1 <;> apply Prod.ext <;> omega)⟩, Sym2.mem_mk_right _ _⟩, ?_⟩
    rintro e ⟨he, hp⟩
    rcases (hZ_iff e).mp ⟨he, ((h : ℤ), T), hp, rfl⟩ with ⟨i, hi, rfl | rfl⟩
    · rcases sym2_mem_eq.mp hp with h1 | h2
      · have := congrArg Prod.fst h1; omega
      · have := congrArg Prod.snd h2; omega
    · rcases sym2_mem_eq.mp hp with h1 | h2
      · have := congrArg Prod.snd h1; omega
      · have hi_eq : i = h - 1 := by have := congrArg Prod.fst h2; omega
        subst hi_eq; congr 1 <;> apply Prod.ext <;> omega
  have honly : ∀ o ∈ (stW T).2, o.2.2 = (T : ℤ) → Exposed (stW T).1 o.2 →
      o.2 = (-(h : ℤ), (T : ℤ)) ∨ o.2 = ((h : ℤ), (T : ℤ)) := by
    intro o ho hoy hexp
    have hfront : o ∈ (stW (2 * (h - 1) + 2)).2 ∧ o.2.2 = 2 * ((h - 1 : ℕ) : ℤ) + 2 := by
      refine ⟨by rwa [← hT_m], by rw [hoy, hT_z, hh_cast]; omega⟩
    rcases (hE.2 o).mp hfront with ⟨x, hx, rfl | rfl⟩
    · rcases (hP x).mp hx with ⟨i, hi, hx_eq⟩
      by_cases hi0 : i = 0
      · left; apply Prod.ext <;> simp only [hT_z, hh_cast, hhh_z] at hx_eq ⊢ <;> omega
      · exfalso
        have he1 : s((-(h : ℤ) + 2 * (i - 1) + 1, (2 * h - 1 : ℤ)), (-(h : ℤ) + 2 * i, (2 * h : ℤ))) ∈ (stW T).1 :=
          hZ_sub ⟨i - 1, by omega, Or.inr (by congr 1 <;> apply Prod.ext <;> omega)⟩
        have he2 : s((-(h : ℤ) + 2 * i, (2 * h : ℤ)), (-(h : ℤ) + 2 * i + 1, (2 * h - 1 : ℤ))) ∈ (stW T).1 :=
          hZ_sub ⟨i, hi, Or.inl rfl⟩
        rcases hexp with ⟨e, _, huniq⟩
        have heq1 : s((-(h : ℤ) + 2 * (i - 1) + 1, (2 * h - 1 : ℤ)), (-(h : ℤ) + 2 * i, (2 * h : ℤ))) = e :=
          huniq _ ⟨he1, Sym2.mem_mk_right _ _ |> fun hm => by
            convert hm using 1; apply Prod.ext <;> simp only [hh_cast, hhh_z] at hx_eq ⊢ <;> omega⟩
        have heq2 : s((-(h : ℤ) + 2 * i, (2 * h : ℤ)), (-(h : ℤ) + 2 * i + 1, (2 * h - 1 : ℤ))) = e :=
          huniq _ ⟨he2, Sym2.mem_mk_left _ _ |> fun hm => by
            convert hm using 1; apply Prod.ext <;> simp only [hh_cast, hhh_z] at hx_eq ⊢ <;> omega⟩
        have := heq1.trans heq2.symm
        rw [Sym2.eq_iff] at this
        rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          [have := congrArg Prod.snd ha; have := congrArg Prod.fst ha] <;> omega
    · rcases (hP x).mp hx with ⟨i, hi, hx_eq⟩
      by_cases hi1 : i = h - 1
      · right; apply Prod.ext <;> simp only [hT_z, hh_cast, hhh_z] at hx_eq hi1 ⊢ <;>
          (try rw [hi1, hcast_z]) <;> omega
      · exfalso
        have he1 : s((-(h : ℤ) + 2 * i + 1, (2 * h - 1 : ℤ)), (-(h : ℤ) + 2 * i + 2, (2 * h : ℤ))) ∈ (stW T).1 :=
          hZ_sub ⟨i, hi, Or.inr rfl⟩
        have he2 : s((-(h : ℤ) + 2 * (i + 1), (2 * h : ℤ)), (-(h : ℤ) + 2 * (i + 1) + 1, (2 * h - 1 : ℤ))) ∈ (stW T).1 :=
          hZ_sub ⟨i + 1, by omega, Or.inl rfl⟩
        rcases hexp with ⟨e, _, huniq⟩
        have heq1 : s((-(h : ℤ) + 2 * i + 1, (2 * h - 1 : ℤ)), (-(h : ℤ) + 2 * i + 2, (2 * h : ℤ))) = e :=
          huniq _ ⟨he1, Sym2.mem_mk_right _ _ |> fun hm => by
            convert hm using 1; apply Prod.ext <;> simp only [hh_cast, hhh_z] at hx_eq ⊢ <;> omega⟩
        have heq2 : s((-(h : ℤ) + 2 * (i + 1), (2 * h : ℤ)), (-(h : ℤ) + 2 * (i + 1) + 1, (2 * h - 1 : ℤ))) = e :=
          huniq _ ⟨he2, Sym2.mem_mk_left _ _ |> fun hm => by
            convert hm using 1; apply Prod.ext <;> simp only [hh_cast, hhh_z] at hx_eq ⊢ <;> omega⟩
        have := heq1.trans heq2.symm
        rw [Sym2.eq_iff] at this
        rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          [have := congrArg Prod.snd ha; have := congrArg Prod.fst ha] <;> omega
  exact ⟨hZ_sub, hbelow, hoL, hoR, hexpL, hexpR, honly⟩

/-! ## Lemma 3: Corner Light-Cone + Barrier Lemma -/

private lemma corner_front_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∀ e ∈ (stC n).2,
      e.2.1 ≤ (n : ℤ) - 1 ∧
      e.2.2 ≥ -1 ∧
      (e.2.2 = -1 → ∃ i : ℤ, 0 ≤ i ∧ e.2.1 = 2 * i + 1) ∧
      e.2 ∈ R_C := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      intro e he
      change e ∈ I_C at he
      rcases he with rfl | rfl <;>
        refine ⟨by norm_num, by norm_num, by norm_num, by unfold R_C; norm_num⟩
    | succ m =>
      rw [stC_succ (by omega : 1 ≤ m + 1), step_eq]
      intro e ⟨⟨o, ho, hexp, hturn, hreg, hmid⟩, _⟩
      obtain ⟨hx_o, hy_o, hm1_o, hreg_o⟩ := ih (by omega) o ho
      have he1 : e.1 = o.2 := hturn.1
      have hdx := hturn.2.1
      have hdy := hturn.2.2.1
      have hx_e : e.2.1 ≤ ((m + 2 : ℕ) : ℤ) - 1 := by
        rw [he1] at hdx; push_cast at hx_o ⊢; linarith [abs_le.mp hdx]
      have ho_y0 : o.2.2 ≥ 0 := by
        by_contra hlt
        have hneg : o.2.2 = -1 := by omega
        rcases hm1_o hneg with ⟨i, hi, ho_x⟩
        have hb1 : s((2 * i, 0), (2 * i + 1, -1)) ∈ (stC (m + 1)).1 :=
          B_C_sub_stC (by omega) ⟨i, hi, Or.inl rfl⟩
        have hb2 : s((2 * i + 1, -1), (2 * i + 2, 0)) ∈ (stC (m + 1)).1 :=
          B_C_sub_stC (by omega) ⟨i, hi, Or.inr rfl⟩
        have hp : o.2 = (2 * i + 1, -1) := Prod.ext ho_x hneg
        rcases hexp with ⟨u, _, huniq⟩
        have eq1 := huniq _ ⟨hb1, hp ▸ Sym2.mem_mk_right _ _⟩
        have eq2 := huniq _ ⟨hb2, hp ▸ Sym2.mem_mk_left _ _⟩
        have := eq1.trans eq2.symm
        rw [Sym2.eq_iff] at this
        rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          [have := congrArg Prod.fst ha; have := congrArg Prod.fst ha] <;> dsimp at this <;> omega
      have hy_e : e.2.2 ≥ -1 := by
        rw [he1] at hdy; linarith [abs_le.mp hdy]
      have hm1_e : e.2.2 = -1 → ∃ i : ℤ, 0 ≤ i ∧ e.2.1 = 2 * i + 1 := by
        intro hneg
        have ho_y : o.2.2 = 0 := by
          rw [he1] at hdy; linarith [abs_le.mp hdy]
        have ho_x_ge : o.2.1 ≥ -1 := by
          change 0 ≤ 2 * o.2.1 + o.2.2 + 2 at hreg_o; omega
        by_cases hxm1 : o.2.1 = -1
        · have hp : o.2 = (-1, 0) := Prod.ext hxm1 ho_y
          have hmem : s((0, 0), (-1, 0)) ∈ (stC (m + 1)).1 :=
            I_C_sub_stC (by omega) ⟨((0, 0), (-1, 0)), Or.inl rfl, rfl⟩
          have heq_o : s(o.1, o.2) = s((0, 0), (-1, 0)) := by
            rcases hexp with ⟨u, _, huniq⟩
            have eq1 := huniq _ ⟨front_sub_stC_aux ⟨o, ho, rfl⟩, Sym2.mem_mk_right _ _⟩
            have eq2 := huniq _ ⟨hmem, hp ▸ Sym2.mem_mk_right _ _⟩
            exact eq1.trans eq2.symm
          rw [Sym2.eq_iff] at heq_o
          have ho1 : o.1 = (0, 0) := by
            rcases heq_o with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact ha
            · exfalso; have := congrArg Prod.fst hb; dsimp at this; omega
          have hdot := hturn.2.2.2.1
          rw [ho1, hp, he1, hp] at hdot
          have hx2 : e.2.1 = -2 := by dsimp at hdot; omega
          change 0 ≤ 2 * e.2.1 + e.2.2 + 2 at hreg; omega
        · by_cases hx0 : o.2.1 = 0
          · exfalso
            have hp : o.2 = (0, 0) := Prod.ext hx0 ho_y
            have h1 : s((0, 0), (-1, 0)) ∈ (stC (m + 1)).1 :=
              I_C_sub_stC (by omega) ⟨((0, 0), (-1, 0)), Or.inl rfl, rfl⟩
            have h2 : s((0, 0), (0, 1)) ∈ (stC (m + 1)).1 :=
              I_C_sub_stC (by omega) ⟨((0, 0), (0, 1)), Or.inr rfl, rfl⟩
            rcases hexp with ⟨u, _, huniq⟩
            have := (huniq _ ⟨h1, hp ▸ Sym2.mem_mk_left _ _⟩).trans
              (huniq _ ⟨h2, hp ▸ Sym2.mem_mk_left _ _⟩).symm
            rw [Sym2.eq_iff] at this
            rcases this with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
              [have := congrArg Prod.fst hb; have := congrArg Prod.fst hb] <;> dsimp at this <;> omega
          · by_cases heven : o.2.1 % 2 = 0
            · exfalso
              set i : ℤ := o.2.1 / 2
              have hi : 1 ≤ i := by omega
              have hp : o.2 = (2 * i, 0) := Prod.ext (by omega) ho_y
              have hb1 : s((2 * (i - 1) + 1, -1), (2 * (i - 1) + 2, 0)) ∈ (stC (m + 1)).1 :=
                B_C_sub_stC (by omega) ⟨i - 1, by omega, Or.inr rfl⟩
              have hb2 : s((2 * i, 0), (2 * i + 1, -1)) ∈ (stC (m + 1)).1 :=
                B_C_sub_stC (by omega) ⟨i, by omega, Or.inl rfl⟩
              rcases hexp with ⟨u, _, huniq⟩
              have eq1 := huniq _ ⟨hb1, hp ▸ (by
                have : (2 * i, (0 : ℤ)) = (2 * (i - 1) + 2, 0) := Prod.ext (by omega) rfl
                rw [this]; exact Sym2.mem_mk_right _ _)⟩
              have eq2 := huniq _ ⟨hb2, hp ▸ Sym2.mem_mk_left _ _⟩
              have := eq1.trans eq2.symm
              rw [Sym2.eq_iff] at this
              rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
                [have := congrArg Prod.snd ha; have := congrArg Prod.fst ha] <;> dsimp at this <;> omega
            · set i : ℤ := (o.2.1 - 1) / 2
              have hi : 0 ≤ i := by omega
              have hox : o.2.1 = 2 * i + 1 := by omega
              rw [he1] at hdx
              have hcases : e.2.1 = 2 * i ∨ e.2.1 = 2 * i + 1 ∨ e.2.1 = 2 * i + 2 := by
                rcases abs_le.mp hdx with ⟨hl, hr⟩; omega
              rcases hcases with hx1 | hx1 | hx1
              · exfalso
                apply hmid s((2 * i, 0), (2 * i + 1, -1)) (B_C_sub_stC (by omega) ⟨i, hi, Or.inl rfl⟩)
                apply Prod.ext <;> simp only [mid2_mk] <;> rw [he1] <;> omega
              · exact ⟨i, hi, hx1⟩
              · exfalso
                apply hmid s((2 * i + 1, -1), (2 * i + 2, 0)) (B_C_sub_stC (by omega) ⟨i, hi, Or.inr rfl⟩)
                apply Prod.ext <;> simp only [mid2_mk] <;> rw [he1] <;> omega
      exact ⟨hx_e, hy_e, hm1_e, hreg⟩
where
  front_sub_stC_aux {k : ℕ} : edgesOf (stC k).2 ⊆ (stC k).1 :=
    (iter_invariants R_C (B_C ∪ edgesOf I_C) I_C Set.subset_union_right (k - 1)).2

private lemma A_C_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∀ t ∈ A_C n, ∀ p ∈ t, p.1 ≤ (n : ℤ) - 1 ∧ p.2 ≥ -1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      intro t ht p hp
      change t ∈ edgesOf I_C at ht
      rcases ht with ⟨e, hab, rfl⟩
      rcases hab with rfl | rfl <;> rcases sym2_mem_eq.mp hp with rfl | rfl <;> norm_num
    | succ m =>
      intro t ht p hp
      change t ∈ A_C (m + 1) ∪ edgesOf (stC (m + 2)).2 at ht
      rcases ht with hold | ⟨e, he, rfl⟩
      · have := ih (by omega) t hold p hp; omega
      · have hb := corner_front_bounds (by omega : 1 ≤ m + 2) e he
        have he1_le : e.1.1 ≤ (m : ℤ) := by
          have : e ∈ cand R_C (stC (m + 1)) := by
            rw [stC_succ (by omega : 1 ≤ m + 1), step_eq] at he; exact he.1
          rcases this with ⟨o, ho, _, htr, _, _⟩
          have := (corner_front_bounds (by omega : 1 ≤ m + 1) o ho).1
          rw [htr.1]; push_cast at this; omega
        have he1_y : e.1.2 ≥ 0 := by
          have : e ∈ cand R_C (stC (m + 1)) := by
            rw [stC_succ (by omega : 1 ≤ m + 1), step_eq] at he; exact he.1
          rcases this with ⟨o, ho, hexp, htr, _, _⟩
          have hbo := corner_front_bounds (by omega : 1 ≤ m + 1) o ho
          rw [htr.1]
          by_contra hlt
          have hneg : o.2.2 = -1 := by omega
          rcases hbo.2.2.1 hneg with ⟨i, hi, hox⟩
          have hb1 := B_C_sub_stC (by omega : 1 ≤ m + 1) ⟨i, hi, Or.inl rfl⟩
          have hb2 := B_C_sub_stC (by omega : 1 ≤ m + 1) ⟨i, hi, Or.inr rfl⟩
          have hp' : o.2 = (2 * i + 1, -1) := Prod.ext hox hneg
          rcases hexp with ⟨u, _, huniq⟩
          have := (huniq _ ⟨hb1, hp' ▸ Sym2.mem_mk_right _ _⟩).trans
            (huniq _ ⟨hb2, hp' ▸ Sym2.mem_mk_left _ _⟩).symm
          rw [Sym2.eq_iff] at this
          rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            [have := congrArg Prod.fst ha; have := congrArg Prod.fst ha] <;> dsimp at this <;> omega
        rcases sym2_mem_eq.mp hp with rfl | rfl <;> push_cast at hb ⊢ <;> omega

private lemma corner_cand_bounds {n : ℕ} (hn : 1 ≤ n) {e : Pt × Pt}
    (he : e ∈ cand R_C (stC n)) :
    e.1.1 ≤ (n : ℤ) - 1 ∧ e.2.1 ≤ (n : ℤ) ∧ e.1.2 ≥ 0 ∧ e.2.2 ≥ -1 := by
  rcases he with ⟨o, ho, hexp, htr, _, _⟩
  have hbo := corner_front_bounds hn o ho
  have he1x : e.1.1 ≤ (n : ℤ) - 1 := by rw [htr.1]; exact hbo.1
  have he2x : e.2.1 ≤ (n : ℤ) := by
    have := htr.2.1; linarith [abs_le.mp this]
  have he1y : e.1.2 ≥ 0 := by
    rw [htr.1]
    by_contra hlt
    have hneg : o.2.2 = -1 := by omega
    rcases hbo.2.2.1 hneg with ⟨i, hi, hox⟩
    have hb1 := B_C_sub_stC hn ⟨i, hi, Or.inl rfl⟩
    have hb2 := B_C_sub_stC hn ⟨i, hi, Or.inr rfl⟩
    have hp' : o.2 = (2 * i + 1, -1) := Prod.ext hox hneg
    rcases hexp with ⟨u, _, huniq⟩
    have := (huniq _ ⟨hb1, hp' ▸ Sym2.mem_mk_right _ _⟩).trans
      (huniq _ ⟨hb2, hp' ▸ Sym2.mem_mk_left _ _⟩).symm
    rw [Sym2.eq_iff] at this
    rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      [have := congrArg Prod.fst ha; have := congrArg Prod.fst ha] <;> dsimp at this <;> omega
  have he2y : e.2.2 ≥ -1 := by
    have := htr.2.2.1; linarith [abs_le.mp this]
  exact ⟨he1x, he2x, he1y, he2y⟩

/-! ## Lemma 4: `a194441 (2^k + 1) = 4 → Exact Stage T + 1 State` -/

private lemma stage_T_plus_one {k : ℕ} (hk : 1 ≤ k) (h4 : a194441 (2 ^ k + 1) = 4) :
    let h : ℕ := 2 ^ (k - 1)
    let T : ℕ := 2 ^ k
    (stW (T + 1)).1 = (stW T).1 ∪ phiS (h : ℤ) false '' A_C 1 ∪ phiS (h : ℤ) true '' A_C 1 ∧
    (stW (T + 1)).2 = phiE (h : ℤ) false '' (stC 1).2 ∪ phiE (h : ℤ) true '' (stC 1).2 := by
  intro h T
  have hh : 0 < h := Nat.two_pow_pos (k - 1)
  have hT_eq : T = 2 * h := by
    dsimp [T, h]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hT_z : (T : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hT_eq
  have hTz : (2 ^ k : ℤ) = 2 * (2 ^ (k - 1) : ℤ) := by exact_mod_cast hT_eq
  have hhh_z : (h : ℤ) = (2 ^ (k - 1) : ℤ) := by push_cast [h]; rfl
  obtain ⟨hZ_sub, hbelow, hoL, hoR, hexpL, hexpR, honly⟩ := wide_at_pow2 hk
  set C1 : Set (Pt × Pt) := phiE (h : ℤ) false '' I_C ∪ phiE (h : ℤ) true '' I_C
  -- C1 ⊆ placed R_W (stW T) = (stW (T + 1)).2
  have hC1_cand : C1 ⊆ cand R_W (stW T) := by
    intro e he
    have hmid_hi : ∀ u ∈ (stW T).1, (mid2 u).2 ≤ 2 * (T : ℤ) - 1 := by
      intro u hu
      induction u using Sym2.ind with
      | _ a b =>
        simp only [mid2_mk]
        have ha := wide_height_bound (by omega : 1 ≤ T) _ hu a (Sym2.mem_mk_left _ _)
        have hb := wide_height_bound (by omega : 1 ≤ T) _ hu b (Sym2.mem_mk_right _ _)
        by_cases hZ : s(a, b) ∈ Z h
        · rcases hZ with ⟨i, _, heq | heq⟩ <;> rw [Sym2.eq_iff] at heq <;>
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · have ha' := hbelow _ hu hZ a (Sym2.mem_mk_left _ _)
          have hb' := hbelow _ hu hZ b (Sym2.mem_mk_right _ _)
          omega
    rcases he with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hc with rfl | rfl
    · refine ⟨_, hoL, hexpL,
        ⟨by dsimp [phiE, phi]; exact Prod.ext (by simp [hhh_z]) (by simp [hhh_z, hTz]), by simp [phiE, phi], by simp [phiE, phi],
         by simp [phiE, phi], by simp [phiE, phi]⟩,
        by simp only [R_W, Set.mem_ofPred_eq, phiE, phi, Bool.false_eq_true, if_false]
           rw [abs_of_nonpos (by omega)]; omega,
        fun u hu hm => by
          have := hmid_hi u hu
          have := congrArg Prod.snd hm
          simp [mid2_mk, phiE, phi] at this; omega⟩
    · refine ⟨_, hoL, hexpL,
        ⟨by dsimp [phiE, phi]; exact Prod.ext (by simp [hhh_z]) (by simp [hhh_z, hTz]), by simp [phiE, phi], by simp [phiE, phi],
         by simp [phiE, phi], by simp [phiE, phi]⟩,
        by simp only [R_W, Set.mem_ofPred_eq, phiE, phi, Bool.false_eq_true, if_false]
           rw [abs_of_nonpos (by omega)]; omega,
        fun u hu hm => by
          have := hmid_hi u hu
          have := congrArg Prod.snd hm
          simp [mid2_mk, phiE, phi] at this; omega⟩
    · refine ⟨_, hoR, hexpR,
        ⟨by dsimp [phiE, phi]; exact Prod.ext (by simp [hhh_z]) (by simp [hhh_z, hTz]), by simp [phiE, phi], by simp [phiE, phi],
         by simp [phiE, phi], by simp [phiE, phi]⟩,
        by simp only [R_W, Set.mem_ofPred_eq, phiE, phi, if_true]
           rw [abs_of_nonneg (by omega)]; omega,
        fun u hu hm => by
          have := hmid_hi u hu
          have := congrArg Prod.snd hm
          simp [mid2_mk, phiE, phi] at this; omega⟩
    · refine ⟨_, hoR, hexpR,
        ⟨by dsimp [phiE, phi]; exact Prod.ext (by simp [hhh_z]) (by simp [hhh_z, hTz]), by simp [phiE, phi], by simp [phiE, phi],
         by simp [phiE, phi], by simp [phiE, phi]⟩,
        by simp only [R_W, Set.mem_ofPred_eq, phiE, phi, if_true]
           rw [abs_of_nonneg (by omega)]; omega,
        fun u hu hm => by
          have := hmid_hi u hu
          have := congrArg Prod.snd hm
          simp [mid2_mk, phiE, phi] at this; omega⟩
  have hC1_sub : C1 ⊆ (stW (T + 1)).2 := by
    rw [stW_succ (by omega : 1 ≤ T), step_eq]
    intro e he
    refine ⟨hC1_cand he, ?_⟩
    intro f hf hmid
    rcases hf with ⟨o', ho', hexp', htr', _, _⟩
    have ho'_y : o'.2.2 ≤ (T : ℤ) :=
      wide_height_bound (by omega : 1 ≤ T) (edgeSet o') (front_sub_stW ⟨o', ho', rfl⟩) o'.2 (Sym2.mem_mk_right _ _)
    have hf_dy : |f.2.2 - f.1.2| ≤ 1 := htr'.2.2.1
    have hf_dx : |f.2.1 - f.1.1| ≤ 1 := htr'.2.1
    have hmx := congrArg Prod.fst hmid
    have hmy := congrArg Prod.snd hmid
    simp only [mid2_mk] at hmx hmy
    have ho'_yeq : o'.2.2 = (T : ℤ) := by
      have h1y : f.1.2 = o'.2.2 := congrArg Prod.snd htr'.1
      rw [h1y] at hmy hf_dy
      rcases he with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hc with rfl | rfl <;>
        simp [phiE, phi] at hmy <;> linarith [abs_le.mp hf_dy]
    have hcorners := honly o' ho' ho'_yeq hexp'
    have h1x : f.1.1 = o'.2.1 := congrArg Prod.fst htr'.1
    have h1y : f.1.2 = o'.2.2 := congrArg Prod.snd htr'.1
    rw [h1x] at hmx hf_dx; rw [h1y] at hmy hf_dy
    have hpos : (0 : ℤ) < (2 ^ (k - 1) : ℤ) := by exact_mod_cast hh
    rcases he with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hc with rfl | rfl <;>
      rcases hcorners with hc' | hc' <;>
      simp only [phiE, phi, hc', Bool.false_eq_true, if_false, if_true,
        Nat.cast_pow, Nat.cast_ofNat, hhh_z] at hmx hmy hf_dx hf_dy ⊢ <;>
      (try (exfalso; have := abs_le.mp hf_dx; omega)) <;>
      (try (exfalso; have := abs_le.mp hf_dy; omega)) <;>
      (rw [Sym2.eq_iff]; left; exact ⟨
        (htr'.1.trans hc').trans (Prod.ext (by dsimp; omega) (by dsimp; omega)),
        Prod.ext (by omega) (by omega)⟩)
  -- edgesOf C1 has ncard = 4
  have hC1_card : (edgesOf C1).ncard = 4 := by
    have heq : edgesOf C1 = {
        s((-(h : ℤ), (T : ℤ)), (-(h : ℤ) - 1, (T : ℤ))),
        s((-(h : ℤ), (T : ℤ)), (-(h : ℤ), (T : ℤ) + 1)),
        s(((h : ℤ), (T : ℤ)), ((h : ℤ) + 1, (T : ℤ))),
        s(((h : ℤ), (T : ℤ)), ((h : ℤ), (T : ℤ) + 1))} := by
      ext u
      simp only [edgesOf, edgeSet, C1, I_C, Set.mem_image, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, phiE, phi, Bool.false_eq_true, if_false, if_true]
      constructor
      · rintro ⟨_, (⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩), rfl⟩
        · left; congr 1 <;> apply Prod.ext <;> dsimp <;> omega
        · right; left; congr 1 <;> apply Prod.ext <;> dsimp <;> omega
        · right; right; left; congr 1 <;> apply Prod.ext <;> dsimp <;> omega
        · right; right; right; congr 1 <;> apply Prod.ext <;> dsimp <;> omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨_, Or.inl ⟨_, Or.inl rfl, rfl⟩, by congr 1 <;> apply Prod.ext <;> dsimp <;> omega⟩
        · exact ⟨_, Or.inl ⟨_, Or.inr rfl, rfl⟩, by congr 1 <;> apply Prod.ext <;> dsimp <;> omega⟩
        · exact ⟨_, Or.inr ⟨_, Or.inl rfl, rfl⟩, by congr 1 <;> apply Prod.ext <;> dsimp <;> omega⟩
        · exact ⟨_, Or.inr ⟨_, Or.inr rfl, rfl⟩, by congr 1 <;> apply Prod.ext <;> dsimp <;> omega⟩
    rw [heq]
    have hne : ∀ (a b : Sym2 Pt), mid2 a ≠ mid2 b → a ≠ b := fun _ _ hm heq => hm (congrArg mid2 heq)
    rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hne _ _ ?_, hne _ _ ?_, hne _ _ ?_⟩ <;> simp [mid2_mk] <;> omega),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hne _ _ ?_, hne _ _ ?_⟩ <;> simp [mid2_mk] <;> omega),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_singleton_iff]
        exact hne _ _ (by simp [mid2_mk])),
      Set.ncard_singleton]
  -- Reverse inclusion via ncard = 4
  have hedges_eq : edgesOf (stW (T + 1)).2 = edgesOf C1 := by
    have hsub : edgesOf C1 ⊆ edgesOf (stW (T + 1)).2 := Set.image_mono hC1_sub
    have hfin : (edgesOf (stW (T + 1)).2).Finite := (stW_front_finite (T + 1)).image _
    have hle : (edgesOf (stW (T + 1)).2).ncard ≤ (edgesOf C1).ncard := by
      rw [← a194441_eq (by omega : 1 ≤ T + 1), h4, hC1_card]
    exact (Set.eq_of_subset_of_ncard_le hsub hle hfin).symm
  have hfront_eq : (stW (T + 1)).2 = C1 := by
    apply Set.Subset.antisymm _ hC1_sub
    intro f hf
    have hf_mem : edgeSet f ∈ edgesOf C1 := hedges_eq ▸ ⟨f, hf, rfl⟩
    rcases hf_mem with ⟨e, he, hfe⟩
    -- Check f.1 bounds: y ≤ T and if y = T then |x| ≤ h
    have hf1_bound : f.1.2 ≤ (T : ℤ) ∧ (f.1.2 = (T : ℤ) → -(h : ℤ) ≤ f.1.1 ∧ f.1.1 ≤ (h : ℤ)) := by
      rw [stW_succ (by omega : 1 ≤ T), step_eq] at hf
      rcases hf.1 with ⟨o', ho', _, htr, _, _⟩
      have ho_in : edgeSet o' ∈ (stW T).1 := front_sub_stW ⟨o', ho', rfl⟩
      have hp : f.1 ∈ edgeSet o' := by rw [htr.1]; exact Sym2.mem_mk_right _ _
      refine ⟨wide_height_bound (by omega : 1 ≤ T) _ ho_in f.1 hp, ?_⟩
      intro hfy
      have hZ : edgeSet o' ∈ Z h := by
        by_contra hn
        have := hbelow _ ho_in hn f.1 hp; omega
      rcases hZ with ⟨i, hi, heq | heq⟩ <;> rw [heq] at hp <;>
        rcases sym2_mem_eq.mp hp with h1 | h2 <;>
        (try (have := congrArg Prod.snd h1; dsimp at this; omega)) <;>
        (try (have := congrArg Prod.snd h2; dsimp at this; omega)) <;>
        (try (have := congrArg Prod.fst h1; dsimp at this; omega)) <;>
        (try (have := congrArg Prod.fst h2; dsimp at this; omega))
    -- Match s(f.1, f.2) = s(e.1, e.2)
    change s(e.1, e.2) = s(f.1, f.2) at hfe
    rw [Sym2.eq_iff] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [show f = e from Prod.ext h1.symm h2.symm]
    · exfalso
      rcases he with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hc with rfl | rfl
      · have hx : f.1.1 = -1 - (h : ℤ) := by have := congrArg Prod.fst h2; simp [phiE, phi] at this; omega
        have hy : f.1.2 = (T : ℤ) := by have := congrArg Prod.snd h2; simp [phiE, phi] at this; omega
        have := hf1_bound.2 hy; omega
      · have hy : f.1.2 = 1 + (T : ℤ) := by have := congrArg Prod.snd h2; simp [phiE, phi] at this; omega
        have := hf1_bound.1; omega
      · have hx : f.1.1 = (h : ℤ) + 1 := by have := congrArg Prod.fst h2; simp [phiE, phi] at this; omega
        have hy : f.1.2 = (T : ℤ) := by have := congrArg Prod.snd h2; simp [phiE, phi] at this; omega
        have := hf1_bound.2 hy; omega
      · have hy : f.1.2 = 1 + (T : ℤ) := by have := congrArg Prod.snd h2; simp [phiE, phi] at this; omega
        have := hf1_bound.1; omega
  refine ⟨?_, hfront_eq⟩
  have hpl : placed R_W (stW T) = C1 := by
    have := hfront_eq; rw [stW_succ (by omega : 1 ≤ T), step_eq] at this; exact this
  rw [stW_succ (by omega : 1 ≤ T), step_eq]
  change (stW T).1 ∪ edgesOf (placed R_W (stW T)) =
    (stW T).1 ∪ phiS (h : ℤ) false '' edgesOf I_C ∪ phiS (h : ℤ) true '' edgesOf I_C
  rw [hpl, Set.union_assoc]
  congr 1
  ext u
  simp only [edgesOf, edgeSet, C1, Set.mem_image, Set.mem_union, phiE]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩, rfl⟩
    · exact Or.inl ⟨s(c.1, c.2), ⟨c, hc, rfl⟩, rfl⟩
    · exact Or.inr ⟨s(c.1, c.2), ⟨c, hc, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨c, hc, rfl⟩, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨c, hc, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨c, hc, rfl⟩, rfl⟩

/-! ## Lemma 5: Main Inductive Bisimulation & `main_of_reset` -/

private lemma bisim_step {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hnh : n ≤ 2 ^ (k - 1)) :
    let h : ℕ := 2 ^ (k - 1)
    let T : ℕ := 2 ^ k
    Z h ⊆ (stW T).1 →
    (∀ t ∈ (stW T).1, t ∉ Z h → ∀ p ∈ t, p.2 ≤ (T : ℤ) - 1) →
    (stW (T + n)).1 = (stW T).1 ∪ phiS (h : ℤ) false '' A_C n ∪ phiS (h : ℤ) true '' A_C n →
    (stW (T + n)).2 = phiE (h : ℤ) false '' (stC n).2 ∪ phiE (h : ℤ) true '' (stC n).2 →
    (stW (T + (n + 1))).1 = (stW T).1 ∪ phiS (h : ℤ) false '' A_C (n + 1) ∪ phiS (h : ℤ) true '' A_C (n + 1) ∧
    (stW (T + (n + 1))).2 = phiE (h : ℤ) false '' (stC (n + 1)).2 ∪ phiE (h : ℤ) true '' (stC (n + 1)).2 ∧
    a194441 (T + (n + 1)) = 2 * a194693 (n + 1) := by
  intro h T hZ_sub hbelow hS_eq hF_eq
  have hh : 0 < h := Nat.two_pow_pos (k - 1)
  have hT_eq : T = 2 * h := by
    dsimp [T, h]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  -- Helper: φ_s images of B_C edges lie in Z h iff i < h
  have hBC_in_Z : ∀ (s : Bool) (i : ℤ), 0 ≤ i → i < (h : ℤ) →
      phiS h s s((2 * i, 0), (2 * i + 1, -1)) ∈ Z h ∧
      phiS h s s((2 * i + 1, -1), (2 * i + 2, 0)) ∈ Z h := by
    intro s i hi0 hih
    cases s
    · refine ⟨⟨i.toNat, by omega, Or.inl ?_⟩, ⟨i.toNat, by omega, Or.inr ?_⟩⟩ <;>
        (simp [phiS_mk, phi, max_eq_left hi0]; omega)
    · refine ⟨⟨(h - 1 - i.toNat), by omega, Or.inr ?_⟩, ⟨(h - 1 - i.toNat), by omega, Or.inl ?_⟩⟩ <;>
        (simp [phiS_mk, phi]; omega)
  have hZ_in_BC : ∀ (s : Bool) (t : Sym2 Pt), t ∈ Z h → ∃ b ∈ B_C, phiS h s b = t := by
    intro s t ht
    rcases ht with ⟨i, hi, rfl | rfl⟩ <;> cases s
    · exact ⟨s((2 * i, 0), (2 * i + 1, -1)), ⟨i, by omega, Or.inl rfl⟩,
        by simp [phiS_mk, phi]; omega⟩
    · exact ⟨s((2 * (h - 1 - i : ℤ) + 1, -1), (2 * (h - 1 - i : ℤ) + 2, 0)),
        ⟨(h - 1 - i : ℤ), by omega, Or.inr rfl⟩,
        by rw [phiS_mk, Sym2.eq_swap]; simp [phi]; omega⟩
    · exact ⟨s((2 * i + 1, -1), (2 * i + 2, 0)), ⟨i, by omega, Or.inr rfl⟩,
        by simp [phiS_mk, phi]; omega⟩
    · exact ⟨s((2 * (h - 1 - i : ℤ), 0), (2 * (h - 1 - i : ℤ) + 1, -1)),
        ⟨(h - 1 - i : ℤ), by omega, Or.inl rfl⟩,
        by rw [phiS_mk, Sym2.eq_swap]; simp [phi]; omega⟩
  -- Helper: x-separation for A_C n images
  have hAC_x : ∀ (s : Bool) (t : Sym2 Pt), t ∈ phiS h s '' A_C n → ∀ p ∈ t,
      if s then 1 ≤ p.1 else p.1 ≤ -1 := by
    intro s t ⟨u, hu, htu⟩ p hp
    rw [← htu] at hp
    induction u using Sym2.ind with
    | _ a b =>
      have ha := (A_C_bounds hn1 _ hu a (Sym2.mem_mk_left _ _)).1
      have hb := (A_C_bounds hn1 _ hu b (Sym2.mem_mk_right _ _)).1
      cases s <;> simp only [phiS_mk, phi, Bool.false_eq_true, if_false, if_true] at hp ⊢ <;>
        rcases sym2_mem_eq.mp hp with rfl | rfl <;> omega
  have hAC_y : ∀ (s : Bool) (t : Sym2 Pt), t ∈ phiS h s '' A_C n → ∀ p ∈ t,
      (T : ℤ) - 1 ≤ p.2 := by
    intro s t ⟨u, hu, htu⟩ p hp
    rw [← htu] at hp
    induction u using Sym2.ind with
    | _ a b =>
      have ha := (A_C_bounds hn1 _ hu a (Sym2.mem_mk_left _ _)).2
      have hb := (A_C_bounds hn1 _ hu b (Sym2.mem_mk_right _ _)).2
      cases s <;> simp only [phiS_mk, phi, Bool.false_eq_true, if_false, if_true] at hp ⊢ <;>
        rcases sym2_mem_eq.mp hp with rfl | rfl <;> omega
  -- Helper: Exposed equivalence
  have hexp_eq : ∀ (s : Bool) (o : Pt × Pt), o ∈ (stC n).2 →
      (Exposed (stW (T + n)).1 (phi h s o.2) ↔ Exposed (stC n).1 o.2) := by
    intro s o ho
    obtain ⟨hox, hoy, hom1, _⟩ := corner_front_bounds hn1 o ho
    by_cases hm1 : o.2.2 = -1
    · rcases hom1 hm1 with ⟨i, hi0, hox_eq⟩
      have hih : i < (h : ℤ) := by omega
      have hfalseC : ¬Exposed (stC n).1 o.2 := by
        rintro ⟨u, _, huniq⟩
        have hb1 := B_C_sub_stC hn1 ⟨i, hi0, Or.inl rfl⟩
        have hb2 := B_C_sub_stC hn1 ⟨i, hi0, Or.inr rfl⟩
        have hp : o.2 = (2 * i + 1, -1) := Prod.ext hox_eq hm1
        have := (huniq _ ⟨hb1, hp ▸ Sym2.mem_mk_right _ _⟩).trans
          (huniq _ ⟨hb2, hp ▸ Sym2.mem_mk_left _ _⟩).symm
        rw [Sym2.eq_iff] at this
        rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          [have := congrArg Prod.fst ha; have := congrArg Prod.fst ha] <;> omega
      have hfalseW : ¬Exposed (stW (T + n)).1 (phi h s o.2) := by
        rintro ⟨u, _, huniq⟩
        obtain ⟨hz1, hz2⟩ := hBC_in_Z s i hi0 hih
        have hm1W : phiS h s s((2 * i, 0), (2 * i + 1, -1)) ∈ (stW (T + n)).1 := by
          rw [hS_eq]; exact Or.inl (Or.inl (hZ_sub hz1))
        have hm2W : phiS h s s((2 * i + 1, -1), (2 * i + 2, 0)) ∈ (stW (T + n)).1 := by
          rw [hS_eq]; exact Or.inl (Or.inl (hZ_sub hz2))
        have hp : o.2 = (2 * i + 1, -1) := Prod.ext hox_eq hm1
        have := (huniq _ ⟨hm1W, by rw [hp, phiS_mk]; exact Sym2.mem_mk_right _ _⟩).trans
          (huniq _ ⟨hm2W, by rw [hp, phiS_mk]; exact Sym2.mem_mk_left _ _⟩).symm
        have := phiS_inj h s this
        rw [Sym2.eq_iff] at this
        rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          [have := congrArg Prod.fst ha; have := congrArg Prod.fst ha] <;> omega
      exact ⟨fun h => False.elim (hfalseW h), fun h => False.elim (hfalseC h)⟩
    · -- o.2.2 ≥ 0: incident edge sets correspond via phiS h s
      have mem_phiS_iff : ∀ (s' : Bool) (p : Pt) (v : Sym2 Pt),
          phi h s' p ∈ phiS h s' v ↔ p ∈ v := by
        intro s' p v
        induction v using Sym2.ind with
        | _ a b =>
          simp only [phiS_mk, sym2_mem_eq]
          exact ⟨fun h1 => h1.imp (fun hx => phi_inj h s' hx) (fun hx => phi_inj h s' hx),
            fun h1 => h1.imp (congrArg (phi h s')) (congrArg (phi h s'))⟩
      have hinc_iff : ∀ u : Sym2 Pt,
          (u ∈ (stW (T + n)).1 ∧ phi h s o.2 ∈ u) ↔
            ∃ v, v ∈ (stC n).1 ∧ o.2 ∈ v ∧ phiS h s v = u := by
        intro u
        have hp_side : if s then 1 ≤ (phi h s o.2).1 else (phi h s o.2).1 ≤ -1 := by
          cases s <;> simp [phi] <;> omega
        have hp_y : (T : ℤ) ≤ (phi h s o.2).2 := by
          cases s <;> simp [phi] <;> omega
        constructor
        · rintro ⟨hu, hp⟩
          rw [hS_eq] at hu
          rcases hu with (huW | huS) | huO
          · by_cases hZ : u ∈ Z h
            · obtain ⟨b, hb, rfl⟩ := hZ_in_BC s u hZ
              exact ⟨b, B_C_sub_stC hn1 hb, (mem_phiS_iff s o.2 b).mp hp, rfl⟩
            · exfalso
              have := hbelow u huW hZ (phi h s o.2) hp; omega
          · cases s
            · rcases huS with ⟨v, hv, rfl⟩
              exact ⟨v, A_C_sub_stC hn1 hv, (mem_phiS_iff false o.2 v).mp hp, rfl⟩
            · exfalso
              have := hAC_x false u huS (phi h true o.2) hp; simp at this hp_side; omega
          · cases s
            · exfalso
              have := hAC_x true u huO (phi h false o.2) hp; simp at this hp_side; omega
            · rcases huO with ⟨v, hv, rfl⟩
              exact ⟨v, A_C_sub_stC hn1 hv, (mem_phiS_iff true o.2 v).mp hp, rfl⟩
        · rintro ⟨v, hv, hp, rfl⟩
          rw [stC_edges_eq hn1] at hv
          refine ⟨?_, (mem_phiS_iff s o.2 v).mpr hp⟩
          rw [hS_eq]
          rcases hv with hb | ha
          · rcases hb with ⟨i, hi0, rfl | rfl⟩
            · have hi_lt : i < (h : ℤ) := by
                rcases sym2_mem_eq.mp hp with h1 | h2 <;>
                  [have := congrArg Prod.fst h1; have := congrArg Prod.fst h2] <;> omega
              exact Or.inl (Or.inl (hZ_sub (hBC_in_Z s i hi0 hi_lt).1))
            · have hi_lt : i < (h : ℤ) := by
                rcases sym2_mem_eq.mp hp with h1 | h2 <;>
                  [have := congrArg Prod.fst h1; have := congrArg Prod.fst h2] <;> omega
              exact Or.inl (Or.inl (hZ_sub (hBC_in_Z s i hi0 hi_lt).2))
          · cases s
            · exact Or.inl (Or.inr ⟨v, ha, rfl⟩)
            · exact Or.inr ⟨v, ha, rfl⟩
      constructor
      · rintro ⟨u, ⟨hu, hp⟩, huniq⟩
        obtain ⟨v, hv, hvp, rfl⟩ := (hinc_iff u).mp ⟨hu, hp⟩
        refine ⟨v, ⟨hv, hvp⟩, ?_⟩
        rintro v' ⟨hv', hvp'⟩
        exact phiS_inj h s (huniq _ ((hinc_iff _).mpr ⟨v', hv', hvp', rfl⟩))
      · rintro ⟨v, ⟨hv, hvp⟩, huniq⟩
        refine ⟨phiS h s v, (hinc_iff _).mpr ⟨v, hv, hvp, rfl⟩, ?_⟩
        rintro u' ⟨hu', hp'⟩
        obtain ⟨v', hv', hvp', rfl⟩ := (hinc_iff u').mp ⟨hu', hp'⟩
        exact congrArg (phiS h s) (huniq v' ⟨hv', hvp'⟩)
  -- Helper: mid2-freedom equivalence
  have hmid_eq : ∀ (s : Bool) (e : Pt × Pt),
      e.1.1 ≤ (n : ℤ) - 1 → e.2.1 ≤ (n : ℤ) → e.1.2 ≥ 0 → e.2.2 ≥ -1 →
      ((∀ t ∈ (stW (T + n)).1, mid2 t ≠ mid2 (phiS h s s(e.1, e.2))) ↔
       (∀ t ∈ (stC n).1, mid2 t ≠ mid2 s(e.1, e.2))) := by
    intro s e hx1 hx2 hy1 hy2
    have hmx_side : if s then 1 ≤ (mid2 (phiS h s s(e.1, e.2))).1
        else (mid2 (phiS h s s(e.1, e.2))).1 ≤ -1 := by
      rw [mid2_phiS_mk]; cases s <;> simp <;> omega
    have hmy_lo : 2 * (T : ℤ) - 1 ≤ (mid2 (phiS h s s(e.1, e.2))).2 := by
      rw [mid2_phiS_mk]; cases s <;> simp <;> omega
    constructor
    · intro hW t ht hmid
      rw [stC_edges_eq hn1] at ht
      rcases ht with hb | ha
      · rcases hb with ⟨i, hi0, rfl | rfl⟩
        · have hi_lt : i < (h : ℤ) := by
            have := congrArg Prod.fst hmid; simp [mid2_mk] at this; omega
          apply hW (phiS h s s((2 * i, 0), (2 * i + 1, -1)))
          · rw [hS_eq]; exact Or.inl (Or.inl (hZ_sub (hBC_in_Z s i hi0 hi_lt).1))
          · exact (mid2_phiS_eq h s _ _).mpr hmid
        · have hi_lt : i < (h : ℤ) := by
            have := congrArg Prod.fst hmid; simp [mid2_mk] at this; omega
          apply hW (phiS h s s((2 * i + 1, -1), (2 * i + 2, 0)))
          · rw [hS_eq]; exact Or.inl (Or.inl (hZ_sub (hBC_in_Z s i hi0 hi_lt).2))
          · exact (mid2_phiS_eq h s _ _).mpr hmid
      · apply hW (phiS h s t)
        · rw [hS_eq]; cases s
          · exact Or.inl (Or.inr ⟨t, ha, rfl⟩)
          · exact Or.inr ⟨t, ha, rfl⟩
        · exact (mid2_phiS_eq h s _ _).mpr hmid
    · intro hC t ht hmid
      rw [hS_eq] at ht
      rcases ht with (htW | htL) | htR
      · by_cases hZ : t ∈ Z h
        · obtain ⟨b, hb, rfl⟩ := hZ_in_BC s t hZ
          exact hC b (B_C_sub_stC hn1 hb) ((mid2_phiS_eq h s _ _).mp hmid)
        · induction t using Sym2.ind with
          | _ a b =>
            have ha := hbelow _ htW hZ a (Sym2.mem_mk_left _ _)
            have hb := hbelow _ htW hZ b (Sym2.mem_mk_right _ _)
            have := congrArg Prod.snd hmid; simp [mid2_mk] at this; omega
      · cases s
        · rcases htL with ⟨b, hb, rfl⟩
          exact hC b (A_C_sub_stC hn1 hb) ((mid2_phiS_eq h false _ _).mp hmid)
        · induction t using Sym2.ind with
          | _ a b =>
            have ha := hAC_x false _ htL a (Sym2.mem_mk_left _ _)
            have hb := hAC_x false _ htL b (Sym2.mem_mk_right _ _)
            have := congrArg Prod.fst hmid
            simp only [mid2_mk, Bool.false_eq_true, if_false, if_true] at ha hb hmx_side this; omega
      · cases s
        · induction t using Sym2.ind with
          | _ a b =>
            have ha := hAC_x true _ htR a (Sym2.mem_mk_left _ _)
            have hb := hAC_x true _ htR b (Sym2.mem_mk_right _ _)
            have := congrArg Prod.fst hmid
            simp only [mid2_mk, Bool.false_eq_true, if_false, if_true] at ha hb hmx_side this; omega
        · rcases htR with ⟨b, hb, rfl⟩
          exact hC b (A_C_sub_stC hn1 hb) ((mid2_phiS_eq h true _ _).mp hmid)
  -- cand decomposition
  have hcand_eq : cand R_W (stW (T + n)) =
      phiE h false '' cand R_C (stC n) ∪ phiE h true '' cand R_C (stC n) := by
    ext e
    constructor
    · rintro ⟨o', ho', hexp', htr', hreg', hmid'⟩
      rw [hF_eq] at ho'
      rcases ho' with ⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩
      · -- o' = phiE h false o
        obtain ⟨hox, hoy, hom1, _⟩ := corner_front_bounds hn1 o ho
        set c : Pt × Pt := (o.2, (e.2.1 + h, e.2.2 - 2 * h))
        have he_eq : e = phiE h false c := by
          apply Prod.ext
          · exact htr'.1
          · simp [phiE, phi, c]
        rw [he_eq] at htr' hreg' hmid' ⊢
        have hc_turn : Turn o c := (turn_phiE h false o c).mp htr'
        have hcx1 : c.1.1 ≤ (n : ℤ) - 1 := by rw [hc_turn.1]; exact hox
        have hcx2 : c.2.1 ≤ (n : ℤ) := by have := hc_turn.2.1; linarith [abs_le.mp this]
        have hc_reg : c.2 ∈ R_C := (phi_region (by omega : c.2.1 ≤ h)).mp hreg'
        have hc_exp : Exposed (stC n).1 o.2 := (hexp_eq false o ho).mp hexp'
        have hcy1 : c.1.2 ≥ 0 := by
          rw [hc_turn.1]
          by_contra hlt; have hm1 : o.2.2 = -1 := by omega
          rcases hom1 hm1 with ⟨i, hi0, hox_eq⟩
          have hp : o.2 = (2 * i + 1, -1) := Prod.ext hox_eq hm1
          rcases hc_exp with ⟨u, _, huniq⟩
          have := (huniq _ ⟨B_C_sub_stC hn1 ⟨i, hi0, Or.inl rfl⟩, hp ▸ Sym2.mem_mk_right _ _⟩).trans
            (huniq _ ⟨B_C_sub_stC hn1 ⟨i, hi0, Or.inr rfl⟩, hp ▸ Sym2.mem_mk_left _ _⟩).symm
          rw [Sym2.eq_iff] at this
          rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            [have := congrArg Prod.fst ha; have := congrArg Prod.fst ha] <;> dsimp at this <;> omega
        have hcy2 : c.2.2 ≥ -1 := by have := hc_turn.2.2.1; linarith [abs_le.mp this]
        have hc_mid : ∀ t ∈ (stC n).1, mid2 t ≠ mid2 s(c.1, c.2) :=
          (hmid_eq false c hcx1 hcx2 hcy1 hcy2).mp hmid'
        exact Or.inl ⟨c, ⟨o, ho, hc_exp, hc_turn, hc_reg, hc_mid⟩, rfl⟩
      · -- o' = phiE h true o
        obtain ⟨hox, hoy, hom1, _⟩ := corner_front_bounds hn1 o ho
        set c : Pt × Pt := (o.2, (h - e.2.1, e.2.2 - 2 * h))
        have he_eq : e = phiE h true c := by
          apply Prod.ext
          · exact htr'.1
          · simp [phiE, phi, c]
        rw [he_eq] at htr' hreg' hmid' ⊢
        have hc_turn : Turn o c := (turn_phiE h true o c).mp htr'
        have hcx1 : c.1.1 ≤ (n : ℤ) - 1 := by rw [hc_turn.1]; exact hox
        have hcx2 : c.2.1 ≤ (n : ℤ) := by have := hc_turn.2.1; linarith [abs_le.mp this]
        have hc_reg : c.2 ∈ R_C := (phi_region (by omega : c.2.1 ≤ h)).mp hreg'
        have hc_exp : Exposed (stC n).1 o.2 := (hexp_eq true o ho).mp hexp'
        have hcy1 : c.1.2 ≥ 0 := by
          rw [hc_turn.1]
          by_contra hlt; have hm1 : o.2.2 = -1 := by omega
          rcases hom1 hm1 with ⟨i, hi0, hox_eq⟩
          have hp : o.2 = (2 * i + 1, -1) := Prod.ext hox_eq hm1
          rcases hc_exp with ⟨u, _, huniq⟩
          have := (huniq _ ⟨B_C_sub_stC hn1 ⟨i, hi0, Or.inl rfl⟩, hp ▸ Sym2.mem_mk_right _ _⟩).trans
            (huniq _ ⟨B_C_sub_stC hn1 ⟨i, hi0, Or.inr rfl⟩, hp ▸ Sym2.mem_mk_left _ _⟩).symm
          rw [Sym2.eq_iff] at this
          rcases this with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            [have := congrArg Prod.fst ha; have := congrArg Prod.fst ha] <;> dsimp at this <;> omega
        have hcy2 : c.2.2 ≥ -1 := by have := hc_turn.2.2.1; linarith [abs_le.mp this]
        have hc_mid : ∀ t ∈ (stC n).1, mid2 t ≠ mid2 s(c.1, c.2) :=
          (hmid_eq true c hcx1 hcx2 hcy1 hcy2).mp hmid'
        exact Or.inr ⟨c, ⟨o, ho, hc_exp, hc_turn, hc_reg, hc_mid⟩, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨hx1, hx2, hy1, hy2⟩ := corner_cand_bounds hn1 hc
        rcases hc with ⟨o, ho, hexp, htr, hreg, hmid⟩
        exact ⟨phiE h false o, by rw [hF_eq]; exact Or.inl ⟨o, ho, rfl⟩,
          (hexp_eq false o ho).mpr hexp, (turn_phiE h false o c).mpr htr,
          (phi_region (by omega : c.2.1 ≤ h)).mpr hreg,
          (hmid_eq false c hx1 hx2 hy1 hy2).mpr hmid⟩
      · obtain ⟨hx1, hx2, hy1, hy2⟩ := corner_cand_bounds hn1 hc
        rcases hc with ⟨o, ho, hexp, htr, hreg, hmid⟩
        exact ⟨phiE h true o, by rw [hF_eq]; exact Or.inr ⟨o, ho, rfl⟩,
          (hexp_eq true o ho).mpr hexp, (turn_phiE h true o c).mpr htr,
          (phi_region (by omega : c.2.1 ≤ h)).mpr hreg,
          (hmid_eq true c hx1 hx2 hy1 hy2).mpr hmid⟩
  -- placed decomposition (mid2.1 ≤ -1 vs ≥ 1 separates L and R!)
  have hplaced_eq : placed R_W (stW (T + n)) =
      phiE h false '' placed R_C (stC n) ∪ phiE h true '' placed R_C (stC n) := by
    ext e
    constructor
    · rintro ⟨hc, hok⟩
      rw [hcand_eq] at hc
      rcases hc with ⟨c, hcC, rfl⟩ | ⟨c, hcC, rfl⟩
      · refine Or.inl ⟨c, ⟨hcC, ?_⟩, rfl⟩
        intro f hfC hmid
        exact phiS_inj h false (hok (phiE h false f)
          (by rw [hcand_eq]; exact Or.inl ⟨f, hfC, rfl⟩) ((mid2_phiS_eq h false _ _).mpr hmid))
      · refine Or.inr ⟨c, ⟨hcC, ?_⟩, rfl⟩
        intro f hfC hmid
        exact phiS_inj h true (hok (phiE h true f)
          (by rw [hcand_eq]; exact Or.inr ⟨f, hfC, rfl⟩) ((mid2_phiS_eq h true _ _).mpr hmid))
    · rintro (⟨c, ⟨hcC, hokC⟩, rfl⟩ | ⟨c, ⟨hcC, hokC⟩, rfl⟩)
      · refine ⟨by rw [hcand_eq]; exact Or.inl ⟨c, hcC, rfl⟩, ?_⟩
        intro f hfW hmid
        rw [hcand_eq] at hfW
        rcases hfW with ⟨g, hgC, rfl⟩ | ⟨g, hgC, rfl⟩
        · exact congrArg (phiS h false) (hokC g hgC ((mid2_phiS_eq h false _ _).mp hmid))
        · exfalso
          obtain ⟨hx1c, hx2c, _, _⟩ := corner_cand_bounds hn1 hcC
          obtain ⟨hx1g, hx2g, _, _⟩ := corner_cand_bounds hn1 hgC
          have := congrArg Prod.fst hmid; simp [mid2_mk, phiE, phi] at this; omega
      · refine ⟨by rw [hcand_eq]; exact Or.inr ⟨c, hcC, rfl⟩, ?_⟩
        intro f hfW hmid
        rw [hcand_eq] at hfW
        rcases hfW with ⟨g, hgC, rfl⟩ | ⟨g, hgC, rfl⟩
        · exfalso
          obtain ⟨hx1c, hx2c, _, _⟩ := corner_cand_bounds hn1 hcC
          obtain ⟨hx1g, hx2g, _, _⟩ := corner_cand_bounds hn1 hgC
          have := congrArg Prod.fst hmid; simp [mid2_mk, phiE, phi] at this; omega
        · exact congrArg (phiS h true) (hokC g hgC ((mid2_phiS_eq h true _ _).mp hmid))
  have hF_next : (stW (T + (n + 1))).2 =
      phiE h false '' (stC (n + 1)).2 ∪ phiE h true '' (stC (n + 1)).2 := by
    rw [show T + (n + 1) = (T + n) + 1 by omega, stW_succ (by omega : 1 ≤ T + n), step_eq,
      stC_succ hn1, step_eq]
    exact hplaced_eq
  have hS_next : (stW (T + (n + 1))).1 =
      (stW T).1 ∪ phiS h false '' A_C (n + 1) ∪ phiS h true '' A_C (n + 1) := by
    rw [show T + (n + 1) = (T + n) + 1 by omega, stW_succ (by omega : 1 ≤ T + n), step_eq, hS_eq,
      hplaced_eq]
    have hA_eq : A_C (n + 1) = A_C n ∪ edgesOf (stC (n + 1)).2 := by
      cases n with
      | zero => omega
      | succ m => rfl
    rw [hA_eq, Set.image_union, Set.image_union]
    have hpl_img : ∀ s : Bool, edgesOf (phiE h s '' placed R_C (stC n)) =
        phiS h s '' edgesOf (stC (n + 1)).2 := by
      intro s
      rw [stC_succ hn1, step_eq]
      ext u
      simp only [edgesOf, edgeSet, Set.mem_image, phiE]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨s(c.1, c.2), ⟨c, hc, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have hedges_union : ∀ A B : Set (Pt × Pt), edgesOf (A ∪ B) = edgesOf A ∪ edgesOf B :=
      fun _ _ => Set.image_union _ _ _
    dsimp only
    rw [hedges_union, hpl_img false, hpl_img true]
    ext u; simp only [Set.mem_union]; tauto
  -- Cardinality identity: U_L and U_R are disjoint (mid2.1 ≤ -1 vs ≥ 1)
  have hcard : a194441 (T + (n + 1)) = 2 * a194693 (n + 1) := by
    rw [a194441_eq (by omega : 1 ≤ T + (n + 1)), a194693_eq (by omega : 1 ≤ n + 1), hF_next]
    set U_L := phiS h false '' edgesOf (stC (n + 1)).2
    set U_R := phiS h true '' edgesOf (stC (n + 1)).2
    have himg : edgesOf (phiE h false '' (stC (n + 1)).2 ∪ phiE h true '' (stC (n + 1)).2) = U_L ∪ U_R := by
      ext u; simp only [edgesOf, edgeSet, U_L, U_R, Set.mem_image, Set.mem_union, phiE]
      constructor
      · rintro ⟨_, (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩), rfl⟩
        · exact Or.inl ⟨s(c.1, c.2), ⟨c, hc, rfl⟩, rfl⟩
        · exact Or.inr ⟨s(c.1, c.2), ⟨c, hc, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨c, hc, rfl⟩, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
        · exact ⟨_, Or.inl ⟨c, hc, rfl⟩, rfl⟩
        · exact ⟨_, Or.inr ⟨c, hc, rfl⟩, rfl⟩
    have hdisj : Disjoint U_L U_R := by
      rw [Set.disjoint_left]
      rintro u ⟨_, ⟨c, hc, rfl⟩, rfl⟩ ⟨_, ⟨d, hd, rfl⟩, heq⟩
      rw [stC_succ hn1, step_eq] at hc hd
      obtain ⟨hx1c, hx2c, _, _⟩ := corner_cand_bounds hn1 hc.1
      obtain ⟨hx1d, hx2d, _, _⟩ := corner_cand_bounds hn1 hd.1
      have := congrArg (fun x => (mid2 x).1) heq
      change (mid2 (phiS h true s(d.1, d.2))).1 = (mid2 (phiS h false s(c.1, c.2))).1 at this
      rw [mid2_phiS_mk, mid2_phiS_mk] at this
      simp only [Bool.false_eq_true, if_false, if_true] at this; omega
    have hfinC : (edgesOf (stC (n + 1)).2).Finite := (stC_front_finite (n + 1)).image _
    rw [himg, Set.ncard_union_eq hdisj (hfinC.image _) (hfinC.image _),
      Set.ncard_image_of_injective _ (phiS_inj h false),
      Set.ncard_image_of_injective _ (phiS_inj h true)]
    ring
  exact ⟨hS_next, hF_next, hcard⟩

private theorem bisim_all {k : ℕ} (hk : 1 ≤ k) (h4 : a194441 (2 ^ k + 1) = 4) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (k - 1) + 1 →
      (stW (2 ^ k + n)).1 = (stW (2 ^ k)).1 ∪ phiS ((2 ^ (k - 1) : ℕ) : ℤ) false '' A_C n ∪
        phiS ((2 ^ (k - 1) : ℕ) : ℤ) true '' A_C n ∧
      (stW (2 ^ k + n)).2 = phiE ((2 ^ (k - 1) : ℕ) : ℤ) false '' (stC n).2 ∪
        phiE ((2 ^ (k - 1) : ℕ) : ℤ) true '' (stC n).2 ∧
      a194441 (2 ^ k + n) = 2 * a194693 n := by
  obtain ⟨hZ_sub, hbelow, _, _, _, _, _⟩ := wide_at_pow2 hk
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn1 hnh
    cases n with
    | zero =>
      obtain ⟨hS, hF⟩ := stage_T_plus_one hk h4
      exact ⟨hS, hF, h4.trans (by
        rw [a194693_eq le_rfl]
        change 4 = 2 * (edgesOf I_C).ncard
        have : edgesOf I_C = {s((0, 0), (-1, 0)), s((0, 0), (0, 1))} := by
          ext u; simp [edgesOf, edgeSet, I_C, eq_comm]
        rw [this, Set.ncard_pair (by
          intro h; have := congrArg (fun x => (mid2 x).1) h; simp [mid2_mk] at this)]
      )⟩
    | succ m =>
      obtain ⟨hS, hF, _⟩ := ih (by omega) (by omega)
      exact bisim_step hk (by omega) (by omega) hZ_sub hbelow hS hF

private theorem main_of_reset (hR : ∀ᶠ k : ℕ in Filter.atTop, a194441 (2 ^ k + 1) = 4) :
    type_of% @OMA.S_oeis_a194696.main := by
  intro n hn
  filter_upwards [hR, Filter.eventually_ge_atTop n] with k hk4 hkn
  have hk1 : 1 ≤ k := by omega
  have hle : n ≤ 2 ^ (k - 1) + 1 := by
    have : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
    omega
  exact (bisim_all hk1 hk4 n hn hle).2.2

end P7S4


private lemma h1_bridge (h1 : H1) : P7R1.H1_x := by
  intro k hk
  let le (u v : ℤ × ℤ) := u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)
  let E (u v : ℤ × ℤ) := if le u v then (u, v) else (v, u)
  let D (e : (ℤ × ℤ) × (ℤ × ℤ)) := e.1.1 != e.2.1 && e.1.2 != e.2.2
  let O (e : (ℤ × ℤ) × (ℤ × ℤ)) := E (e.1.1, e.2.2) (e.2.1, e.1.2)
  let B (d : ℤ × ℤ) := if d.1 = 0 then [(1, d.2), (-1, d.2)] else if d.2 = 0 then [(d.1, 1), (d.1, -1)] else [(d.1, 0), (0, d.2)]
  let V (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := S.biUnion fun e => {e.1, e.2}
  let N (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (v : ℤ × ℤ) := (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e => if e.1 = v then e.2 else e.1
  let R (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (V S).biUnion fun v => if (N S v).card = 1 then (N S v).biUnion fun u => (B (v.1 - u.1, v.2 - u.2)).toFinset.image fun d => E v (v.1 + d.1, v.2 + d.2) else ∅
  let F (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (R S).filter fun e => e ∉ S ∧ ¬(D e = true ∧ O e ∈ S)
  let st : ℕ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun t => Nat.rec ∅ (fun m s => match m with | 0 => {E (0,0) (1,0), E (0,0) (-1,0), E (0,0) (0,1), E (0,0) (0,-1)} | _ + 1 => s ∪ (F s).filter fun e => ¬(D e = true ∧ O e ∈ F s)) t
  have hle : le = P7X.ptLe := rfl
  have hE : E = P7X.mkEdge := by funext u v; dsimp [E, P7X.mkEdge]; rw [hle]
  have hD : D = P7X.isDiag := rfl
  have hO : O = P7X.oppDiag := by funext e; dsimp [O, P7X.oppDiag]; rw [hE]
  have hB : B = P7X.branchDirs := rfl
  have hV : V = P7X.vertices := rfl
  have hN : N = P7X.neighbors := rfl
  have hR : R = P7X.rawCandidates := by funext S; dsimp [R, P7X.rawCandidates]; rw [hV, hN, hB, hE]
  have hF : F = P7X.freeCandidates := by funext S; dsimp [F, P7X.freeCandidates]; rw [hR, hD, hO]
  have hst : ∀ n, st n = P7X.structureAt n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => dsimp [st, P7X.structureAt, P7X.initialCross]; rw [hE]
      | succ r =>
        show st (r + 1) ∪ (F (st (r + 1))).filter (fun e => ¬(D e = true ∧ O e ∈ F (st (r + 1)))) = P7X.step (P7X.structureAt (r + 1))
        rw [hF, hD, hO, ih]
        rfl
  have h := h1 k hk
  dsimp only [H1] at h
  change ∀ w : ℤ × ℤ, (|w.1| < ((2 ^ k : ℕ) : ℤ) ∧ |w.2| < ((2 ^ k : ℕ) : ℤ) ∧ |w.1| + |w.2| < ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) / 2) →
      w ∉ V (st (2 ^ k - 1)) → ∀ u : ℤ × ℤ,
      E w u ∈ R (st (2 ^ k - 1)) →
      (∀ v : ℤ × ℤ, E w v ∈ R (st (2 ^ k - 1)) → v = u) →
      (D (E w u) = true ∧ O (E w u) ∈ st (2 ^ k - 1)) at h
  rw [hst (2 ^ k - 1), hV, hR, hD, hO, hE] at h
  exact h

private lemma h2_bridge (h2 : H2) : P7R1.H2_x := by
  intro k hk
  let le (u v : ℤ × ℤ) := u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)
  let E (u v : ℤ × ℤ) := if le u v then (u, v) else (v, u)
  let D (e : (ℤ × ℤ) × (ℤ × ℤ)) := e.1.1 != e.2.1 && e.1.2 != e.2.2
  let O (e : (ℤ × ℤ) × (ℤ × ℤ)) := E (e.1.1, e.2.2) (e.2.1, e.1.2)
  let B (d : ℤ × ℤ) := if d.1 = 0 then [(1, d.2), (-1, d.2)] else if d.2 = 0 then [(d.1, 1), (d.1, -1)] else [(d.1, 0), (0, d.2)]
  let V (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := S.biUnion fun e => {e.1, e.2}
  let N (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (v : ℤ × ℤ) := (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e => if e.1 = v then e.2 else e.1
  let R (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (V S).biUnion fun v => if (N S v).card = 1 then (N S v).biUnion fun u => (B (v.1 - u.1, v.2 - u.2)).toFinset.image fun d => E v (v.1 + d.1, v.2 + d.2) else ∅
  let F (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := (R S).filter fun e => e ∉ S ∧ ¬(D e = true ∧ O e ∈ S)
  let st : ℕ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun t => Nat.rec ∅ (fun m s => match m with | 0 => {E (0,0) (1,0), E (0,0) (-1,0), E (0,0) (0,1), E (0,0) (0,-1)} | _ + 1 => s ∪ (F s).filter fun e => ¬(D e = true ∧ O e ∈ F s)) t
  have hle : le = P7X.ptLe := rfl
  have hE : E = P7X.mkEdge := by funext u v; dsimp [E, P7X.mkEdge]; rw [hle]
  have hD : D = P7X.isDiag := rfl
  have hO : O = P7X.oppDiag := by funext e; dsimp [O, P7X.oppDiag]; rw [hE]
  have hB : B = P7X.branchDirs := rfl
  have hV : V = P7X.vertices := rfl
  have hN : N = P7X.neighbors := rfl
  have hR : R = P7X.rawCandidates := by funext S; dsimp [R, P7X.rawCandidates]; rw [hV, hN, hB, hE]
  have hF : F = P7X.freeCandidates := by funext S; dsimp [F, P7X.freeCandidates]; rw [hR, hD, hO]
  have hst : ∀ n, st n = P7X.structureAt n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => dsimp [st, P7X.structureAt, P7X.initialCross]; rw [hE]
      | succ r =>
        show st (r + 1) ∪ (F (st (r + 1))).filter (fun e => ¬(D e = true ∧ O e ∈ F (st (r + 1)))) = P7X.step (P7X.structureAt (r + 1))
        rw [hF, hD, hO, ih]
        rfl
  have h := h2 k hk
  dsimp only [H2] at h
  change ∀ w : ℤ × ℤ, (|w.1| < ((2 ^ k : ℕ) : ℤ) ∧ |w.2| < ((2 ^ k : ℕ) : ℤ) ∧ |w.1| + |w.2| < ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) / 2) →
      w ∉ V (st (2 ^ k - 1)) → ∀ u : ℤ × ℤ,
      E w u ∈ R (st (2 ^ k - 1)) →
      ¬(D (E w u) = true ∧ O (E w u) ∈ st (2 ^ k - 1)) →
      (∃ v : ℤ × ℤ, v ≠ u ∧ E w v ∈ R (st (2 ^ k - 1))) →
      ∃ t : ℤ × ℤ, t ≠ u ∧ E w t ∈ R (st (2 ^ k - 1)) ∧
        ¬(D (E w t) = true ∧ O (E w t) ∈ st (2 ^ k - 1)) at h
  rw [hst (2 ^ k - 1), hV, hR, hD, hO, hE] at h
  exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194696.main := by
  intro h1 h2
  have h1x : P7R1.H1_x := h1_bridge h1
  have h2x : P7R1.H2_x := h2_bridge h2
  apply P7S4.main_of_reset
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact P7W.a194441_pow2_succ_eq_four h1x h2x k hk

end OMA.R_oeis_a194696_R1
