import OMAReductions.R_oeis_a194696_R1_H2_R1
import Mathlib
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
Unconditional proof of `OMA.R_oeis_a194696_R1.H2.R1.H1` (ported from `oeis-a194433.R1.H2.R1.H1`).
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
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
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @OMA.R_oeis_a194433_R1.turn_four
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @OMA.R_oeis_a194433_R1.dirs_turn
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @OMA.R_oeis_a194433_R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @OMA.R_oeis_a194433_R1.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @OMA.R_oeis_a194433_R1.raw_canon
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @OMA.R_oeis_a194433_R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @OMA.R_oeis_a194433_R1.opp_turn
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
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @OMA.R_oeis_a194433_R1.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @OMA.R_oeis_a194433_R1.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @OMA.R_oeis_a194433_R1.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @OMA.R_oeis_a194433_R1.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @OMA.R_oeis_a194433_R1.raw_unit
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @OMA.R_oeis_a194433_R1.added_invariants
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
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_mirrored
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
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @OMA.R_oeis_a194433_R1.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @OMA.R_oeis_a194433_R1.dirs_mirror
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
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @OMA.R_oeis_a194433_R1.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @OMA.R_oeis_a194433_R1.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @OMA.R_oeis_a194433_R1.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @OMA.R_oeis_a194433_R1.opp_mirrored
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @OMA.R_oeis_a194433_R1.added_mirror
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @OMA.R_oeis_a194433_R1.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @OMA.R_oeis_a194433_R1.bound_next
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
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @OMA.R_oeis_a194433_R1.bounds_at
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @OMA.R_oeis_a194433_R1.bounds_at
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
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @OMA.R_oeis_a194433_R1.tip_neighbors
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @OMA.R_oeis_a194433_R1.raw_from_tip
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @OMA.R_oeis_a194433_R1.raw_from_tip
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
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.axial_tip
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
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @OMA.R_oeis_a194433_R1.bounds_at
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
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
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @OMA.R_oeis_a194433_R1.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.outgoing_column_added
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
  have bit_zero : ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := @OMA.R_oeis_a194433_R1.bit_zero
  have bit_succ : ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := @OMA.R_oeis_a194433_R1.bit_succ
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
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @OMA.R_oeis_a194433_R1.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @OMA.R_oeis_a194433_R1.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @OMA.R_oeis_a194433_R1.columnLeaf_one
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @OMA.R_oeis_a194433_R1.local_turn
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @OMA.R_oeis_a194433_R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @OMA.R_oeis_a194433_R1.free_origin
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
      (_h : e ∈ rawCandidates S), UnitEdge e := @OMA.R_oeis_a194433_R1.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @OMA.R_oeis_a194433_R1.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @OMA.R_oeis_a194433_R1.opposite_changes_color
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @OMA.R_oeis_a194433_R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @OMA.R_oeis_a194433_R1.free_origin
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
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @OMA.R_oeis_a194433_R1.raw_of_proposes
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @OMA.R_oeis_a194433_R1.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @OMA.R_oeis_a194433_R1.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @OMA.R_oeis_a194433_R1.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @OMA.R_oeis_a194433_R1.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.next_color_formula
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
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stages_from_two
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
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stages_from_two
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @OMA.R_oeis_a194433_R1.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @OMA.R_oeis_a194433_R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))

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
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @OMA.R_oeis_a194433_R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @OMA.R_oeis_a194433_R1.stage_reflection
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
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have vertex_rot : ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.vertex_rot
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @OMA.R_oeis_a194433_R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @OMA.R_oeis_a194433_R1.stage_reflection
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have vertex_mirror : ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.vertex_mirror
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_mirror n v).mpr hv,fun h => old ((vertex_mirror _ v).mp h),?_⟩
    rw [neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice true)), degree]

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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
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
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @OMA.R_oeis_a194433_R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stage_profile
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @OMA.R_oeis_a194433_R1.unit_neighbor
  have inherited : ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := @OMA.R_oeis_a194433_R1.inherited
  have moving : ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
      (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := @OMA.R_oeis_a194433_R1.moving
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
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @OMA.R_oeis_a194433_R1.slant_at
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
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @OMA.R_oeis_a194433_R1.slant_at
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
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @OMA.R_oeis_a194433_R1.slant_vertex_bound
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @OMA.R_oeis_a194433_R1.slant_point_sum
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
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @OMA.R_oeis_a194433_R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @OMA.R_oeis_a194433_R1.slant_point_sum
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
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @OMA.R_oeis_a194433_R1.slant_vertex_bound
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.next_absent
  have outward_step : ∀ {n : ℕ} {i j : ℤ} {u : Point}
      (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
        ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := @OMA.R_oeis_a194433_R1.outward_step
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @OMA.R_oeis_a194433_R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @OMA.R_oeis_a194433_R1.slant_point_sum
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.next_absent
  have slant_added : ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.slant_added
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
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @OMA.R_oeis_a194433_R1.bit_at_power
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @OMA.R_oeis_a194433_R1.bit_succ_ne_zero
  have slantLeaf_next : ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
        (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := @OMA.R_oeis_a194433_R1.slantLeaf_next
  have slantLeaf_one : ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := @OMA.R_oeis_a194433_R1.slantLeaf_one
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
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @OMA.R_oeis_a194433_R1.bit_at_power
  have slantLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := @OMA.R_oeis_a194433_R1.slantLeaf_iff_bit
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
          (if n%2=0 then j=i ∨ j=i+1 else j=i) := @OMA.R_oeis_a194433_R1.slant_neighbors
  have slantLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := @OMA.R_oeis_a194433_R1.slantLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (i : ℤ) => slantLeaf_dyadic (fun _ hn => slant_neighbors hn) hk i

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
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_root_.OMA.R_oeis_a194433_R1.turn_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @_root_.OMA.R_oeis_a194433_R1.added_invariants
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_root_.OMA.R_oeis_a194433_R1.structure_invariants
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_root_.OMA.R_oeis_a194433_R1.mirrored_mk
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @_root_.OMA.R_oeis_a194433_R1.added_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @_root_.OMA.R_oeis_a194433_R1.stage_reflection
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

end OMA.R_oeis_a194433_R1


namespace OMA.R_oeis_a194433_R1_H2_R1
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def H1 : Prop :=
let E:=mkEdge
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 let B:=(Finset.range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=lip (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=neighbors a
  let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
let all (_:Point):=true
(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1
 (∀j<k,let h:=2^j;2≤h→∀o,(R o h all (2*h)).2=∅)→
 (∀p,p∉vertices (structureAt (n-1))→(neighbors (structureAt n) p).card=1→|p.1|=n∨|p.2|=n)∧
 (2≤k→∀p u,(p,u)∈(R false (2*d) all (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))∧
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (cap c) T).2=∅)

end OMA.R_oeis_a194433_R1_H2_R1


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6b493726f50111fb5801cd6e3c361e951ffe5fe/proofs/oeis-a194433.R1.H1.R1.H1.lean (via LTS Wiki)
-- Original proof by avivorly, https://lefttosolve.com/r/21367
-- Ported to the identical H1 of the H2 reduction. The only change to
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

namespace ToothpickGrowth
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def OnSquare (n : ℕ) (v : Point) : Prop := |v.1| = (n : ℤ) ∨ |v.2| = (n : ℤ)
end ToothpickGrowth
end

section

namespace ToothpickGrowth.Room
namespace FencesFacts
end FencesFacts
open FencesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem FencesFacts.nextContains (t : ℕ) : structureAt t ⊆ structureAt (t+1) := by
  cases t with
  | zero => exact Finset.empty_subset _
  | succ t => rw [structure_next (by omega : 1 ≤ t+1)]; exact Finset.subset_union_left

theorem histories {i j : ℕ} (time : i≤j) : structureAt i ⊆ structureAt j := by
  induction j, time using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih => exact ih.trans (nextContains j)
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

def Oct (w : Point) : Prop := 0 < w.2 ∧ w.2 < w.1
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth
namespace SeparatorFacts
end SeparatorFacts
open SeparatorFacts

open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def sectorReflection (diagonal : Bool) (v : Point) : Point :=
  if diagonal then (v.2,v.1) else (v.1,-v.2)

private theorem SeparatorFacts.refl_neighbor (d : Bool) {n : ℕ} {v u : Point}
    (h : u ∈ neighbors (structureAt n) v) :
    sectorReflection d u ∈ neighbors (structureAt n) (sectorReflection d v) := by
  let hmir (v : Point) : Point := (v.1,-v.2)
  have hm : hmir u ∈ neighbors (structureAt n) (hmir v) := by
    have eq : neighbors (structureAt n) (hmir v) =
        (neighbors (structureAt n) v).image hmir :=
      neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v
    rw [eq]
    exact Finset.mem_image_of_mem _ h
  cases d with
  | false => exact hm
  | true =>
    let turn (z : Point) : Point := (-z.2,z.1)
    have eq : neighbors (structureAt n) (turn (hmir v)) =
        (neighbors (structureAt n) (hmir v)).image turn :=
      neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1 _
    have : turn (hmir u) ∈ neighbors (structureAt n) (turn (hmir v)) :=
      eq ▸ Finset.mem_image_of_mem _ hm
    simpa [sectorReflection,turn,hmir] using this

private theorem SeparatorFacts.only_neighbor_fixed {n : ℕ} {d : Bool} {v u : Point}
    (fixed : sectorReflection d v = v) (h : (neighbors (structureAt n) v).card = 1)
    (hu : u ∈ neighbors (structureAt n) v) : sectorReflection d u = u := by
  have hv := refl_neighbor d hu
  rw [fixed] at hv
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h
  simp only [hz,Finset.mem_singleton] at hv hu
  exact hv.trans hu.symm

private theorem SeparatorFacts.distinct_neighbor {n : ℕ} {v u : Point}
    (h : u ∈ neighbors (structureAt n) v) : v ≠ u := by
  obtain ⟨e,he,ends⟩ := (neighbor_iff _ _ _).mp h
  have hne := ((structure_invariants n).2.2 e he).2.2.2.2
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hne
  · exact hne.symm

private theorem SeparatorFacts.branch_leaves_line {d : Bool} {v u b : Point}
    (vh : sectorReflection d v = v) (uh : sectorReflection d u = u) (ne : v ≠ u)
    (br : b ∈ branchDirs (v.1-u.1,v.2-u.2)) :
    sectorReflection d (v.1+b.1,v.2+b.2) ≠ (v.1+b.1,v.2+b.2) := by
  rcases v with ⟨x,y⟩
  rcases u with ⟨p,q⟩
  rcases b with ⟨s,t⟩
  cases d <;> simp [sectorReflection] at vh uh ⊢
  · have yy : y = 0 := by omega
    have qq : q = 0 := by omega
    have dx : x-p ≠ 0 := by intro h; exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [branchDirs,yy,qq,dx] at br
    rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · have eqx : x = y := by omega
    have eqp : p = q := by omega
    have dx : x-p ≠ 0 := by intro h; exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    have dy : y-q ≠ 0 := by omega
    simp [branchDirs,dx,dy] at br
    rcases br with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- No proposal can run along a coordinate or diagonal mirror line. -/
theorem no_raw_along_symmetry {n : ℕ} (d : Bool) {p q : Point}
    (hp : sectorReflection d p = p) (hq : sectorReflection d q = q) :
    mkEdge p q ∉ rawCandidates (structureAt n) := by
  intro h
  obtain ⟨v,_,degree,u,hu,b,br,hh⟩ := (raw_witness _ _).mp h
  rcases in_mk_edge hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact branch_leaves_line hp (only_neighbor_fixed hp degree hu) (distinct_neighbor hu) br hq
  · exact branch_leaves_line hq (only_neighbor_fixed hq degree hu) (distinct_neighbor hu) br hp

/-- At any stage following the seed, a newly occupied point on either mirror line
cannot be a leaf. -/
theorem symmetry_not_fresh {n : ℕ} (hn : 1 ≤ n) (d : Bool) {v : Point}
    (fixed : sectorReflection d v = v) (new : v ∉ vertices (structureAt n)) :
    (neighbors (structureAt (n+1)) v).card ≠ 1 := by
  intro h
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
  have mem : u ∈ neighbors (structureAt (n+1)) v := by simp [hu]
  have fixed' := only_neighbor_fixed fixed h mem
  exact no_raw_along_symmetry d fixed fixed' ((birth_neighbor_iff hn new u).mp mem).1
end ToothpickGrowth
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def ShellAt (n : ℕ) : Prop := ∀ p, p∉vertices (structureAt (n-1)) →
  (neighbors (structureAt n) p).card=1 → OnSquare n p
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def quarter (p : Point) : Point := (-p.2,p.1)
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room
namespace AnnulusFacts
end AnnulusFacts
open AnnulusFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def tips (n : ℕ) : Finset Point :=
  ((vertices (structureAt n)) \ (vertices (structureAt (n-1)))).filter fun p => (neighbors (structureAt n) p).card=1

private def AnnulusFacts.bad (n : ℕ) (p : Point) : Prop := p∈tips n ∧ ¬OnSquare n p

private theorem AnnulusFacts.rotateBad {n : ℕ} {p : Point} (fail : bad n p) : bad n (-p.2,p.1) := by
  refine ⟨fresh_rot n fail.1,?_⟩
  simpa [OnSquare,or_comm] using fail.2

private theorem AnnulusFacts.mirrorBad {n : ℕ} {p : Point} (fail : bad n p) : bad n (p.1,-p.2) := by
  refine ⟨fresh_mirror n fail.1,?_⟩
  simpa [OnSquare] using fail.2

/-- At a noninitial stage the eight exact native symmetries and absence of
births on the mirror axes reduce shell failure to the strict first octant. -/
theorem shellFromOctant {n : ℕ} (late : 2 ≤ n)
    (localShell : ∀ p, Oct p → p∈tips n → OnSquare n p) : ShellAt n := by
  intro p previous degree
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp degree
  have present : p∈vertices (structureAt n) := (vertex_iff _ _).mpr ⟨u,by simp [hu]⟩
  by_contra no
  have initial : bad n p := ⟨mem_freshLeaves.mpr ⟨present,previous,degree⟩,no⟩
  have outside {v : Point} (b : bad n v) : ¬(0≤v.2 ∧ v.2≤v.1) := by
    intro wedge
    obtain ⟨_,fresh,one⟩ := mem_freshLeaves.mp b.1
    have before : 1≤n-1 := by omega
    have eq : n-1+1=n := by omega
    have notAx : v.2≠0 := by
      intro axis
      exact symmetry_not_fresh before false (by ext <;> simp [sectorReflection,axis]) fresh (by simpa only [eq] using one)
    have notDiag : v.2≠v.1 := by
      intro axis
      exact symmetry_not_fresh before true (by ext <;> simp [sectorReflection,axis]) fresh (by simpa only [eq] using one)
    exact b.2 (localShell _ ⟨by omega,by omega⟩ b.1)
  have f0 := outside initial
  have f1 := outside (rotateBad initial)
  have f2 := outside (rotateBad (rotateBad initial))
  have f3 := outside (rotateBad (rotateBad (rotateBad initial)))
  have g0 := outside (mirrorBad initial)
  have g1 := outside (rotateBad (mirrorBad initial))
  have g2 := outside (rotateBad (rotateBad (mirrorBad initial)))
  have g3 := outside (rotateBad (rotateBad (rotateBad (mirrorBad initial))))
  simp only [neg_neg] at f1 f2 f3 g0 g1 g2 g3
  omega
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def flipY (p : Point) : Point := (p.1,-p.2)

inductive GridSym : (Point → Point) → Prop where
  | identity : GridSym id
  | turn {f} : GridSym f → GridSym (quarter ∘ f)
  | flip {f} : GridSym f → GridSym (flipY ∘ f)

namespace GridSym
namespace SymmetriesFacts
end SymmetriesFacts
open SymmetriesFacts
private theorem SymmetriesFacts.quarterEdge (n : ℕ) (p q : Point) :
    mkEdge (quarter p) (quarter q)∈structureAt n ↔ mkEdge p q∈structureAt n := by
  have r := mem_turn (structure_invariants n).1 (mkEdge p q) (canon_mk p q)
  rw [turn_mk] at r
  exact r

private theorem SymmetriesFacts.mirrorEdge (n : ℕ) (p q : Point) :
    mkEdge (flipY p) (flipY q)∈structureAt n ↔ mkEdge p q∈structureAt n := by
  have r := mem_mirrored (b:=true) (stage_reflection true n) (mkEdge p q) (canon_mk p q)
  rw [mirrored_mk true p q] at r
  exact r

theorem edge {f} (s : GridSym f) (n : ℕ) (p q : Point) :
    mkEdge (f p) (f q)∈structureAt n ↔ mkEdge p q∈structureAt n := by
  induction s with
  | identity => rfl
  | turn _ ih => exact (quarterEdge n _ _).trans ih
  | flip _ ih => exact (mirrorEdge n _ _).trans ih
theorem active {f} (s : GridSym f) (n : ℕ) (p : Point) :
    f p∈tips n ↔ p∈tips n := by
  have quarterIff (v : Point) : quarter v∈tips n ↔ v∈tips n := by
    refine ⟨fun h => ?_,fun h => fresh_rot n h⟩
    have fourth := fresh_rot n (fresh_rot n (fresh_rot n h))
    simpa [quarter,tips] using fourth
  have flipIff (v : Point) : flipY v∈tips n ↔ v∈tips n := by
    refine ⟨fun h => ?_,fun h => fresh_mirror n h⟩
    have twice := fresh_mirror n h
    simpa [flipY,tips] using twice
  induction s with
  | identity => rfl
  | turn _ ih => exact (quarterIff _).trans ih
  | flip _ ih => exact (flipIff _).trans ih

theorem neighbor {f} (s : GridSym f) (n : ℕ) (p q : Point) :
    f q∈neighbors (structureAt n) (f p) ↔ q∈neighbors (structureAt n) p := by
  rw [neighbor_mk (structure_invariants n).2.1,neighbor_mk (structure_invariants n).2.1]
  exact s.edge n p q
end GridSym
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def record (t : ℕ) (p u : Point) : Prop := p∈tips t ∧ u∈neighbors (structureAt t) p
theorem occupiedMono {s t : ℕ} (le : s ≤ t) : vertices (structureAt s) ⊆ vertices (structureAt t) := by
  intro p hp
  obtain ⟨e,edge,h⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨e,histories le edge,h⟩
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

namespace ToothpickGrowth.Room
namespace FrontScriptsFacts
end FrontScriptsFacts
open FrontScriptsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- An oriented proposal specifies the source and target before forgetting
their order when encoding the segment. -/
def launches (n : ℕ) (p q : Point) : Prop :=
  (neighbors (structureAt n) p).card=1 ∧ ∃ u∈neighbors (structureAt n) p,
    ∃ b∈branchDirs (p.1-u.1,p.2-u.2), (p.1+b.1,p.2+b.2)=q

def alongSlant (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2,(n:ℤ)-i)

def slantBit (n : ℕ) (i : ℤ) : Prop := pascal ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ))≠0

private theorem FrontScriptsFacts.cBit {n : ℕ} (pos : 1 ≤ n) (z : ℤ) :
    (neighbors (structureAt n) ((n:ℤ),z)).card=1 ↔ pascal (n/2) z≠0 :=
  columnLeaf_iff_bit (fun _ h => column_neighbors h) pos z
private theorem FrontScriptsFacts.priorColumn (a : ℕ) (pos : 1 ≤ a) (z : ℤ) (u : Point) :
    u∈neighbors (structureAt (a+1)) ((a:ℤ)+1,z) ↔
    ∃ j : ℤ, u=((a:ℤ),j) ∧ pascal (a/2) j≠0 ∧
      (if a%2=0 then z=j else z=j-1 ∨ z=j+1) := by
  rw [column_neighbors pos]
  constructor <;> rintro ⟨j,rfl,h,atZ⟩
  · exact ⟨j,rfl,(cBit pos j).mp h,atZ⟩
  · exact ⟨j,rfl,(cBit pos j).mpr h,atZ⟩
/-- All jets that leave the moving axial front, with source clock a+1.
The signed predecessor determines its orientation. -/
def columnJet (a : ℕ) (z : ℤ) (q : Point) : Prop :=
  a%2≠0 ∧ pascal ((a+1)/2) z≠0 ∧ ∃ s : ℤ, (s= -1 ∨ s=1) ∧
    pascal (a/2) (z-s)≠0 ∧ q=((a:ℤ)+1,z+s)
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room.Diamond
namespace DiamondFrontFacts
end DiamondFrontFacts
open DiamondFrontFacts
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

def Lip.half {p q : ℕ} (c : Lip p q) : ℕ := 2^c.h
def Lip.start {p q : ℕ} (c : Lip p q) : ℕ := (2*(c.u+c.v)+1)*c.half
def Lip.axisBase {p q : ℕ} (c : Lip p q) : Point :=
  (2*(c.start:ℤ)-1,((2*(c.u:ℤ)-2*(c.v:ℤ))-1)*c.half)
theorem starts {p q : ℕ} (c : Lip p q) : p+q=c.start+c.d := by
  have h := c.horizontal
  have v := c.vertical
  unfold Lip.start Lip.half
  nlinarith only [h,v]

/-- In the axial room's local coordinates, this is the jet from (2d+1,d)
to (2d+1,d+1) at local tick 2d+2. -/
theorem axialSource {p q : ℕ} (c : Lip p q) :
    ((2*((p:ℤ)+q),(p:ℤ)-q):Point) =
    (c.axisBase.1+2*c.d+1,c.axisBase.2+c.d) := by
  have h := c.horizontal
  have v := c.vertical
  zify at h v
  dsimp [Lip.axisBase,Lip.start,Lip.half]; push_cast at *
  apply Prod.ext <;> dsimp <;> nlinarith only [h,v]
/-- Every addressed chamber in a dyadic principal triangle closes by its
ending Pascal row. This supplies the local clock budget for retirement. -/
theorem finishesBy {p q k : ℕ} (c : Lip p q) (before : p+q<2^k) :
    c.start+c.half≤2^k := by
  have sp := starts c
  have Hpos : 0<c.half := by dsimp [Lip.half]; positivity
  have width : c.half≤p+q := by
    have le := Nat.mul_le_mul_right c.half (show 1≤2*(c.u+c.v)+1 by omega)
    change p+q=(2*(c.u+c.v)+1)*c.half+c.d at sp
    omega
  have small : c.h<k := by
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lt_of_le_of_lt width before)
  have div : 2*c.half∣2^k := by
    change 2*2^c.h∣2^k
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  obtain ⟨s,hs⟩ := div
  have compare : c.u+c.v<s := by
    by_contra! opp
    have m := Nat.mul_le_mul_right (2*c.half) opp
    have loc : c.start=(c.u+c.v)*(2*c.half)+c.half := by dsimp [Lip.start]; ring
    rw [hs,Nat.mul_comm (2*c.half) s] at before
    omega
  have bound := Nat.mul_le_mul_right (2*c.half) (show c.u+c.v+1 ≤ s by omega)
  rw [hs,Nat.mul_comm (2*c.half) s]
  have e : c.start+c.half=(c.u+c.v+1)*(2*c.half) := by dsimp [Lip.start]; ring
  rwa [e]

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
namespace SideEdgesFacts
end SideEdgesFacts
open SideEdgesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def Seed.translate (s : Seed) (p : Point) : Point :=
  (2*(s.r:ℤ)-1+p.1,s.y+p.2)

private theorem SideEdgesFacts.movingDiagonal {n : ℕ} {z w : ℤ} (np : 0<n) (odd : n%2=1)
    (lit : pascal (n/2) z≠0) (adj : w=z-1 ∨ w=z+1) :
    mkEdge ((n:ℤ),z) ((n:ℤ)+1,w)∈structureAt (n+1) := by
  have leaf := (columnLeaf_iff_bit (fun _ h => column_neighbors h) np z).mpr lit
  have inc := outgoing_column_added (n:=n) (z:=z) (y:=w) leaf (by simp [odd,adj])
  rw [structure_next np]; exact Finset.mem_union_right _ inc

theorem sideDiagonalPlaced (s : Seed) {a b : Point} (segment : sideDiagonal (2*s.H) a b) :
    ∃ n : ℕ, (n:ℤ)=(s.translate b).1 ∧
       mkEdge (s.translate a) (s.translate b)∈structureAt n := by
  obtain ⟨x,y⟩ := a
  obtain ⟨X,Y⟩ := b
  have Hpos : 0<s.H := by dsimp [Seed.H]; positivity
  have rpos : 0<s.r := by dsimp [Seed.r]; omega
  have q (n : ℕ) (nx : (n:ℤ)=2*s.r-1+x) (delta : X=x+1) (np : 0<n)
      (odd : n%2=1) (lit : pascal (n/2) (s.y+y)≠0) (vert : Y=y-1 ∨ Y=y+1) :
      ∃ n : ℕ, (n:ℤ)=(s.translate (X,Y)).1 ∧
        mkEdge (s.translate (x,y)) (s.translate (X,Y))∈structureAt n := by
    refine ⟨n+1,by dsimp [Seed.translate]; omega,?_⟩
    have edge := movingDiagonal (z:=s.y+y) (w:=s.y+Y) np odd lit (by omega)
    dsimp [Seed.translate]
    rwa [←nx,show 2*(s.r:ℤ)-1+X=(n:ℤ)+1 by omega]
  rcases segment with ⟨zero,low,high,odd,one,vert⟩|⟨low,high,next,ev,roof⟩
  · change x=0 at zero; change X=1 at one
    change 0<y at low; change y<2*(s.H:ℤ) at high; change y%2=1 at odd
    let n := 2*s.r-1
    apply q n (by dsimp [n]; omega) (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega) _ vert
    rw [show n/2=s.r-1 by dsimp [n]; omega]
    exact rearLives _ _ low high odd
  · change 1≤x at low; change x≤2*(s.H:ℤ) at high; change X=x+1 at next; change x%2=0 at ev
    let d := (x/2-1).toNat
    have de : (d:ℤ)=x/2-1 := Int.toNat_of_nonneg (by omega)
    have under : d<s.H := by omega
    let n := 2*(s.r+d)+1
    have nclock : (n:ℤ)=2*s.r-1+x := by dsimp [n]; omega
    have lr := lipRows s d under
    apply q n nclock next (by dsimp [n]; omega) (by dsimp [n]; omega)
    · rw [show n/2=s.r+d by dsimp [n]; omega]
      rcases roof with ⟨lo,hi⟩|⟨lo,hi⟩
      · change y=(x-1)/2 at lo
        rw [show s.y+y=s.y+d by omega]; exact lr.1
      · change y=2*(s.H:ℤ)-(x-1)/2 at lo
        rw [show s.y+y=s.y+2*s.H-d by omega]; exact lr.2
    · rcases roof with ⟨lo,top⟩|⟨lo,top⟩
      · change y=(x-1)/2 at lo; change Y=x/2 at top; omega
      · change y=2*(s.H:ℤ)-(x-1)/2 at lo; change Y=2*(s.H:ℤ)-x/2 at top; omega
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- A diagonal proposed later cannot cross an earlier segment, and the two
diagonals of a unit cell cannot be installed together. -/
theorem planarHistory (n : ℕ) (p q : Point) (diag : isDiag (mkEdge p q)=true) :
    ¬(mkEdge p q∈structureAt n ∧ oppDiag (mkEdge p q)∈structureAt n) := by
  let e := mkEdge p q
  let f := oppDiag e
  have turn : oppDiag f=e := by dsimp only [f,e]; rw [opp_mk,opp_mk]
  have second : isDiag f=true := opposite_is_diagonal diag
  change ¬(e∈structureAt n ∧ f∈structureAt n)
  induction n with
  | zero => simp [structureAt]
  | succ n ih =>
    by_cases base : n=0
    · subst n
      have seed : ∀ v∈initialCross, isDiag v=false := by decide +kernel
      intro both
      have h := seed e both.1
      exact Bool.noConfusion (diag.symm.trans h)
    have pp : 1≤n := by omega
    rw [structure_next pp]
    intro ⟨a,b⟩
    have clean {x : Edge} (new : x∈addedEdges (structureAt n)) :
        x∈freeCandidates (structureAt n) ∧ ¬(isDiag x=true ∧ oppDiag x∈freeCandidates (structureAt n)) :=
      Finset.mem_filter.mp new
    have older {x : Edge} (new : x∈freeCandidates (structureAt n)) :
        ¬(isDiag x=true ∧ oppDiag x∈structureAt n) :=
      (Finset.mem_filter.mp new).2.2
    rcases Finset.mem_union.mp a with old|new
    · rcases Finset.mem_union.mp b with prev|fresh
      · exact ih ⟨old,prev⟩
      · exact older (clean fresh).1 ⟨second,turn ▸ old⟩
    · rcases Finset.mem_union.mp b with prev|fresh
      · exact older (clean new).1 ⟨diag,prev⟩
      · exact (clean new).2 ⟨diag,(clean fresh).1⟩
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

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def beam (n : ℕ) : Point := (n,(n:ℤ)/2)

/-- The interface wire has its unique fresh predecessor at the preceding wire vertex. -/
theorem beamArrival (a : ℕ) (positive : 1≤a) :
    record (a+1) (beam (a+1)) (beam a) := by
  have list : neighbors (structureAt (a+1)) (beam (a+1))={beam a} := by
    simpa [beam] using tip_neighbors (peak_link (a+1) (by omega))
  have prev : beam a ∈neighbors (structureAt (a+1)) (beam (a+1)) := by
    simp [list]
  refine ⟨mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨_,prev⟩,?_,by simp [list]⟩,prev⟩
  intro old
  rw [Nat.add_sub_cancel] at old
  have lim := (vertex_bound old).1
  dsimp [beam] at lim;omega

/-- The two inner boundary rows, 2y−x=-1 and 2y−x=0, are already occupied at
their first possible tick. Delayed traffic can never create a fresh emitter there. -/
theorem seamDeadline {n : ℕ} {p : Point} (hot : p∈tips n) (oct : Oct p)
    (band : -1≤2*p.2-p.1 ∧ 2*p.2-p.1≤0) : p.1=(n:ℤ) := by
  obtain ⟨now,old,_⟩:=mem_freshLeaves.mp hot
  have bound := (vertex_bound now).1
  let a:=p.1.toNat-1
  have coords : p=beam (a+1) := by
    obtain ⟨y,xy⟩:=oct
    apply Prod.ext <;> dsimp [beam,a] <;>omega
  have pos : 1≤a := by obtain ⟨y,xy⟩:=oct;dsimp [a];omega
  have installed:=(mem_freshLeaves.mp (beamArrival a pos).1).1
  rw [←coords] at installed
  by_contra miss
  apply old (occupiedMono (by
    have X:=congrArg Prod.fst coords
    dsimp [beam] at X;omega) installed)

/-- The beam separates accepted edges for every clock. The unique candidate
between strict opposite sides is the other diagonal of an already determined wire link. -/
theorem noCrossBeam {t : ℕ} {p q : Point} (pos : 1≤q.1) (lower : p.2<p.1/2)
    (upper : q.1/2<q.2) (near : Adjacent p q) : mkEdge p q∉structureAt t := by
  intro present
  let a:=q.1.toNat
  have inc : p.1=q.1+1 ∧ p.2=q.2-1 ∧ p.1/2=q.2 ∧ q.1/2=p.2 := by
    dsimp [Adjacent] at near;omega
  have link : mkEdge (beam (a+1)) (beam a)∈structureAt (a+1) := by
    simpa [beam] using peak_link (a+1) (by omega)
  have across : oppDiag (mkEdge p q)=mkEdge (beam (a+1)) (beam a) := by
    rw [opp_mk]
    congr 1 <;> apply Prod.ext <;> dsimp [beam,a] <;> omega
  apply planarHistory (max t (a+1)) p q (by simp only [diag_mk,Bool.and_eq_true,bne_iff_ne];omega)
  exact ⟨histories (le_max_left ..) present,across ▸ histories (le_max_right ..) link⟩

end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/- The moving rays form a staircase of horizontal and northeast edges.
For the replay, the opposite diagonal of every watched interior edge
must also touch the interior, or belong to the finite initial region. -/
def northInside (p : Point) : Prop := 0<p.2 ∧ p.2<p.1/2
def northClosed (p : Point) : Prop := 0≤p.2 ∧ p.2≤p.1/2
def middleInside (p : Point) : Prop := p.1/2<p.2 ∧ p.2/2<p.1
def middleClosed (p : Point) : Prop := p.1/2≤p.2 ∧ p.2/2≤p.1
theorem northEdgesStay {p q : Point} {t : ℕ} (inner : northInside p)
    (near : Adjacent p q) (edge : mkEdge p q∈structureAt t) : northClosed q := by
  obtain ⟨pos,low⟩:=inner
  refine ⟨by dsimp [Adjacent] at near;omega,?_⟩
  by_contra! bad
  apply noCrossBeam (p:=p) (q:=q) (by dsimp [Adjacent] at near;omega) low bad near edge

end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room.Frozen.CensusBits

def bit (p : Prop) [Decidable p] : ZMod 2 := if p then 1 else 0

theorem single {α : Type} [DecidableEq α] (a : α) (P : α → Prop) [DecidablePred P] :
    bit ((({a}:Finset α).filter P).card=1) = bit (P a) := by
  by_cases ha : P a <;> simp [bit,Finset.filter_singleton,ha]

theorem two {α : Type} [DecidableEq α] (a b : α) (ab : a≠b)
    (P : α → Prop) [DecidablePred P] (J : Prop) [Decidable J] :
    bit (((({a,b}:Finset α).filter P) ∪ (if J then {b} else ∅)).card=1) =
      bit (P a) + (if J then 1 else bit (P b)) := by
  by_cases j : J <;> by_cases ha : P a <;> by_cases hb : P b <;>
    simp [bit,Finset.filter_insert,Finset.filter_singleton,j,ha,hb,ab,Ne.symm ab] <;> decide

theorem plain {α : Type} [DecidableEq α] (a b : α) (ab : a≠b)
    (P : α → Prop) [DecidablePred P] :
    bit ((({a,b}:Finset α).filter P).card=1)=bit (P a)+bit (P b) := by
  simpa using two a b ab P False
end ToothpickGrowth.Room.Frozen.CensusBits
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

def Seed.obTranslate (s : Seed) (p : Point) : Point :=
  (2*(s.U:ℤ)+s.V+s.H-1+p.1,(s.U:ℤ)+2*s.V+s.H-1+p.2)
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def height (n : ℕ) : ℤ := (n:ℤ)+(n:ℤ)/2
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace RoomAddressesFacts
end RoomAddressesFacts
open RoomAddressesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def Lip.toSeed {p q : ℕ} (c : Lip p q) : Seed := ⟨c.h,c.u,c.v,c.seed⟩

private theorem RoomAddressesFacts.seedStart {p q : ℕ} (c : Lip p q) : c.toSeed.r=c.start := by
  dsimp [Seed.r,Seed.U,Seed.V,Seed.H,Lip.toSeed,Lip.start,Lip.half]
  rw [pow_succ]; ring

private theorem RoomAddressesFacts.seedAxis {p q : ℕ} (c : Lip p q) : c.toSeed.translate (0,0)=c.axisBase := by
  simp only [Seed.translate,seedStart,Prod.mk_zero_zero,Int.add_zero,Lip.axisBase]
  dsimp [Seed.y,Seed.U,Seed.V,Seed.H,Lip.toSeed,Lip.half]
  push_cast; rw [pow_succ]; congr 1 <;> ring
def Seed.swap (s : Seed) : Seed := ⟨s.h,s.v,s.u,cellSwap _ _ ▸ s.alive⟩

private theorem RoomAddressesFacts.swapClock (s : Seed) : s.swap.r=s.r := by
  change s.V+s.U+s.H=s.U+s.V+s.H; omega

private theorem RoomAddressesFacts.swapAxis (s : Seed) (w : Point) :
    s.swap.translate (w.1,2*s.H-w.2)=flipY (s.translate w) := by
  simp only [Seed.translate,swapClock,flipY]
  change (_,((s.V:ℤ)-s.U-s.H)+(2*s.H-w.2))=(_, -(((s.U:ℤ)-s.V-s.H)+w.2))
  congr 1 <;> ring
def InSide (k : ℕ) (z : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ w, sideInside (2*s.H) w ∧ s.translate w=z
private theorem RoomAddressesFacts.mirrorSide {k : ℕ} {z : Point} (hit : InSide k z) : InSide k (flipY z) := by
  obtain ⟨s,size,ends,w,inside,rfl⟩ := hit
  refine ⟨s.swap,size,by rwa [swapClock],(w.1,2*s.H-w.2),?_,swapAxis s w⟩
  change sideInside (2*(s.H:ℤ)) (w.1,2*s.H-w.2)
  dsimp [sideInside] at inside ⊢; omega
private theorem RoomAddressesFacts.axisPositive {k r : ℕ} {z : ℤ} (rp : 0<r) (early : r<2^k)
    (lit : pascal r z≠0) (prior : pascal (r-1) (z-1)≠0) :
    z=r ∨ InSide k (2*(r:ℤ),z+1) := by
  rcases address rp lit prior with wing|⟨p,q,t,y,⟨c⟩⟩
  · exact Or.inl wing
  right
  have d := c.inner
  change 0<c.d ∧ c.d<c.half at d
  have finish := finishesBy c (t ▸ early)
  have front := axialSource c
  have base := seedAxis c
  have xx := congrArg Prod.fst front
  have yy := congrArg Prod.snd front
  have bx := congrArg Prod.fst base
  have byy := congrArg Prod.snd base
  dsimp only [Seed.translate,Int.add_zero] at bx byy
  dsimp only at xx yy
  refine ⟨c.toSeed,by change 2≤c.half; omega,by rw [seedStart]; exact finish,
    (2*(c.d:ℤ)+1,(c.d:ℤ)+1),?_,?_⟩
  · change sideInside (2*(c.half:ℤ)) _; dsimp [sideInside]; omega
  · dsimp [Seed.translate]; apply Prod.ext <;> dsimp <;> omega
private theorem RoomAddressesFacts.pascalReflect (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

theorem axialDepartureRoom {a k : ℕ} {z : ℤ} {w : Point} (early : (a+1)/2<2^k)
    (oct : Oct w) (lag : w.1+w.2<height (a+2)) (jet : columnJet a z w) : InSide k w := by
  obtain ⟨odd,lit,b,unit,prior,rfl⟩ := jet
  let r := (a+1)/2
  have half : a/2=r-1 := by dsimp [r]; omega
  have rp : 0<r := by dsimp [r]; omega
  have clock : (a:ℤ)+1=2*(r:ℤ) := by dsimp [r]; omega
  rw [half] at prior
  change pascal r z≠0 at lit
  rcases unit with rfl|rfl
  · have h := axisPositive (k:=k) (z:= -z) rp early (by rwa [pascalReflect]) (by
      rwa [show -z-1= -(z- -1) by ring,pascalReflect])
    rcases h with wing|inside
    · dsimp [Oct] at oct; omega
    · have m := mirrorSide inside
      convert m using 1 <;> dsimp [flipY] <;> congr 1 <;> omega
  · rcases axisPositive rp early lit prior with wing|inside
    · dsimp [height] at lag; omega
    · rwa [clock]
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

theorem allDynamic (h : ℕ) (c : ℤ) (t : ℕ) {e} (he : e∈(run (oneSide h c) t).edges)
    (notWall : e∉(oneSide h c).walls) : siteBound t e.1 ∧ siteBound t e.2 := by
  induction t with
  | zero => exact False.elim (notWall he)
  | succ t ih =>
    rcases Finset.mem_union.mp he with old|new
    · obtain ⟨a,b⟩:=ih old; exact ⟨monotoneBound a,monotoneBound b⟩
    · obtain ⟨a,b,_⟩:=currentEdges (allTips h c t) new; exact ⟨a,b⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace AxialColorsFacts
end AxialColorsFacts
open AxialColorsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def color (t : ℕ) (p : Point) : Prop :=
  (p.1+p.2)%2=(((t:ℤ)/2)+1)%2

theorem bothVertices {F : Finset Edge} {p q} (he : mkEdge p q∈F) :
    p∈vertices F ∧ q∈vertices F := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨_,he,?_⟩ <;>
    rcases mk_cases p q with eq|eq <;> simp [eq]

theorem wallsRemain (s : Script) (t : ℕ) : s.walls⊆(run s t).edges := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans Finset.subset_union_left

theorem liveOld {s : Script} (empty : s.seeds=∅) {t : ℕ} {p u}
    (hl : (p,u)∈(run s t).live) : p∈vertices (run s t).edges := by
  cases t with
  | zero => simp [run,initial,empty] at hl
  | succ t =>
    obtain ⟨_,_,_,nbr⟩:=memArrivals.mp hl
    apply (vertex_iff _ _).mpr
    obtain ⟨ed,he,ep⟩:=(neighbor_iff _ _ _).mp nbr
    exact ⟨u,(neighbor_iff _ _ _).mpr ⟨ed,Finset.mem_union_right _ he,ep⟩⟩

theorem jetSource {h t : ℕ} (start : 4≤t) (end_ : t≤2*h) :
    ((t:ℤ)-1,(t:ℤ)/2-1)∈vertices (oneSide h c).walls := by
  have he : mkEdge (sideLip h false (t-2)) (sideLip h false ((t-2)+1))∈oneRoof h :=
    Finset.mem_image.mpr ⟨t-2,Finset.mem_range.mpr (by omega),rfl⟩
  have ev:= (bothVertices (F:=(oneSide h c).walls) (Finset.mem_union_right _ he)).1
  have hp : sideLip h false (t-2)=((t:ℤ)-1,(t:ℤ)/2-1) := by
    apply Prod.ext <;> dsimp [sideLip] <;> omega
  rwa [hp] at ev

private theorem AxialColorsFacts.colorStep {t : ℕ} {p b : Point} (old : color t p)
    (hd : heading (t+1) b.1 b.2) : color (t+1) (p+b) := by
  rcases p with ⟨x,y⟩; rcases b with ⟨a,c⟩
  unfold color at *; unfold heading at hd
  dsimp at hd old ⊢
  split at hd <;> omega

/-- Every raw edge has a physically occupied launching point of the preceding
color. The arrival has the new color and a unit cardinal/diagonal heading. -/
theorem offerOrigin {h : ℕ} {c : ℤ} {t : ℕ}
    (colors : ∀ p u, (p,u)∈(run (oneSide h c) t).live → color t p)
    {e} (he : e∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    ∃ p q, e=mkEdge p q ∧ p∈vertices (run (oneSide h c) t).edges ∧
      (p.2≤(t:ℤ)-2 ∧ p.1+p.2≤(t:ℤ)+((t:ℤ)+1)/2-1) ∧
      color t p ∧ color (t+1) q ∧ heading (t+1) (q.1-p.1) (q.2-p.2) := by
  rcases Finset.mem_union.mp he with seed|jet
  · obtain ⟨⟨p,u⟩,mem,branch⟩:=Finset.mem_biUnion.mp seed
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp branch
    have old:=colors _ _ mem
    have dir:=(allTips h c t _ _ mem).2
    have next := nextDirection dir (List.mem_toFinset.mp hb)
    exact ⟨p,p+b,rfl,liveOld (s:=oneSide h c) rfl mem,(allTips h c t _ _ mem).1.2,old,colorStep old next,by simpa using next⟩
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet
    split at jet
    · rename_i ok
      simp only [Finset.mem_singleton] at jet
      refine ⟨_,_,jet,?_,?_,?_,?_,?_⟩
      · have hv := (vertex_iff _ _).mp (jetSource (c:=c) ok.1 ok.2.1)
        obtain ⟨z,hit⟩:=hv
        obtain ⟨ed,mem,ep⟩:=(neighbor_iff _ _ _).mp hit
        exact (vertex_iff _ _).mpr ⟨z,(neighbor_iff _ _ _).mpr ⟨ed,wallsRemain _ _ mem,ep⟩⟩
      · dsimp; omega
      · simp [color]; omega
      · simp [color]; omega
      · simp [heading,ok.2.2.1]
    · simp at jet

theorem liveColor (h : ℕ) (c : ℤ) (t : ℕ) :
    ∀ p u, (p,u)∈(run (oneSide h c) t).live → color t p := by
  induction t with
  | zero => simp [run,initial,oneSide]
  | succ t ih =>
    intro p u rec
    obtain ⟨absent,_,_,nbr⟩:=memArrivals.mp rec
    obtain ⟨e,mem,ep⟩:=(neighbor_iff _ _ _).mp nbr
    obtain ⟨hf,_⟩:=Finset.mem_filter.mp mem
    obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
    obtain ⟨v,w,rfl,old,_,_,new,_⟩:=offerOrigin ih raw
    have ends : v=p ∨ w=p := by
      rcases mk_cases v w with eq|eq <;> rw [eq] at ep <;> dsimp at ep <;> tauto
    rcases ends with same|same
    · exact False.elim (absent (same ▸ old))
    · exact same ▸ new

theorem noCross {h c t e} (dia : isDiag e=true)
    (raw : e∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    oppDiag e∉offers (oneSide h c) (t+1) (run (oneSide h c) t) := by
  intro other
  obtain ⟨p,q,eq,_,_,cp,_,dir⟩:=offerOrigin (liveColor h c t) raw
  obtain ⟨a,b,eq',_,_,ca,_,_⟩:=offerOrigin (liveColor h c t) other
  subst e
  rw [diag_mk] at dia
  rw [opp_mk] at eq'
  rcases in_mk_edge eq' with ⟨ha,_⟩|⟨_,ha⟩ <;> subst a <;>
    unfold color at cp ca <;> unfold heading at dir <;> simp at dia <;> dsimp at ca <;> omega

theorem accepted_eq_free (h : ℕ) (c : ℤ) (t : ℕ) :
    accepted (oneSide h c) (t+1) (run (oneSide h c) t)=free (oneSide h c) (t+1) (run (oneSide h c) t) := by
  ext e
  simp only [accepted,Finset.mem_filter,and_iff_left_iff_imp]
  intro mem bad
  exact noCross bad.1 (Finset.mem_filter.mp mem).1 (Finset.mem_filter.mp bad.2).1

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthGasketFacts
end NorthGasketFacts
open NorthGasketFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def onLip (p : Point) : Prop := p.2=(p.1-1)/2

private theorem NorthGasketFacts.unordered {P : Point → Point → Prop} (symm : ∀ p q, P p q → P q p)
    (p q : Point) (h : P p q) : P (mkEdge p q).1 (mkEdge p q).2 := by
  rcases mk_cases p q with eq|eq <;> rw [eq]
  · exact h
  · exact symm p q h

private theorem NorthGasketFacts.wallShape {h : ℕ} {c : ℤ} {e} (wall : e∈(oneSide h c).walls) :
    (e.1.1≤1 ∧ e.2.1≤1) ∨ (onLip e.1 ∧ onLip e.2) := by
  rcases Finset.mem_union.mp wall with back|roof
  · left
    obtain ⟨i,_,mem⟩:=Finset.mem_biUnion.mp back
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;>
      apply unordered (P:=fun p q => p.1≤1 ∧ q.1≤1) (fun _ _ h => h.symm) <;> norm_num
  · right
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp roof
    apply unordered (P:=fun p q => onLip p ∧ onLip q) (fun _ _ h => h.symm)
    simp [onLip,sideLip]

theorem oldSegment {h t : ℕ} {c : ℤ} {p q : Point} (old : mkEdge p q∈(run (oneSide h c) t).edges) :
    (p.1≤1 ∧ q.1≤1) ∨ (onLip p ∧ onLip q) ∨ (siteBound t p ∧ siteBound t q) := by
  by_cases wall : mkEdge p q∈(oneSide h c).walls
  · have w:=wallShape wall
    rcases mk_cases p q with eq|eq <;> rw [eq] at w <;> dsimp at w <;> tauto
  · have w:=allDynamic h c t old wall
    rcases mk_cases p q with eq|eq <;> rw [eq] at w <;> dsimp at w <;> tauto

theorem topVacant {h t : ℕ} {c : ℤ} {p : Point} (tall : (t:ℤ)-2<p.2) (east : 1<p.1) (roof : (p.1-1)/2<p.2) :
    p∉vertices (run (oneSide h c) t).edges := by
  intro old
  obtain ⟨u,hn⟩:=(vertex_iff _ _).mp old
  obtain ⟨e,he,ends⟩:=(neighbor_iff _ _ _).mp hn
  by_cases wall : e∈(oneSide h c).walls
  · have w:=wallShape wall
    unfold onLip at w
    rcases ends with ⟨hp,_⟩|⟨_,hp⟩ <;> rw [hp] at w <;> omega
  · have w:=allDynamic h c t he wall
    unfold siteBound at w
    rcases ends with ⟨hp,_⟩|⟨_,hp⟩ <;> rw [hp] at w <;> omega

/-- On the new north row, neither a historical edge nor a crossing diagonal
can suppress an offer away from the straight back. -/
theorem northAccepted {h t : ℕ} {c : ℤ} (age : 4≤t) {p q : Point} (prev : p.2=(t:ℤ)-2)
    (next : q.2=(t:ℤ)-1) (right : 1<q.1) (past : p.1≤(t:ℤ)+1) (width : q.1≤(t:ℤ)+1) :
    mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) ↔
    mkEdge p q∈offers (oneSide h c) (t+1) (run (oneSide h c) t) := by
  rw [accepted_eq_free]
  have fresh : mkEdge p q∉(run (oneSide h c) t).edges := by
    intro he
    have alt:=oldSegment he
    unfold onLip siteBound at alt; omega
  have clear : oppDiag (mkEdge p q)∉(run (oneSide h c) t).edges := by
    rw [opp_mk]
    intro he
    have alt:=oldSegment he
    unfold onLip siteBound at alt; dsimp at alt; omega
  constructor
  · exact fun he => (Finset.mem_filter.mp he).1
  · exact fun raw => Finset.mem_filter.mpr ⟨raw,rfl,fresh,fun hx => clear hx.2⟩

/-- The incoming endpoint of a north/sum extremizer sits on or below
both supporting lines from the preceding tick. -/
theorem oldEnd {h t : ℕ} {c : ℤ} {p u : Point} (hl : (p,u)∈(run (oneSide h c) (t+1)).live) :
    u.2≤(t:ℤ)-2 ∧ u.1+u.2≤(t:ℤ)+((t:ℤ)+1)/2-1 := by
  obtain ⟨absent,_,_,nbr⟩:=memArrivals.mp hl
  obtain ⟨e,mem,ends⟩:=(neighbor_iff _ _ _).mp nbr
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp mem
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  obtain ⟨v,w,rfl,old,bound,_,_,_⟩:=offerOrigin (liveColor h c t) raw
  have choice : (v=p ∧ w=u) ∨ (v=u ∧ w=p) := by
    rcases mk_cases v w with eq|eq <;> rw [eq] at ends <;> dsimp at ends <;> tauto
  rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (absent old)
  · exact bound

theorem topDirection {h t : ℕ} {c : ℤ} {p u : Point} (hl : (p,u)∈(run (oneSide h c) t).live)
    (top : p.2=(t:ℤ)-2) : p.2-u.2=1 := by
  cases t with
  | zero => simp [run,initial,oneSide] at hl
  | succ t =>
    have prior:=(oldEnd hl).1
    have hd:=(allTips h c (t+1) _ _ hl).2
    unfold heading at hd; omega

def northSteps (t : ℕ) : Finset Point :=
  if t%2=0 then {(1,1),(-1,1)} else {(0,1)}

theorem northTurns {h t : ℕ} {c : ℤ} {p u : Point} (hl : (p,u)∈(run (oneSide h c) t).live)
    (top : p.2=(t:ℤ)-2) {b : Point} (vertical : b.2=1) :
    b∈branchDirs (p.1-u.1,p.2-u.2) ↔ b∈northSteps t := by
  have vert := topDirection hl top
  have dir := (allTips h c t p u hl).2
  unfold heading at dir
  rcases b with ⟨a,z⟩; change z=1 at vertical; subst z
  by_cases ev : t%2=0
  · have xx : p.1-u.1=0 := by rw [if_pos ev] at dir; omega
    simp [branchDirs,vert,xx,northSteps,ev]
  · have xx : p.1-u.1≠0 := by rw [if_neg ev] at dir; omega
    simp [branchDirs,vert,xx,northSteps,ev]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthWaveFacts
end NorthWaveFacts
open NorthWaveFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def points (z : State) : Finset Point := z.live.image Prod.fst

theorem point_mem {z : State} {p : Point} : p∈points z ↔ ∃u,(p,u)∈z.live := by
  simp only [points,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hit,rfl⟩; exact ⟨b,hit⟩
  · rintro ⟨u,hit⟩; exact ⟨(p,u),hit,rfl⟩

private theorem NorthWaveFacts.canonicalBatch {h t : ℕ} {c : ℤ} {e}
    (mem : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge e.1 e.2=e := by
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp mem
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  obtain ⟨p,q,rfl,_⟩:=offerOrigin (liveColor h c t) raw
  exact canon_mk _ _

private theorem NorthWaveFacts.jetBelow {h t : ℕ} {c : ℤ} {u q : Point} (age : 4≤t) (high : q.2=(t:ℤ)-1) :
    mkEdge u q∉oneJet h (t+1) c := by
  intro hit
  unfold oneJet at hit
  split at hit
  · obtain eq:=Finset.mem_singleton.mp hit
    rcases in_mk_edge eq with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] at high <;> dsimp at high <;> omega
  · simp at hit

theorem northNeighbor {h t : ℕ} {c : ℤ} (age : 4≤t) {q u : Point}
    (high : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1) :
    u∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q ↔
    u∈points (run (oneSide h c) t) ∧ q-u∈northSteps t := by
  rw [neighbor_mk (fun _ he => canonicalBatch he),mk_swap u q]
  constructor
  · intro hit
    obtain ⟨hf,_⟩:=Finset.mem_filter.mp hit
    obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
    rcases Finset.mem_union.mp raw with base|jet
    · obtain ⟨⟨v,w⟩,hl,branch⟩:=Finset.mem_biUnion.mp base
      obtain ⟨b,hb,eq⟩:=Finset.mem_image.mp branch
      obtain ⟨bound,old⟩:=allTips h c t v w hl
      have dh:=nextDirection old (List.mem_toFinset.mp hb)
      rcases in_mk_edge eq with ⟨rfl,hq⟩|⟨rfl,_⟩
      · have yh:=congrArg Prod.snd hq
        change v.2+b.2=q.2 at yh
        have top : v.2=(t:ℤ)-2 := by unfold heading at dh; unfold siteBound at bound; omega
        have vert : b.2=1 := by omega
        have turn:=(northTurns hl top vert).mp (List.mem_toFinset.mp hb)
        have pd : q-v=b := by change v+b=q at hq; rw [←hq]; abel
        exact ⟨point_mem.mpr ⟨w,hl⟩,pd ▸ turn⟩
      · change v.2=(t:ℤ)-1 at high
        unfold siteBound at bound; omega
    · exact False.elim (jetBelow age high jet)
  · rintro ⟨hu,hstep⟩
    obtain ⟨w,hl⟩:=point_mem.mp hu
    have vy : (q-u).2=1 := by
      unfold northSteps at hstep
      split at hstep <;> simp at hstep
      · rcases hstep with h'|h' <;> rw [h']
      · rw [hstep]
    have top : u.2=(t:ℤ)-2 := by change q.2-u.2=1 at vy; omega
    have br:=(northTurns hl top vy).mpr hstep
    have ux:=(allTips _ _ _ _ _ hl).1.1
    apply (northAccepted age top high right (by omega) width).mpr
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨(u,w),hl,Finset.mem_image.mpr ⟨q-u,List.mem_toFinset.mpr br,?_⟩⟩
    change mkEdge u (u+(q-u))=_
    have eq : u+(q-u)=q := by abel
    rw [eq]

def northParents (z : State) (t : ℕ) (q : Point) : Finset Point :=
  ((northSteps t).image fun d => q-d).filter fun p => p∈points z

theorem northStar {h t : ℕ} {c : ℤ} (age : 4≤t) {q : Point}
    (high : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1) :
    neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q=
    northParents (run (oneSide h c) t) t q := by
  ext p
  rw [northNeighbor age high right width]
  simp only [northParents,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hp,step⟩; exact ⟨⟨q-p,step,by abel⟩,hp⟩
  · rintro ⟨⟨b,mem,rfl⟩,hp⟩; exact ⟨hp,by simpa using mem⟩

theorem northCensus {h t : ℕ} {c : ℤ} (age : 4≤t) {q : Point}
    (high : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1)
    (cap : q.1+q.2<c) :
    q∈points (run (oneSide h c) (t+1)) ↔
    (northParents (run (oneSide h c) t) t q).card=1 := by
  rw [point_mem,←northStar age high right width]
  have absent := @topVacant h t c q (by omega) right (by omega)
  constructor
  · rintro ⟨u,hl⟩; exact (memArrivals.mp hl).2.2.1
  · intro one
    obtain ⟨u,hu⟩:=Finset.card_pos.mp (by omega : 0<(neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q).card)
    exact ⟨u,memArrivals.mpr ⟨absent,by simpa [oneSide,insideCap] using cap,one,hu⟩⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem quietBeforeFour (h : ℕ) (c : ℤ) (t : ℕ) (early : t<4) :
    (run (oneSide h c) t).edges=(oneSide h c).walls ∧ (run (oneSide h c) t).live=∅ := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨edges,live⟩:=ih (by omega)
    have noJet : oneJet h (t+1) c=∅ := by
      unfold oneJet; rw [if_neg (by omega)]
    have none : accepted (oneSide h c) (t+1) (run (oneSide h c) t)=∅ := by
      simp only [accepted,free,offers,live,Finset.biUnion_empty,Finset.empty_union]
      change (((oneJet h (t+1) c).filter _).filter _)=∅
      simp [noJet]
    change (run (oneSide h c) t).edges∪_= _ ∧ arrivals _ _ _=∅
    rw [none]
    simp [edges,arrivals,vertices]

theorem firstEdges (h : ℕ) (c : ℤ) (size : 2≤h) (cap : 5<c) :
    accepted (oneSide h c) 4 (run (oneSide h c) 3) = {mkEdge (3,1) (3,2)} := by
  have l0:=(quietBeforeFour h c 3 (by decide)).2
  have jet : oneJet h 4 c={mkEdge (3,1) (3,2)} := by
    unfold oneJet
    rw [if_pos (by norm_num; omega)]
    decide
  have none := @topVacant h 3 c (3,2) (by decide) (by decide) (by decide)
  have fresh : mkEdge (3,1) (3,2)∉(run (oneSide h c) 3).edges :=
    fun he => none (bothVertices he).2
  rw [accepted_eq_free h c 3]
  unfold free offers
  rw [l0,Finset.biUnion_empty,Finset.empty_union]
  change (oneJet h 4 c).filter _=_
  rw [jet]
  apply Finset.filter_true_of_mem
  intro e eq
  obtain rfl:=Finset.mem_singleton.mp eq
  exact ⟨rfl,fresh,fun bad => (by decide : isDiag (mkEdge (3,1) (3,2))≠true) bad.1⟩

theorem firstLive (h : ℕ) (c : ℤ) (size : 2≤h) (cap : 5<c) :
    (run (oneSide h c) 4).live={((3,2),(3,1))} := by
  change arrivals _ _ _=_
  rw [firstEdges h c size cap]
  let S:=(run (oneSide h c) 3).edges
  have nv : (3,2)∉vertices S := @topVacant h 3 c (3,2) (by decide) (by decide) (by decide)
  have sv : (3,1)∈vertices S := by
    have h0:=(quietBeforeFour h c 3 (by decide)).1
    dsimp [S]; rw [h0]
    convert jetSource (h:=h) (t:=4) (c:=c) (by decide) (by omega) using 1 <;> norm_num
  have loc : vertices {mkEdge (3,1) (3,2)}={(3,1),(3,2)} := by decide
  have nbr : neighbors {mkEdge (3,1) (3,2)} (3,2)={(3,1)} := by decide
  have yes : (oneSide h c).allowed (3,2)=true := by simp [oneSide,insideCap]; omega
  ext r
  rcases r with ⟨p,u⟩
  change (p,u)∈arrivals _ S _ ↔ _
  rw [memArrivals,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨fresh,_,_,hn⟩
    have atSite:=(vertex_iff _ _).mpr ⟨u,hn⟩
    rw [loc,Finset.mem_insert,Finset.mem_singleton] at atSite
    rcases atSite with rfl|rfl
    · contradiction
    · rw [nbr,Finset.mem_singleton] at hn
      exact ⟨rfl,hn⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨nv,yes,by rw [nbr]; simp,by rw [nbr]; simp⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Axial
namespace AxialRetirementFacts
end AxialRetirementFacts
open AxialRetirementFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- North-moving leading tips at even ticks 4+2h, before the horizontal
mirror is met; the constant absorbing column is x=1. -/
def north : ℕ → ℤ → ZMod 2
  | 0,x => if x=3 then 1 else 0
  | h+1,x => if 1<x then north h (x-1)+north h (x+1) else 0

private theorem AxialRetirementFacts.reflectPascal (b : ℕ) (z : ℤ) : pascal b (-z)=pascal b z := by
  induction b generalizing z with
  | zero => change (if -z=0 then 1 else 0)=(if z=0 then 1 else 0); simp
  | succ b ih =>
    change pascal b (-z-1)+pascal b (-z+1)=pascal b (z-1)+pascal b (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

private theorem AxialRetirementFacts.centralZero (s : ℕ) : pascal (s+1) 0=0 := by
  change pascal s (-1)+pascal s 1=0
  rw [reflectPascal,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem northFormula (h : ℕ) (x : ℤ) :
    north h x=if 1<x then pascal (h+2) (x-1) else 0 := by
  induction h generalizing x with
  | zero =>
    have pp := power_step pascal (fun _ _ => rfl) 1 0 (x-1)
    change pascal 2 (x-1)=(if x-1-2=0 then 1 else 0)+(if x-1+2=0 then 1 else 0) at pp
    change (if x=3 then 1 else 0)=if 1<x then pascal 2 (x-1) else 0
    rw [pp]
    split_ifs <;> first | decide | omega
  | succ h ih =>
    change (if 1<x then north h (x-1)+north h (x+1) else 0)=_
    by_cases inside : 1<x
    · rw [if_pos inside,if_pos inside,ih,ih,if_pos (by omega : 1<x+1)]
      have next : h+1+2=(h+2)+1 := by omega
      rw [next]
      change _=pascal (h+2) (x-1-1)+pascal (h+2) (x-1+1)
      rw [show x-1+1=x+1-1 by ring]
      by_cases left : 1<x-1
      · rw [if_pos left]
      · rw [if_neg left,show x-1-1=0 by omega,centralZero (h+1)]
    · rw [if_neg inside,if_neg inside]
end ToothpickGrowth.Room.Axial
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthPascalFacts
end NorthPascalFacts
open NorthPascalFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem NorthPascalFacts.bitCongr {p q : Prop} [Decidable p] [Decidable q] (eq : p↔q) :
    CensusBits.bit p=CensusBits.bit q := by
  by_cases hp : p
  · simp [CensusBits.bit,hp,eq.mp hp]
  · simp [CensusBits.bit,hp,mt eq.mpr hp]

def northSite (t : ℕ) (x : ℤ) : Point := (x,(t:ℤ)-2)
def northBit (h : ℕ) (c : ℤ) (t : ℕ) (x : ℤ) : ZMod 2 :=
  if northSite t x∈points (run (oneSide h c) t) then 1 else 0

theorem oddArrival {h t : ℕ} {c x : ℤ} (age : 4≤t) (ev : t%2=0)
    (right : 1<x) (width : x≤(t:ℤ)+1) (cap : x+(t:ℤ)-1<c) :
    northBit h c (t+1) x=northBit h c t (x-1)+northBit h c t (x+1) := by
  let z:=run (oneSide h c) t
  let q:=northSite (t+1) x
  let a:=northSite t (x-1)
  let b:=northSite t (x+1)
  have ab : a≠b := by intro same; have h':=congrArg Prod.fst same; dsimp [a,b,northSite] at h'; omega
  have ca : q-(1,1)=a := by apply Prod.ext <;> dsimp [q,a,northSite] <;> omega
  have cb : q-(-1,1)=b := by apply Prod.ext <;> dsimp [q,b,northSite] <;> omega
  have census:=@northCensus h t c age q (by dsimp [q,northSite]; omega) right width (by dsimp [q,northSite]; omega)
  have shape : northParents z t q=({a,b}:Finset Point).filter (·∈points z) := by
    simp [northParents,northSteps,ev,ca,cb]
  change q∈points _ ↔ (northParents z t q).card=1 at census
  rw [shape] at census
  change CensusBits.bit (q∈points (run (oneSide h c) (t+1))) = CensusBits.bit (a∈points z) + CensusBits.bit (b∈points z)
  calc
    _ = CensusBits.bit ((({a,b}:Finset Point).filter (·∈points z)).card=1) := by
      exact bitCongr census
    _ = _ := CensusBits.plain a b ab _

theorem evenArrival {h t : ℕ} {c x : ℤ} (age : 4≤t) (ev : t%2≠0)
    (right : 1<x) (width : x≤(t:ℤ)+1) (cap : x+(t:ℤ)-1<c) :
    northBit h c (t+1) x=northBit h c t x := by
  let z:=run (oneSide h c) t
  let q:=northSite (t+1) x
  let a:=northSite t x
  have ca : q-(0,1)=a := by apply Prod.ext <;> dsimp [q,a,northSite] <;> omega
  have census:=@northCensus h t c age q (by dsimp [q,northSite]; omega) right width (by dsimp [q,northSite]; omega)
  have shape : northParents z t q=({a}:Finset Point).filter (·∈points z) := by
    simp [northParents,northSteps,ev,ca]
  change q∈points _ ↔ (northParents z t q).card=1 at census
  rw [shape] at census
  change CensusBits.bit (q∈points (run (oneSide h c) (t+1))) = CensusBits.bit (a∈points z)
  calc
    _ = CensusBits.bit ((({a}:Finset Point).filter (·∈points z)).card=1) := by
      exact bitCongr census
    _ = _ := CensusBits.single a _

theorem rearEven {h n : ℕ} {c : ℤ} (small : n<h) :
    (1,2*(n:ℤ)+2)∈vertices (oneSide h c).walls := by
  have e : mkEdge (0,2*(n:ℤ)+1) (1,2*(n:ℤ)+1+1)∈axialRear h :=
    Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr small,by simp⟩
  have atWall:= (bothVertices (F:=(oneSide h c).walls) (Finset.mem_union_left _ e)).2
  convert atWall using 1 <;> apply Prod.ext <;> dsimp <;> omega

theorem oldWallQuiet {h t : ℕ} {c : ℤ} {p : Point} (mem : p∈vertices (oneSide h c).walls) :
    p∉points (run (oneSide h c) t) := by
  intro active
  obtain ⟨u,hl⟩:=point_mem.mp active
  cases t with
  | zero => simp [run,initial,oneSide] at hl
  | succ t =>
    apply (memArrivals.mp hl).1
    obtain ⟨e,wall,hp⟩:=Finset.mem_biUnion.mp mem
    exact Finset.mem_biUnion.mpr ⟨e,wallsRemain _ t wall,hp⟩

private theorem NorthPascalFacts.farNorth {n : ℕ} {x : ℤ} (far : (n:ℤ)+3<x) : Axial.north n x=0 := by
  induction n generalizing x with
  | zero => simp [Axial.north,show x≠3 by omega]
  | succ n ih =>
    have lo : 1<x:=by omega
    simp [Axial.north,lo,ih (x:=x-1) (by omega),ih (x:=x+1) (by omega)]

theorem northPascal {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c) :
    northBit h c (4+2*n) x=Axial.north n x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,northBit,points,firstLive h c size start]
    simp [northSite,Axial.north]
  | succ n ih =>
    let t:=4+2*n
    have te : t%2=0 := by dsimp [t]; omega
    have age : 4≤t := by dsimp [t]; omega
    have ttl : 4+2*(n+1)=t+2 := by dsimp [t]; omega
    by_cases width : x≤(t:ℤ)+1
    · rw [ttl,evenArrival (t:=t+1) (by omega) (by omega) right (by omega) (by dsimp [t]; omega),
          oddArrival age te right width (by dsimp [t]; omega)]
      have xr : northBit h c t (x+1)=Axial.north n (x+1) :=
        ih (by omega) (x+1) (by omega) (by omega)
      have xl : northBit h c t (x-1)=Axial.north n (x-1) := by
        by_cases lo : 1<x-1
        · exact ih (by omega) (x-1) lo (by omega)
        · have x2 : x=2 := by omega
          subst x
          have hp : northSite t (2-1)=(1,2*(n:ℤ)+2) := by apply Prod.ext <;> dsimp [northSite,t] <;> omega
          have no := @oldWallQuiet h t c (1,2*(n:ℤ)+2) (rearEven (by omega))
          have az : Axial.north n 1=0 := by cases n <;> simp [Axial.north]
          change (if northSite t (2-1)∈_ then (1:ZMod 2) else 0)=Axial.north n (2-1)
          rw [hp,if_neg no]
          exact az.symm
      rw [xl,xr,Axial.north,if_pos right]
    · have absent : northSite (4+2*(n+1)) x∉points (run (oneSide h c) (4+2*(n+1))) := by
        intro hit
        obtain ⟨u,hu⟩:=point_mem.mp hit
        have bound:=(allTips _ _ _ _ _ hu).1.1
        dsimp [northSite,t] at bound width
        omega
      rw [farNorth (by dsimp [t] at width; omega)]
      simp [northBit,absent]

theorem northSigned {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c) :
    northBit h c (4+2*n) x=pascal (n+2) (x-1) := by
  rw [northPascal size start n stop x right cap,Axial.northFormula,if_pos right]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem northEvenRecord {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c)
    (on : pascal (n+2) (x-1)≠0) :
    ((x,2+2*(n:ℤ)),(x,1+2*(n:ℤ)))∈(run (oneSide h c) (4+2*n)).live := by
  let t:=4+2*n
  let p:=northSite t x
  have nz:= (northSigned size start n stop x right cap).trans_ne on
  have active : p∈points (run (oneSide h c) t) := by
    by_contra absent
    exact nz (if_neg absent)
  obtain ⟨u,hl⟩:=point_mem.mp active
  have hy:=topDirection hl (show p.2=(t:ℤ)-2 by rfl)
  have hd:=(allTips h c t p u hl).2
  have ev : t%2=0 := by dsimp [t]; omega
  rw [heading,if_pos ev] at hd
  have ue : u=(x,1+2*(n:ℤ)) := by
    apply Prod.ext <;> dsimp [p,northSite,t] at hy hd ⊢ <;> omega
  have pe : p=(x,2+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  simpa only [ue,pe] using hl

theorem offeredTurn {s : Script} {t : ℕ} {z : State} {p u b : Point}
    (hl : (p,u)∈z.live) (turn : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    mkEdge p (p+b)∈offers s t z := by
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨(p,u),hl,Finset.mem_image.mpr ⟨b,List.mem_toFinset.mpr turn,rfl⟩⟩

theorem northSourceClear {h t : ℕ} {c : ℤ} (age : 4≤t) {p q : Point}
    (prev : p.2=(t:ℤ)-2) (next : q.2=(t:ℤ)-1) (right : 1<p.1)
    (past : p.1≤(t:ℤ)+1) (width : q.1≤(t:ℤ)+1)
    (raw : mkEdge p q∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by
  rw [accepted_eq_free]
  have fresh : mkEdge p q∉(run (oneSide h c) t).edges := by
    intro he; have alt:=oldSegment he; unfold onLip siteBound at alt; omega
  have clear : oppDiag (mkEdge p q)∉(run (oneSide h c) t).edges := by
    rw [opp_mk]; intro he; have alt:=oldSegment he
    unfold onLip siteBound at alt; dsimp at alt; omega
  exact Finset.mem_filter.mpr ⟨raw,rfl,fresh,fun hx => clear hx.2⟩

/-- Every occupied north cell installs both diagonal links, even when a
destination hits the clip or the rear mirror. -/
theorem northForwardLink {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+2+2*(n:ℤ)<c)
    (on : pascal (n+2) (x-1)≠0) (d : ℤ) (step : d=1 ∨ d= -1) :
    mkEdge (x,2+2*(n:ℤ)) (x+d,3+2*(n:ℤ))∈(run (oneSide h c) (4+2*n+1)).edges := by
  let p : Point := (x,2+2*(n:ℤ))
  let u : Point := (x,1+2*(n:ℤ))
  have hl : (p,u)∈(run (oneSide h c) (4+2*n)).live := northEvenRecord size start n stop x right cap on
  have xb:=(allTips _ _ _ _ _ hl).1.1
  have hd : (d,1)∈branchDirs (p.1-u.1,p.2-u.2) := by
    have yy : p.2-u.2=1 := by dsimp [p,u]; omega
    rcases step with rfl|rfl <;> simp [p,u,yy,branchDirs] <;> omega
  have raw:= offeredTurn (s:=oneSide h c) (t:=4+2*n+1) hl hd
  have eq : p+(d,1)=(x+d,3+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [p] <;> omega
  rw [eq] at raw
  apply Finset.mem_union_right
  apply northSourceClear (p:=p) (by omega) (by dsimp [p]; omega) (by dsimp; omega)
    right (by dsimp [p] at xb ⊢; omega) (by dsimp [p] at xb ⊢; omega) raw

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthOddFacts
end NorthOddFacts
open NorthOddFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem NorthOddFacts.reflect (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

private theorem NorthOddFacts.beyond {n : ℕ} {v : ℤ} (far : (n:ℤ)<v) : pascal n v=0 := by
  induction n generalizing v with
  | zero => change (if v=0 then (1:ZMod 2) else 0)=0; rw [if_neg (by omega)]
  | succ n ih => change pascal n (v-1)+pascal n (v+1)=0; rw [ih (by omega),ih (by omega),add_zero]

/-- Exact odd-row occupational bit at every strictly internal x, with
the same clipping test as the executable source itself. -/
theorem northOddSigned {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x : ℤ) (right : 1<x) (cap : x+3+2*(n:ℤ)<c) :
    northBit h c (4+2*n+1) x=pascal (n+3) (x-1) := by
  let t:=4+2*n
  by_cases width : x≤(t:ℤ)+1
  · rw [oddArrival (t:=t) (by dsimp [t]; omega) (by dsimp [t]; omega) right width (by dsimp [t]; omega)]
    have xr:= northSigned size start n stop (x+1) (by omega) (by omega)
    have xl : northBit h c t (x-1)=pascal (n+2) ((x-1)-1) := by
      by_cases lo : 1<x-1
      · exact northSigned size start n stop (x-1) lo (by omega)
      · have eq : x=2 := by omega
        subst x
        have hp : northSite t (2-1)=(1,2*(n:ℤ)+2) := by apply Prod.ext <;> dsimp [northSite,t] <;> omega
        have no:=@oldWallQuiet h t c (1,2*(n:ℤ)+2) (rearEven (by omega))
        have origin : pascal (n+2) 0=0 := by
          change pascal (n+1) (-1)+pascal (n+1) 1=0
          rw [reflect,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
        simp only [northBit,hp,if_neg no]
        exact origin.symm
    rw [xl,xr]
    change _=pascal (n+2) ((x-1)-1)+pascal (n+2) ((x-1)+1)
    rw [show x+1-1=(x-1)+1 by omega]
  · have absent : northSite (t+1) x∉points (run (oneSide h c) (t+1)) := by
      intro hit
      obtain ⟨u,hu⟩:=point_mem.mp hit
      have bound:=(allTips _ _ _ _ _ hu).1.1
      dsimp [northSite,t] at bound width; omega
    rw [beyond (by dsimp [t] at width; omega)]
    exact if_neg absent

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Uniform physical north-leading link at even time 2r. -/
theorem northAtRow {h r : ℕ} {c x d : ℤ} (base : 5<c) (age : 2≤r)
    (size : r≤h) (right : 1<x) (cap : x+2*(r:ℤ)-2<c)
    (on : pascal r (x-1)≠0) (step : d=1 ∨ d= -1) :
    mkEdge (x,2*(r:ℤ)-2) (x+d,2*(r:ℤ)-1)∈(run (oneSide h c) (2*r+1)).edges := by
  let n:=r-2
  have ne : n+2=r := by dsimp [n]; omega
  have eq : 4+2*n+1=2*r+1 := by omega
  have a : 2+2*(n:ℤ)=2*(r:ℤ)-2 := by omega
  have b : 3+2*(n:ℤ)=2*(r:ℤ)-1 := by omega
  have o : pascal (n+2) (x-1)≠0 := ne ▸ on
  have result:=northForwardLink (h:=h) (by omega) base n (by omega) x right (by omega) o d step
  simpa only [a,b,eq] using result

/-- The next vertical edge installs even when its destination is on the
cut. A live odd source suffices for this nonbranching leading move. -/
theorem northUpLink {h r : ℕ} {c x : ℤ} (base : 5<c) (age : 3≤r)
    (size : r-1≤h) (right : 1<x) (cap : x+2*(r:ℤ)-3<c)
    (on : pascal r (x-1)≠0) :
    mkEdge (x,2*(r:ℤ)-3) (x,2*(r:ℤ)-2)∈(run (oneSide h c) (2*r)).edges := by
  let n:=r-3
  let t:=4+2*n+1
  let p:=northSite t x
  have ne : n+3=r := by dsimp [n]; omega
  have ti : t+1=2*r := by dsimp [t]; omega
  have pa : p=(x,2*(r:ℤ)-3) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  have qa : p+(0,1)=(x,2*(r:ℤ)-2) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  have active : p∈points (run (oneSide h c) t) := by
    by_contra off
    have formula:=northOddSigned (h:=h) (by omega) base n (by omega) x right (by omega)
    rw [ne] at formula
    exact on (formula.symm.trans (if_neg off))
  obtain ⟨u,hl⟩:=point_mem.mp active
  have hr : p.2=(t:ℤ)-2 := rfl
  have turn := (northTurns (b:=(0,1)) hl hr rfl).mpr (by simp [northSteps,show t%2≠0 by dsimp [t]; omega])
  have raw:=offeredTurn (s:=oneSide h c) (t:=t+1) hl turn
  have hh:=(allTips _ _ _ _ _ hl).1.1
  have sel := (northAccepted (t:=t) (h:=h) (c:=c) (q:=p+(0,1))
      (by dsimp [t]; omega) hr (by dsimp [p,northSite]; omega)
      (by dsimp [p,northSite]; omega) (by omega) (by dsimp; omega)).mpr raw
  have edge : mkEdge p (p+(0,1))∈(run (oneSide h c) (t+1)).edges := Finset.mem_union_right _ sel
  rwa [qa,pa,ti] at edge

/-- Complete back of each translated inverted north-Pascal chamber, for
every source strictly to the right of the old back and below the crop. -/
theorem northRearEdge (s : Primary.Seed) {h : ℕ} {c z d : ℤ} (base : 5<c)
    (age : 3 ≤ s.r) (size : s.r-1≤h) (lo : 0<z) (hi : z<2*s.H) (odd : z%2=1)
    (right : 0<s.y+z) (cap : 1+s.y+z+2*(s.r:ℤ)-4<c) (step : d=1 ∨ d= -1) :
    mkEdge (1+s.y+z,2*(s.r:ℤ)-4) (1+s.y+z+d,2*(s.r:ℤ)-3)∈
      (run (oneSide h c) (2*s.r-1)).edges := by
  have bit:=Primary.rearLives s z lo hi odd
  let r:=s.r-1
  have lit : pascal r ((1+s.y+z)-1)≠0 := by rw [show 1+s.y+z-1=s.y+z by omega]; exact bit
  have a : 2*(r:ℤ)-2=2*(s.r:ℤ)-4 := by dsimp [r]; omega
  have b : 2*(r:ℤ)-1=2*(s.r:ℤ)-3 := by dsimp [r]; omega
  have tm : 2*r+1=2*s.r-1 := by dsimp [r]; omega
  have got:=northAtRow (h:=h) (r:=r) base (by dsimp [r]; omega) size (by omega) (by dsimp [r]; omega) lit step
  simpa only [a,b,tm] using got

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Physical placement of a straight-backed chamber in a north-Pascal hole. -/
def northPlace (s : Primary.Seed) (p : Point) : Point :=
  (1+s.y+p.2,2*(s.r:ℤ)-4+p.1)

/-- At its first possible clock each uncropped exterior-facing edge of
the canonical lower or upper roof is already in the physical history.
The tip that would land at or beyond the clip still installs its edge. -/
theorem northRoofEdge (s : Primary.Seed) {h i : ℕ} {c : ℤ} (upper : Bool)
    (base : 5<c) (age : 3 ≤ s.r) (size : s.r+i/2≤h) (range : i<2*s.H)
    (right : 1<(northPlace s (sideLip s.H upper i)).1)
    (cap : (northPlace s (sideLip s.H upper i)).1+
      (northPlace s (sideLip s.H upper i)).2<c) :
    mkEdge (northPlace s (sideLip s.H upper i)) (northPlace s (sideLip s.H upper (i+1)))∈
      (run (oneSide h c) (2*s.r+i)).edges := by
  let d:=i/2
  let r:=s.r+d
  let p:=northPlace s (sideLip s.H upper i)
  let q:=northPlace s (sideLip s.H upper (i+1))
  have small : d<s.H := by dsimp [d]; omega
  have alive:=Primary.lipRows s d small
  have lit : pascal r (p.1-1)≠0 := by
    cases upper
    · convert alive.1 using 2 <;> dsimp [r,p,northPlace,sideLip,d] <;> omega
    · convert alive.2 using 2 <;> dsimp [r,p,northPlace,sideLip,d] <;> omega
  have ra : 3≤r := by dsimp [r]; omega
  have lim : r≤h := size
  by_cases even : i%2=0
  · have pY : p.2=2*(r:ℤ)-3 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have qeq : q=(p.1,2*(r:ℤ)-2) := by
      cases upper <;> apply Prod.ext <;> dsimp [p,q,r,d,northPlace,sideLip] <;> omega
    have peq : (p.1,2*(r:ℤ)-3)=p := Prod.ext rfl pY.symm
    have time : 2*r=2*s.r+i := by dsimp [r,d]; omega
    have bound : p.1+2*(r:ℤ)-3<c := by change p.1+p.2<c at cap; omega
    have use:=northUpLink base ra (by omega : r-1≤h) right bound lit
    change mkEdge p q∈_
    rwa [peq,←qeq,time] at use
  · let dx : ℤ := if upper then -1 else 1
    have ok : dx=1 ∨ dx= -1 := by cases upper <;> simp [dx]
    have pY : p.2=2*(r:ℤ)-2 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have qeq : q=(p.1+dx,2*(r:ℤ)-1) := by
      cases upper <;> apply Prod.ext <;> dsimp [p,q,r,d,dx,northPlace,sideLip] <;> omega
    have peq : (p.1,2*(r:ℤ)-2)=p := Prod.ext rfl pY.symm
    have time : 2*r+1=2*s.r+i := by dsimp [r,d]; omega
    have bound : p.1+2*(r:ℤ)-2<c := by change p.1+p.2<c at cap; omega
    have use:=northAtRow base (by omega : 2≤r) lim right bound lit ok
    change mkEdge p q∈_
    rwa [peq,←qeq,time] at use

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantGasketFacts
end SlantGasketFacts
open SlantGasketFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def level (t : ℕ) : ℤ := (t:ℤ)+((t:ℤ)+1)/2-1

def slantSteps (t : ℕ) : Finset Point :=
  if t%2=0 then {(1,1)} else {(1,0),(0,1)}

theorem strictLevel (t : ℕ) : level t < level (t+1) := by unfold level; omega

theorem maximalHeading {t : ℕ} {p q : Point} (hd : heading (t+1) (q.1-p.1) (q.2-p.2))
    (prior : p.1+p.2≤level t) (high : q.1+q.2=level (t+1)) :
    p.1+p.2=level t ∧ q-p∈slantSteps t := by
  unfold heading at hd
  unfold level at prior high ⊢
  rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  dsimp at prior high hd ⊢
  by_cases ev : t%2=0
  · have od : (t+1)%2≠0 := by omega
    rw [if_neg od] at hd
    simp [slantSteps,ev,Prod.ext_iff]; omega
  · have od : (t+1)%2=0 := by omega
    rw [if_pos od] at hd
    simp [slantSteps,ev,Prod.ext_iff]; omega

theorem slantTurns {h : ℕ} {c : ℤ} {t p u} (hl : (p,u)∈(run (oneSide h c) t).live)
    (high : p.1+p.2=level t) {b : Point} (want : b∈slantSteps t) :
    b∈branchDirs (p.1-u.1,p.2-u.2) := by
  cases t with
  | zero => simp [run,initial,oneSide] at hl
  | succ t =>
    obtain ⟨_,inc⟩:=maximalHeading (allTips h c (t+1) p u hl).2 (oldEnd hl).2 high
    by_cases ev : t%2=0
    · have od : (t+1)%2≠0 := by omega
      simp only [slantSteps,if_pos ev,Finset.mem_singleton] at inc
      have hx:=congrArg Prod.fst inc
      have hy:=congrArg Prod.snd inc
      change p.1-u.1=1 at hx; change p.2-u.2=1 at hy
      simpa [branchDirs,hx,hy,slantSteps,od] using want
    · have od : (t+1)%2=0 := by omega
      simp only [slantSteps,if_neg ev,Finset.mem_insert,Finset.mem_singleton] at inc
      simp only [slantSteps,if_pos od,Finset.mem_singleton] at want
      subst b
      rcases inc with inc|inc <;> have hx:=congrArg Prod.fst inc <;> have hy:=congrArg Prod.snd inc <;>
        dsimp at hx hy <;> simp [branchDirs,hx,hy]

private theorem SlantGasketFacts.canonicalLocal {h : ℕ} {c : ℤ} {t} {e}
    (he : e∈(run (oneSide h c) t).edges) : mkEdge e.1 e.2=e := by
  induction t with
  | zero =>
    rcases Finset.mem_union.mp he with rear|roof
    · obtain ⟨_,_,m⟩:=Finset.mem_biUnion.mp rear
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> exact canon_mk _ _
    · obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp roof
      exact canon_mk _ _
  | succ t ih =>
    rcases Finset.mem_union.mp he with old|new
    · exact ih old
    · obtain ⟨hf,_⟩:=Finset.mem_filter.mp new
      obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
      obtain ⟨v,w,rfl,_⟩:=offerOrigin (liveColor h c t) raw
      exact canon_mk _ _

theorem slantVacant {h t : ℕ} {c : ℤ} {q : Point} (high : level t<q.1+q.2)
    (right : 1<q.1) (above : (q.1-1)/2<q.2) : q∉vertices (run (oneSide h c) t).edges := by
  intro mem
  obtain ⟨v,nbr⟩:=(vertex_iff _ _).mp mem
  have edge:=(neighbor_mk (fun _ he => canonicalLocal he) q v).mp nbr
  have cases_:=oldSegment edge
  unfold onLip siteBound at cases_; unfold level at high; omega

/-- An offer into the new, strict slant front cannot hit a prior segment
or its diagonally opposite segment, even in the first interior strip above
the lower staircase. -/
theorem slantAccepted {h t : ℕ} {c : ℤ} {u q : Point} (high : q.1+q.2=level (t+1))
    (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    mkEdge u q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) ↔
    mkEdge u q∈offers (oneSide h c) (t+1) (run (oneSide h c) t) := by
  rw [accepted_eq_free]
  constructor
  · exact fun he => (Finset.mem_filter.mp he).1
  · intro raw
    have empty:= @slantVacant h t c q (by rw [high]; exact strictLevel _) right above
    obtain ⟨p,v,eq,old,bnd,_,_,dir⟩:=offerOrigin (liveColor h c t) raw
    rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have step:=(maximalHeading dir bnd.2 high).2
      apply Finset.mem_filter.mpr
      refine ⟨raw,rfl,fun oldEdge => empty (bothVertices oldEdge).2,?_⟩
      rintro ⟨diag,opp⟩
      rw [opp_mk] at opp
      have alt:=oldSegment opp
      unfold onLip siteBound at alt; dsimp at alt
      rw [diag_mk] at diag
      simp at diag
      by_cases ev : t%2=0
      · simp only [slantSteps,if_pos ev,Finset.mem_singleton] at step
        have dx:=congrArg Prod.fst step
        have dy:=congrArg Prod.snd step
        dsimp at dx dy
        unfold level at high
        omega
      · simp only [slantSteps,if_neg ev,Finset.mem_insert,Finset.mem_singleton] at step
        rcases step with h'|h' <;> have dx:=congrArg Prod.fst h' <;> have dy:=congrArg Prod.snd h' <;>
          dsimp at dx dy <;> omega
    · exact False.elim (empty old)

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantWaveFacts
end SlantWaveFacts
open SlantWaveFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem SlantWaveFacts.batchCanon {h c t} {e} (he : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge e.1 e.2=e := by
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp he
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  obtain ⟨v,w,rfl,_⟩:=offerOrigin (liveColor h c t) raw
  exact canon_mk _ _

theorem slantNeighbor {h t : ℕ} {c : ℤ} {q u : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    u∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q ↔
    (u∈points (run (oneSide h c) t) ∧ q-u∈slantSteps t) ∨ mkEdge u q∈oneJet h (t+1) c := by
  rw [neighbor_mk (fun _ he => batchCanon he),mk_swap u q,slantAccepted high right above]
  constructor
  · intro raw
    rcases Finset.mem_union.mp raw with base|jet
    · obtain ⟨⟨v,w⟩,hl,branch⟩:=Finset.mem_biUnion.mp base
      obtain ⟨b,hb,eq⟩:=Finset.mem_image.mp branch
      obtain ⟨bound,old⟩:=allTips h c t v w hl
      have dir:=nextDirection old (List.mem_toFinset.mp hb)
      rcases in_mk_edge eq with ⟨rfl,hq⟩|⟨rfl,_⟩
      · change v+b=q at hq
        have dh : heading (t+1) (q.1-v.1) (q.2-v.2) := by rw [←hq]; simpa using dir
        exact Or.inl ⟨point_mem.mpr ⟨w,hl⟩,(maximalHeading dh bound.2.2 high).2⟩
      · change v.1+v.2=level (t+1) at high
        have pre : v.1+v.2≤level t:=bound.2.2
        have strict:=strictLevel t; omega
    · exact Or.inr jet
  · rintro (⟨alive,step⟩|jet)
    · obtain ⟨v,hl⟩:=point_mem.mp alive
      have prior : u.1+u.2=level t := by
        unfold slantSteps at step
        unfold level at high ⊢
        split at step
        · obtain eq:=Finset.mem_singleton.mp step
          have a:=congrArg Prod.fst eq; have b:=congrArg Prod.snd eq
          dsimp at a b; omega
        · simp only [Finset.mem_insert,Finset.mem_singleton] at step
          rcases step with eq|eq <;> have a:=congrArg Prod.fst eq <;> have b:=congrArg Prod.snd eq <;>
            dsimp at a b <;> omega
      have turn:=slantTurns hl prior step
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨(u,v),hl,Finset.mem_image.mpr ⟨q-u,List.mem_toFinset.mpr turn,?_⟩⟩
      change mkEdge u (u+(q-u))=_
      have eq : u+(q-u)=q := by abel
      rw [eq]
    · exact Finset.mem_union_right _ jet

def slantParents (h t : ℕ) (c : ℤ) (q : Point) : Finset Point :=
  (((slantSteps t).image fun b => q-b).filter fun p => p∈points (run (oneSide h c) t)) ∪
    neighbors (oneJet h (t+1) c) q

private theorem SlantWaveFacts.jetCanon (h t : ℕ) (c : ℤ) : ∀ e∈oneJet h t c, mkEdge e.1 e.2=e := by
  intro e he
  unfold oneJet at he
  split at he
  · obtain rfl:=Finset.mem_singleton.mp he; exact canon_mk _ _
  · simp at he

theorem slantStar {h t : ℕ} {c : ℤ} {q : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q=slantParents h t c q := by
  ext p
  rw [slantNeighbor high right above]
  simp only [slantParents,Finset.mem_union,Finset.mem_filter,Finset.mem_image,
    neighbor_mk (jetCanon _ _ _),mk_swap p q]
  constructor
  · rintro (⟨hp,step⟩|hj)
    · exact Or.inl ⟨⟨q-p,step,by abel⟩,hp⟩
    · exact Or.inr hj
  · rintro (⟨⟨b,hb,rfl⟩,hp⟩|hj)
    · exact Or.inl ⟨hp,by simpa using hb⟩
    · exact Or.inr hj

theorem slantCensus {h t : ℕ} {c : ℤ} {q : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) (cap : q.1+q.2<c) :
    q∈points (run (oneSide h c) (t+1)) ↔ (slantParents h t c q).card=1 := by
  rw [point_mem,←slantStar high right above]
  have absent := @slantVacant h t c q (by rw [high]; exact strictLevel _) right above
  constructor
  · rintro ⟨u,hl⟩; exact (memArrivals.mp hl).2.2.1
  · intro one
    obtain ⟨u,hu⟩:=Finset.card_pos.mp (by omega : 0<(neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q).card)
    exact ⟨u,memArrivals.mpr ⟨absent,by simpa [oneSide,insideCap] using cap,one,hu⟩⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantBitsFacts
end SlantBitsFacts
open SlantBitsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem SlantBitsFacts.bitCongr {p q : Prop} [Decidable p] [Decidable q] (eq : p↔q) :
    CensusBits.bit p=CensusBits.bit q := by
  by_cases hp : p
  · simp [CensusBits.bit,hp,eq.mp hp]
  · simp [CensusBits.bit,hp,mt eq.mpr hp]

def atBit (z : State) (p : Point) : ZMod 2 := if p∈points z then 1 else 0
def slantNode (i j : ℤ) : Point := (2*i+j+2,i+2*j)
def nodeClock (i j : ℕ) : ℕ := 2*(i+j+1)
def pupil (i j : ℕ) : Point := slantNode i j

theorem slantAdvance {h t : ℕ} {c : ℤ} {p : Point} (ev : t%2=0)
    (high : p.1+p.2=level t) (right : 1<p.1) (above : (p.1-1)/2<p.2)
    (cap : p.1+p.2+2<c) :
    atBit (run (oneSide h c) (t+1)) (p+(1,1)) = atBit (run (oneSide h c) t) p := by
  let q:=p+(1,1)
  have qh : q.1+q.2=level (t+1) := by dsimp [q]; unfold level at high ⊢; omega
  have qr : 1<q.1 := by dsimp [q]; omega
  have qa : (q.1-1)/2<q.2 := by dsimp [q]; omega
  have qc : q.1+q.2<c := by dsimp [q]; omega
  have jet : oneJet h (t+1) c=∅ := by unfold oneJet; rw [if_neg (by omega)]
  have qi : q-(1,1)=p := by dsimp [q]; abel
  have census:=slantCensus (h:=h) qh qr qa qc
  have parents : slantParents h t c q=({p}:Finset Point).filter (·∈points (run (oneSide h c) t)) := by
    simp [slantParents,slantSteps,ev,qi,jet,neighbors]
  rw [parents] at census
  change CensusBits.bit (q∈points (run (oneSide h c) (t+1)))=CensusBits.bit (p∈points (run (oneSide h c) t))
  calc
    _ = CensusBits.bit ((({p}:Finset Point).filter (·∈points (run (oneSide h c) t))).card=1) := by
      exact bitCongr census
    _ = _ := CensusBits.single p _

/-- At an even-clock node in the true positive j-band the jet gives the
north neighbor precisely on the first row of the gasket. -/
theorem jetAtNode {h i j : ℕ} {c : ℤ} (jpos : 0<j) (sz : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) :
    neighbors (oneJet h (nodeClock i j) c) (pupil i j) =
    if j=1 then {pupil i j-(0,1)} else ∅ := by
  let T:=nodeClock i j
  let a : Point := ((T:ℤ)-1,(T:ℤ)/2-1)
  let b : Point := ((T:ℤ)-1,(T:ℤ)/2)
  have st : 4≤T := by dsimp [T,nodeClock]; omega
  have ev : T%2=0 := by dsimp [T,nodeClock]; omega
  have low : a.1+a.2<c := by dsimp [a,T,nodeClock,pupil,slantNode] at cap ⊢; omega
  have only : oneJet h T c={mkEdge a b} := by
    unfold oneJet; rw [if_pos ⟨st,sz,ev,low⟩]
  change neighbors (oneJet h T c) _=_
  rw [only]
  have src : pupil i j≠a := by
    intro eq
    have xx:=congrArg Prod.fst eq
    have yy:=congrArg Prod.snd eq
    dsimp [pupil,slantNode,a,T,nodeClock] at xx yy; omega
  have dest : pupil i j=b ↔ j=1 := by
    constructor
    · intro eq
      have xx:=congrArg Prod.fst eq; dsimp [pupil,slantNode,b,T,nodeClock] at xx; omega
    · rintro rfl; apply Prod.ext <;> dsimp [pupil,slantNode,b,T,nodeClock] <;> omega
  ext u
  rw [neighbor_iff]
  simp only [Finset.mem_singleton,exists_eq_left]
  rcases mk_cases a b with eq|eq <;> rw [eq] <;> dsimp
  all_goals by_cases j1 : j=1
  all_goals first
    | rw [if_pos j1,Finset.mem_singleton]
      have pb:=dest.mpr j1
      have eqn : pupil i j-(0,1)=a := by rw [pb]; apply Prod.ext <;> dsimp [a,b] <;> omega
      rw [eqn]; tauto
    | rw [if_neg j1]
      have ne:=fun (h':pupil i j=b) => j1 (dest.mp h')
      simp; tauto

/-- The exact two-slot cardinal update. The scripted north arrival at
j=1 is united with the north slot before the count is taken. -/
theorem nodeRec {h i j : ℕ} {c : ℤ} (jp : 0<j) (sz : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) :
    let T:=nodeClock i j
    let z:=run (oneSide h c) (T-1)
    let q:=pupil i j
    atBit (run (oneSide h c) T) q=
      atBit z (q-(1,0)) + (if j=1 then 1 else atBit z (q-(0,1))) := by
  dsimp only
  let T:=nodeClock i j
  let q:=pupil i j
  let z:=run (oneSide h c) (T-1)
  let a:=q-(1,0); let b:=q-(0,1)
  have age : 4≤T := by dsimp [T,nodeClock]; omega
  have back : T-1+1=T := by omega
  have odd : (T-1)%2≠0 := by dsimp [T,nodeClock]; omega
  have hi : q.1+q.2=level ((T-1)+1) := by rw [back]; dsimp [q,pupil,slantNode,level,T,nodeClock]; omega
  have right : 1<q.1 := by dsimp [q,pupil,slantNode]; omega
  have above : (q.1-1)/2<q.2 := by dsimp [q,pupil,slantNode]; omega
  have cen:=slantCensus (h:=h) hi right above cap
  have jets:=jetAtNode (h:=h) jp sz cap
  change neighbors (oneJet h T c) q=(if j=1 then {b} else ∅) at jets
  have parents : slantParents h (T-1) c q =
      ({a,b}:Finset Point).filter (·∈points z) ∪ (if j=1 then {b} else ∅) := by
    simp [slantParents,slantSteps,odd,back,jets,z,a,b]
  rw [parents,back] at cen
  have ab : a≠b := by intro contra; have hh:=congrArg Prod.fst contra; dsimp [a,b] at hh; omega
  change CensusBits.bit (q∈points (run (oneSide h c) T)) =
    CensusBits.bit (a∈points z)+(if j=1 then 1 else CensusBits.bit (b∈points z))
  calc
    _ = CensusBits.bit (((({a,b}:Finset Point).filter (·∈points z)) ∪ (if j=1 then {b} else ∅)).card=1) := by
      exact bitCongr cen
    _ = _ := CensusBits.two a b ab _ _

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantPascalFacts
end SlantPascalFacts
open SlantPascalFacts

def nodeValue (h : ℕ) (c : ℤ) (i j : ℕ) : ZMod 2 :=
  if j=0 then 1 else atBit (run (oneSide h c) (nodeClock i j)) (pupil i j)

private theorem SlantPascalFacts.midValue {h i j : ℕ} {c : ℤ} (pos : 0<j)
    (cap : (pupil i j).1+(pupil i j).2+2<c) :
    atBit (run (oneSide h c) (nodeClock i j+1)) (pupil i j+(1,1))=nodeValue h c i j := by
  rw [nodeValue,if_neg (by omega)]
  apply slantAdvance (by dsimp [nodeClock]; omega) _ _ _ cap <;>
    dsimp [pupil,slantNode,level,nodeClock] <;> omega

private theorem SlantPascalFacts.eastSlot {h i j : ℕ} {c : ℤ} (jp : 0<j)
    (cap : (pupil (i+1) j).1+(pupil (i+1) j).2<c) :
    atBit (run (oneSide h c) (nodeClock (i+1) j-1)) (pupil (i+1) j-(1,0))=nodeValue h c i j := by
  have eq : pupil (i+1) j-(1,0)=pupil i j+(1,1) := by
    apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
  rw [eq,show nodeClock (i+1) j-1=nodeClock i j+1 by dsimp [nodeClock]; omega]
  apply midValue jp
  dsimp [pupil,slantNode] at cap ⊢; omega

private theorem SlantPascalFacts.eastZero {h j : ℕ} {c : ℤ} :
    atBit (run (oneSide h c) (nodeClock 0 j-1)) (pupil 0 j-(1,0))=0 := by
  apply if_neg
  intro mem
  obtain ⟨u,live⟩:=point_mem.mp mem
  have top:=(allTips _ _ _ _ _ live).1.2.1
  dsimp [pupil,slantNode,nodeClock] at top; omega

private theorem SlantPascalFacts.northSlot {h i j : ℕ} {c : ℤ}
    (cap : (pupil i (j+1)).1+(pupil i (j+1)).2<c) :
    (if j+1=1 then (1:ZMod 2) else
      atBit (run (oneSide h c) (nodeClock i (j+1)-1)) (pupil i (j+1)-(0,1)))=nodeValue h c i j := by
  by_cases zero : j=0
  · subst j; simp [nodeValue]
  · rw [if_neg (by omega)]
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero zero
    have eq : pupil i (k+1+1)-(0,1)=pupil i (k+1)+(1,1) := by
      apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
    rw [eq,show nodeClock i (k+1+1)-1=nodeClock i (k+1)+1 by dsimp [nodeClock]; omega]
    apply midValue (by omega)
    dsimp [pupil,slantNode] at cap ⊢; omega

private theorem SlantPascalFacts.leftValue {h j : ℕ} {c : ℤ} (size : nodeClock 0 (j+1)≤2*h)
    (cap : (pupil 0 (j+1)).1+(pupil 0 (j+1)).2<c) :
    nodeValue h c 0 (j+1)=nodeValue h c 0 j := by
  simp only [nodeValue,if_neg (Nat.succ_ne_zero j)]
  rw [nodeRec (by omega) size cap]
  simp only [eastZero,zero_add]
  exact northSlot cap

private theorem SlantPascalFacts.interiorValue {h i j : ℕ} {c : ℤ} (size : nodeClock (i+1) (j+1)≤2*h)
    (cap : (pupil (i+1) (j+1)).1+(pupil (i+1) (j+1)).2<c) :
    nodeValue h c (i+1) (j+1)=nodeValue h c i (j+1)+nodeValue h c (i+1) j := by
  rw [show nodeValue h c (i+1) (j+1)=_ from if_neg (Nat.succ_ne_zero j),nodeRec (by omega) size cap]
  rw [eastSlot (by omega) cap,northSlot cap]

private theorem SlantPascalFacts.past {n : ℕ} {v : ℤ} (far : v < -(n:ℤ) ∨ (n:ℤ)<v) : pascal n v=0 := by
  induction n generalizing v with
  | zero => change (if v=0 then (1:ZMod 2) else 0)=0; rw [if_neg (by omega)]
  | succ n ih => change pascal n (v-1)+pascal n (v+1)=0; rw [ih (by omega),ih (by omega),add_zero]

private theorem SlantPascalFacts.extremes (n : ℕ) : pascal n (n:ℤ)=1 ∧ pascal n (-(n:ℤ))=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · change pascal n (((n+1:ℕ):ℤ)-1)+pascal n (((n+1:ℕ):ℤ)+1)=1
      rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,ih.1,past (Or.inr (by omega)),add_zero]
    · change pascal n (-((n+1:ℕ):ℤ)-1)+pascal n (-((n+1:ℕ):ℤ)+1)=1
      rw [show -((n+1:ℕ):ℤ)+1= -(n:ℤ) by omega,ih.2,past (Or.inl (by omega)),zero_add]

private theorem SlantPascalFacts.cellNext (i j : ℕ) :
    Primary.cell (i+1) (j+1)=Primary.cell i (j+1)+Primary.cell (i+1) j := by
  unfold Primary.cell
  rw [show i+1+(j+1)=(i+j+1)+1 by omega]
  change pascal (i+j+1) (_-1)+pascal (i+j+1) (_+1)=_
  congr 1 <;> congr 1 <;> omega

/-- Exact physical Pascal profile, including clipping and the missing j=0
boundary supplied by the vertical script. The j=0 field is virtual. -/
theorem slantCell (h : ℕ) (c : ℤ) (i j : ℕ) (sz : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) :
    nodeValue h c i j=Primary.cell i j := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [leftValue sz cap,ih (by dsimp [nodeClock] at sz ⊢; omega) (by dsimp [pupil,slantNode] at cap ⊢; omega)]
      have axis (n : ℕ) : Primary.cell 0 n=1 := by
        simpa only [Primary.cell,Nat.zero_add,Int.natCast_zero,zero_sub] using (extremes n).2
      rw [axis,axis]
  | succ i old =>
    induction j with
    | zero => simpa [nodeValue,Primary.cell] using (extremes (i+1)).1.symm
    | succ j ih =>
      rw [interiorValue sz cap,cellNext]
      rw [old (j+1) (by dsimp [nodeClock] at sz ⊢; omega) (by dsimp [pupil,slantNode] at cap ⊢; omega)]
      rw [ih (by dsimp [nodeClock] at sz ⊢; omega) (by dsimp [pupil,slantNode] at cap ⊢; omega)]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem edgePersists (s : Script) {a b : ℕ} (h : a≤b) :
    (run s a).edges⊆(run s b).edges := by
  induction b,h using Nat.le_induction with
  | base => exact fun _ m => m
  | succ b h ih => exact ih.trans Finset.subset_union_left

theorem sitePersists (s : Script) {a b : ℕ} (h : a≤b) :
    vertices (run s a).edges⊆vertices (run s b).edges := by
  intro p hit
  obtain ⟨e,mem,ep⟩:=Finset.mem_biUnion.mp hit
  exact Finset.mem_biUnion.mpr ⟨e,edgePersists s h mem,ep⟩

theorem atMostBirth {s : Script} {a t : ℕ} {p u : Point}
    (seen : p∈vertices (run s a).edges) (live : (p,u)∈(run s t).live) : t≤a := by
  cases t with
  | zero => omega
  | succ t => by_contra bad; exact (memArrivals.mp live).1 (sitePersists s (by omega : a≤t) seen)

theorem northWallClock {h a t : ℕ} {c : ℤ} {p u : Point}
    (row : p.2=(a:ℤ)-2) (seen : p∈vertices (run (oneSide h c) a).edges)
    (live : (p,u)∈(run (oneSide h c) t).live) : t=a := by
  have past:=atMostBirth seen live
  have height:=(allTips h c t p u live).1.2.1
  omega

theorem slantWallClock {h a t : ℕ} {c : ℤ} {p u : Point}
    (row : p.1+p.2=level a) (seen : p∈vertices (run (oneSide h c) a).edges)
    (live : (p,u)∈(run (oneSide h c) t).live) : t=a := by
  have past:=atMostBirth seen live
  have height:=(allTips h c t p u live).1.2.2
  unfold level at row; omega

/-- All live maximal-sum sources at an even clock have a genuine static
Pascal address; the virtual j=0 roof is excluded by the x-speed bound. -/
theorem slantAddress {h r : ℕ} {c : ℤ} {p u : Point} (size : r≤h)
    (high : p.1+p.2=level (2*r)) (live : (p,u)∈(run (oneSide h c) (2*r)).live) :
    ∃ i j : ℕ, 0<j ∧ nodeClock i j=2*r ∧ pupil i j=p ∧ Primary.cell i j≠0 := by
  have bound:=(allTips _ _ _ _ _ live).1
  unfold siteBound at bound; unfold level at high
  let i:=(p.1-(r:ℤ)-1).toNat
  let j:=(2*(r:ℤ)-p.1).toNat
  have ii : (i:ℤ)=p.1-(r:ℤ)-1 := Int.toNat_of_nonneg (by omega)
  have jj : (j:ℤ)=2*(r:ℤ)-p.1 := Int.toNat_of_nonneg (by omega)
  have pos : 0<j := by omega
  have clock : nodeClock i j=2*r := by dsimp [nodeClock]; omega
  have whereAt : pupil i j=p := by apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
  have allowed : p.1+p.2<c := by
    cases q : 2*r with
    | zero => rw [q] at live; simp [run,initial,oneSide] at live
    | succ t =>
      rw [q] at live
      simpa only [oneSide,insideCap,decide_eq_true_eq] using (memArrivals.mp live).2.1
  have coeff:=slantCell h c i j (by omega) (by rwa [whereAt])
  rw [nodeValue,if_neg (by omega),clock,whereAt,atBit,if_pos (point_mem.mpr ⟨u,live⟩)] at coeff
  exact ⟨i,j,pos,clock,whereAt,coeff ▸ one_ne_zero⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthRimFacts
end NorthRimFacts
open NorthRimFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem northRowLive {h r : ℕ} {c x : ℤ} (base : 5<c) (age : 2≤r) (limit : r≤h)
    (right : 1<x) (cap : x+2*(r:ℤ)-2<c) (on : pascal r (x-1)≠0) :
    (x,2*(r:ℤ)-2)∈points (run (oneSide h c) (2*r)) := by
  let n:=r-2
  have nrow : n+2=r := by dsimp [n]; omega
  have t : 4+2*n=2*r := by omega
  have value:=northSigned (h:=h) (by omega) base n (by omega) x right (by omega)
  rw [nrow,t] at value
  by_contra off
  have eq : northSite (2*r) x=(x,2*(r:ℤ)-2) := by apply Prod.ext <;> dsimp [northSite] <;> omega
  exact on (value.symm.trans (if_neg (eq ▸ off)))

theorem northOddLive {h r : ℕ} {c x : ℤ} (base : 5<c) (age : 3≤r) (limit : r-1≤h)
    (right : 1<x) (cap : x+2*(r:ℤ)-3<c) (on : pascal r (x-1)≠0) :
    (x,2*(r:ℤ)-3)∈points (run (oneSide h c) (2*r-1)) := by
  let n:=r-3
  have nrow : n+3=r := by dsimp [n]; omega
  have t : 4+2*n+1=2*r-1 := by omega
  have value:=northOddSigned (h:=h) (by omega) base n (by omega) x right (by omega)
  rw [nrow,t] at value
  by_contra off
  have eq : northSite (2*r-1) x=(x,2*(r:ℤ)-3) := by apply Prod.ext <;> dsimp [northSite] <;> omega
  exact on (value.symm.trans (if_neg (eq ▸ off)))

theorem northRoofTip (s : Seed) {h i : ℕ} {c : ℤ} (upper : Bool)
    (base : 5<c) (age : 3 ≤ s.r) (size : s.r+i/2≤h) (range : i<2*s.H)
    (right : 1<(northPlace s (sideLip s.H upper i)).1)
    (cap : (northPlace s (sideLip s.H upper i)).1+(northPlace s (sideLip s.H upper i)).2<c) :
    northPlace s (sideLip s.H upper i)∈points (run (oneSide h c) (2*s.r+i-1)) := by
  let d:=i/2
  let r:=s.r+d
  let p:=northPlace s (sideLip s.H upper i)
  have lit:=lipRows s d (by dsimp [d]; omega)
  have on : pascal r (p.1-1)≠0 := by
    cases upper
    · convert lit.1 using 2 <;> dsimp [r,p,d,northPlace,sideLip] <;> omega
    · convert lit.2 using 2 <;> dsimp [r,p,d,northPlace,sideLip] <;> omega
  have hi : r≤h := size
  have lo : 3≤r := by dsimp [r]; omega
  change p.1+p.2<c at cap
  change 1<p.1 at right
  by_cases even : i%2=0
  · have py : p.2=2*(r:ℤ)-3 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have clock : 2*r-1=2*s.r+i-1 := by dsimp [r,d]; omega
    have get:=northOddLive (h:=h) base lo (by omega) right (by omega) on
    rwa [show (p.1,2*(r:ℤ)-3)=p from Prod.ext rfl py.symm,clock] at get
  · have py : p.2=2*(r:ℤ)-2 := by dsimp [p,r,d,northPlace,sideLip]; omega
    have clock : 2*r=2*s.r+i-1 := by dsimp [r,d]; omega
    have get:=northRowLive (h:=h) base (by omega) hi right (by omega) on
    rwa [show (p.1,2*(r:ℤ)-2)=p from Prod.ext rfl py.symm,clock] at get

private theorem NorthRimFacts.rimParity (s : Seed) (big : 2 ≤ s.H) : s.y%2=0 ∧ (s.H:ℤ)%2=0 := by
  have hz : s.h≠0 := by intro eq; simp [Seed.H,eq] at big
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hz
  have eq : s.H=2^k*2 := by simp [Seed.H,hk,pow_succ]
  have a : (s.U:ℤ)%2=0 := by simp [Seed.U,pow_succ,Int.mul_emod]
  have b : (s.V:ℤ)%2=0 := by simp [Seed.V,pow_succ,Int.mul_emod]
  have h : (s.H:ℤ)%2=0 := by rw [eq]; push_cast; omega
  exact ⟨by dsimp [Seed.y]; omega,h⟩

/-- A rear wall point is physically occupied at its first supporting
clock, even when two incoming links erase it from the live set. -/
theorem northRearSeen (s : Seed) {h : ℕ} {c : ℤ} {p : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (size : s.r-1≤h)
    (rear : 0≤p.2 ∧ p.2≤2*s.H ∧ p.1=1-p.2%2)
    (right : 1<(northPlace s p).1) (cap : (northPlace s p).1+(northPlace s p).2<c) :
    ∃ t : ℕ, (t:ℤ)=(northPlace s p).2+2 ∧ northPlace s p∈vertices (run (oneSide h c) t).edges := by
  obtain ⟨X,Y⟩:=p
  dsimp [northPlace] at rear right cap ⊢
  obtain ⟨yl,yu,xd⟩:=rear
  by_cases odd : Y%2=1
  · have X0 : X=0 := by omega
    subst X
    have par:= (rimParity s big).2
    have bit:=rearLives s Y (by omega) (by omega) odd
    have on : pascal (s.r-1) ((1+s.y+Y)-1)≠0 := by rwa [show 1+s.y+Y-1=s.y+Y by omega]
    have point:=northRowLive (h:=h) base (by omega : 2 ≤ s.r-1) size right (by omega) on
    obtain ⟨u,hit⟩:=point_mem.mp point
    refine ⟨2*(s.r-1),by omega,?_⟩
    convert liveOld (s:=oneSide h c) rfl hit using 2 <;> first | omega | (apply Prod.ext <;> dsimp <;> omega)
  · have X1 : X=1 := by omega
    subst X
    have par:=rimParity s big
    have z : ∃ z d : ℤ, 0<z ∧ z<2*s.H ∧ z%2=1 ∧ (d=1 ∨ d= -1) ∧
        z+d=Y ∧ 0<s.y+z ∧ 1+s.y+z+2*(s.r:ℤ)-4<c := by
      by_cases zero : Y=0
      · exact ⟨1,-1,by omega,by omega,by decide,Or.inr rfl,by omega,by omega,by omega⟩
      · exact ⟨Y-1,1,by omega,by omega,by omega,Or.inl rfl,by omega,by omega,by omega⟩
    obtain ⟨z,d,lo,hi,od,step,eq,inside,clip⟩:=z
    have edge:=northRearEdge (h:=h) s base age size lo hi od inside clip step
    have hit:=(bothVertices edge).2
    refine ⟨2*s.r-1,by omega,?_⟩
    convert hit using 2 <;> first | omega | (apply Prod.ext <;> dsimp <;> omega)

end ToothpickGrowth.Room.Frozen.AxialChamber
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
/-- On an odd front arrival, the only scripted candidate from (t,z)
to (t+1,y) is the upper jet with z=y+1 at the upper wave extremity. -/
def limited (H : ℕ) (rear : Finset Edge) (A : ℤ → Bool) : Script :=
  withCuts (rear ∪ obRoofs H) (obJets H) fun p=>A (p.1+p.2)

theorem limitedFamily (H : ℕ) (rear : Finset Edge) (A : ℤ → Bool) : ObFamily H (limited H rear A) := by
  refine ⟨rfl,Finset.subset_union_right,?_⟩
  intro t e hit
  obtain ⟨q,a,eq⟩:=Finset.mem_image.mp hit
  exact Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp a).1,eq⟩

theorem noLimit (H : ℕ) : limited H (obRear H) (fun _=>true)=oblique H := by
  simp [limited,withCuts,oblique]
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueFenceFacts
end ObliqueFenceFacts
open ObliqueFenceFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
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
  · exact fun h=>prior (ObliqueFenceFacts.histories s smaller h)
  have after : n+1≤k := by omega
  induction k,after using Nat.le_induction with
  | base => exact fun h=>(Finset.mem_union.mp h).elim prior other
  | succ t ge ih =>
    intro h
    rcases Finset.mem_union.mp h with old|fresh
    · exact ih (by omega) old
    · have stop:=(Finset.mem_filter.mp (Finset.mem_filter.mp fresh).1).2.2.2
      have p0 : e∈(run s (n+1)).edges := Finset.mem_union_right _ add
      exact stop ⟨dg,invert ▸ ObliqueFenceFacts.histories s ge p0⟩
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- The diagonal wall of every translated north hole is physically
installed at its earliest reachable coordinate time. -/
theorem northDiagonalBorn (s : Seed) {h : ℕ} {c : ℤ} {a b : Point}
    (base : 5<c) (age : 3 ≤ s.r) (wall : sideDiagonal (2*s.H) a b)
    (right : 1<(northPlace s a).1) (cap : (northPlace s a).1+(northPlace s a).2<c)
    (stop : (northPlace s b).2≤2*(h:ℤ)-1) :
    ∃ t : ℕ, (t:ℤ)=(northPlace s b).2+2 ∧
      mkEdge (northPlace s a) (northPlace s b)∈(run (oneSide h c) t).edges := by
  obtain ⟨x,y⟩:=a
  obtain ⟨X,Y⟩:=b
  have make (r : ℕ) (clock : 2*(r:ℤ)=2*(s.r:ℤ)-2+x) (next : X=x+1)
      (minr : 2≤r) (lit : pascal r (s.y+y)≠0) (dy : Y=y-1 ∨ Y=y+1) :
      ∃ t : ℕ, (t:ℤ)=(northPlace s (X,Y)).2+2 ∧
        mkEdge (northPlace s (x,y)) (northPlace s (X,Y))∈(run (oneSide h c) t).edges := by
    let z:=(northPlace s (x,y)).1
    let d:=Y-y
    have sz : r≤h := by dsimp [northPlace] at stop; omega
    have clip : z+2*(r:ℤ)-2<c := by dsimp [z,northPlace] at cap ⊢; omega
    have nz : pascal r (z-1)≠0 := by rwa [show z-1=s.y+y by dsimp [z,northPlace]; omega]
    have add:=northAtRow (h:=h) base minr sz right clip nz (d:=d) (by dsimp [d]; omega)
    refine ⟨2*r+1,by dsimp [northPlace]; omega,?_⟩
    convert add using 2 <;> apply Prod.ext <;> dsimp [z,d,northPlace] <;> omega
  rcases wall with ⟨x0,yl,yu,yodd,X1,dy⟩|⟨lo,hi,next,even,roof⟩
  · cases x0; cases X1
    exact make (s.r-1) (by dsimp; omega) (by rfl) (by omega) (rearLives s y yl yu yodd) dy
  · change 1≤x at lo; change x≤2*(s.H:ℤ) at hi
    change X=x+1 at next; change x%2=0 at even
    let d:=(x/2-1).toNat
    have di : (d:ℤ)=x/2-1 := Int.toNat_of_nonneg (by omega)
    have nz:=lipRows s d (by omega)
    apply make (s.r+d) (by omega) next (by omega)
    · rcases roof with ⟨l,_⟩|⟨u,_⟩
      · change y=(x-1)/2 at l
        rw [show y=(d:ℤ) by omega]; exact nz.1
      · change y=2*(s.H:ℤ)-(x-1)/2 at u
        rw [show s.y+y=s.y+2*(s.H:ℤ)-d by omega]; exact nz.2
    · rcases roof with ⟨l,r⟩|⟨l,r⟩ <;> dsimp at l r <;> omega

/-- Every accepted edge incident to a strict north-chamber interior point
has its source inside or on the wall, including edges that would reach the
chamber before the corresponding outer wall is fully installed. -/
theorem northEntryFromRim (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (base : 5<c) (age : 3 ≤ s.r) (inside : sideInside (2*s.H) q) (adj : Adjacent p q)
    (pr : 1<(northPlace s p).1) (qr : 1<(northPlace s q).1)
    (pc : (northPlace s p).1+(northPlace s p).2<c)
    (qc : (northPlace s q).1+(northPlace s q).2<c)
    (ps : (northPlace s p).2≤2*(h:ℤ)-1) (qs : (northPlace s q).2≤2*(h:ℤ)-1)
    (acceptedEdge : mkEdge (northPlace s p) (northPlace s q)∈
      accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    sideInside (2*s.H) p ∨ sideVertex (2*s.H) p := by
  by_cases ins : sideInside (2*s.H) p
  · exact Or.inl ins
  right
  by_contra outside
  obtain ⟨xx,yy,which⟩:=(sideBarrier (by omega) inside ins adj).resolve_left outside
  have diag : isDiag (mkEdge (northPlace s p) (northPlace s q))=true := by
    simp only [northPlace,diag_mk,Bool.and_eq_true,bne_iff_ne]; exact ⟨by omega,by omega⟩
  have ex (n : ℕ):=Oblique.noFuture (k:=n) acceptedEdge diag
  have order {a b : Point} (wall : sideDiagonal (2*s.H) a b) : a.1≤b.1 := by
    unfold sideDiagonal at wall; omega
  rcases which with w|w
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w qr
      (by dsimp [northPlace] at pc qc o ⊢; omega) qs
    apply @ex n; rw [opp_mk,mk_swap]
    exact hit
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w pr
      (by dsimp [northPlace] at pc qc o ⊢; omega) ps
    apply @ex n; rw [opp_mk]
    exact hit

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem northVertexBorn (s : Seed) {h : ℕ} {c : ℤ} {w : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (wall : sideVertex (2*s.H) w) (right : 1<(northPlace s w).1)
    (cap : (northPlace s w).1+(northPlace s w).2<c) (reach : (northPlace s w).2≤2*(h:ℤ)-2) :
    ∃ t : ℕ, (t:ℤ)=(northPlace s w).2+2 ∧ northPlace s w∈vertices (run (oneSide h c) t).edges := by
  rcases wall with rear|roof
  · exact northRearSeen s base age big (by dsimp [northPlace] at reach; omega) rear right cap
  obtain ⟨x,y⟩:=w
  change 1≤x ∧ x≤2*(s.H:ℤ)+1 ∧ (y=(x-1)/2 ∨ y=2*(s.H:ℤ)-(x-1)/2) at roof
  let i:=(x-1).toNat
  have ii : (i:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
  by_cases far : i=2*s.H
  · have wy : y=s.H := by omega
    let j:=2*s.H-1
    have jv : (j:ℤ)=2*(s.H:ℤ)-1 := by dsimp [j]; omega
    have lip : sideLip s.H true (j+1)=(x,y) := by apply Prod.ext <;> dsimp [sideLip] <;> omega
    have oldr : 1<(northPlace s (sideLip s.H true j)).1 := by dsimp [northPlace,sideLip] at right ⊢; omega
    have oldc : (northPlace s (sideLip s.H true j)).1+(northPlace s (sideLip s.H true j)).2<c := by
      dsimp [northPlace,sideLip] at cap ⊢; omega
    have installed:=northRoofEdge (h:=h) (i:=j) s true base age
      (by dsimp [northPlace] at reach; omega) (by omega) oldr oldc
    refine ⟨2*s.r+j,by dsimp [northPlace]; omega,?_⟩
    rw [←lip]
    exact (bothVertices installed).2
  · have small : i<2*s.H := by omega
    have which : ∃ upper : Bool, sideLip s.H upper i=(x,y) := by
      rcases roof.2.2 with lower|upper
      · exact ⟨false,by apply Prod.ext <;> dsimp [sideLip] <;> omega⟩
      · exact ⟨true,by apply Prod.ext <;> dsimp [sideLip] <;> omega⟩
    obtain ⟨upper,loc⟩:=which
    have hot:=northRoofTip (h:=h) (i:=i) s upper base age
      (by dsimp [northPlace] at reach; omega) small (by rwa [loc]) (by rwa [loc])
    rw [loc] at hot
    obtain ⟨u,live⟩:=point_mem.mp hot
    exact ⟨2*s.r+i-1,by dsimp [northPlace]; omega,liveOld (s:=oneSide h c) rfl live⟩

/-- Delayed descendants cannot escape a north hole at an admitted
point away from the outer terminal back. -/
theorem northKeepsDelayed (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (in0 : sideInside (2*s.H) p) (adj : Adjacent q p)
    (pr : 1<(northPlace s p).1) (qr : 1<(northPlace s q).1)
    (pc : (northPlace s p).1+(northPlace s p).2<c) (qc : (northPlace s q).1+(northPlace s q).2<c)
    (ps : (northPlace s p).2≤2*(h:ℤ)-2) (qs : (northPlace s q).2≤2*(h:ℤ)-2)
    (edge : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (tip : (northPlace s q,u)∈(run (oneSide h c) (t+1)).live)
    (lag : (northPlace s q).2<((t+1:ℕ):ℤ)-2) : sideInside (2*s.H) q := by
  rcases northEntryFromRim s base age in0 adj qr pr qc pc (by omega) (by omega)
      (mk_swap _ _ ▸ edge) with done|wall
  · exact done
  obtain ⟨n,y,seen⟩:=northVertexBorn s base age big wall qr qc qs
  have eq:=northWallClock (a:=n) (by omega) seen tip
  omega

end ToothpickGrowth.Room.Frozen.AxialChamber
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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def NorthPocket (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ q, sideInside (2*s.H) q ∧ northPlace s q=p

theorem northPocketJet {k t : ℕ} {x : ℤ} {q : Point}
    (early : (t+1)/2<2^k) (jet : columnJet t (x-1) (q.2+3,q.1-1))
    (right : 1<q.1) (width : q.1≤(t:ℤ)+1) (behind : q.1+q.2<level (t+1)) :
    NorthPocket k q := by
  have form:=jet.2.2
  obtain ⟨d,_,_,eq⟩:=form
  have xx:=congrArg Prod.fst eq
  have oct : Oct (q.2+3,q.1-1) := by dsimp [Oct] at xx ⊢; omega
  have lag : (q.2+3,q.1-1).1+(q.2+3,q.1-1).2<height (t+2) := by
    dsimp [height,level] at behind ⊢; omega
  obtain ⟨s,sz,done,v,inside,place⟩:=axialDepartureRoom early oct lag jet
  refine ⟨s,sz,done,v,inside,?_⟩
  have a:=congrArg Prod.fst place; have b:=congrArg Prod.snd place
  apply Prod.ext <;> dsimp [northPlace,Seed.translate] at a b ⊢ <;> omega

/-- An actual horizontal branch from the north Pascal front, if it is
also strictly behind the slant front, enters a smaller addressed chamber. -/
theorem northLeavesIntoRoom {h n k : ℕ} {c : ℤ} {p u q : Point}
    (base : 5<c) (size : n+2≤h) (early : n+3<2^k)
    (live : (p,u)∈(run (oneSide h c) (4+2*n+1)).live)
    (top : p.2=3+2*(n:ℤ)) (right : 1<p.1) (inside : 1<q.1)
    (br : q-p∈branchDirs (p.1-u.1,p.2-u.2))
    (northLag : q.2<4+2*(n:ℤ)) (slantLag : q.1+q.2<level (4+2*n+1+1)) :
    NorthPocket k q := by
  let t:=4+2*n
  have cap:=liveInsideCap live
  have bound:=(allTips _ _ _ _ _ live).1.1
  have hy:=topDirection live (by omega)
  have hd:=(allTips _ _ _ _ _ live).2
  rw [heading,if_neg (by omega)] at hd
  let d:=p.1-u.1
  have unit : d= -1 ∨ d=1 := by dsimp [d]; omega
  have nz : p.1-u.1≠0 := by omega
  have flight : q.1=p.1+d ∧ q.2=p.2 := by
    simp [branchDirs,hy,nz,Prod.ext_iff] at br
    dsimp [d] at *; omega
  have nbr:=(memArrivals.mp live).2.2.2
  have old:=((northNeighbor (h:=h) (c:=c) (t:=t) (q:=p) (u:=u) (by dsimp [t]; omega)
      (by dsimp [t]; omega) right (by dsimp [t]; omega)).mp nbr).1
  obtain ⟨v,prior⟩:=point_mem.mp old
  have clip:=liveInsideCap prior
  have ur : 1<u.1 := by
    by_contra off
    have ue : u=(1,2*(n:ℤ)+2) := by apply Prod.ext <;> dsimp [d] at unit ⊢ <;> omega
    exact oldWallQuiet (t:=t) (rearEven (h:=h) (c:=c) (n:=n) (by omega)) (ue ▸ old)
  have spot : northSite (4+2*n+1) p.1=p := by apply Prod.ext <;> dsimp [northSite] <;> omega
  have occ : northSite (4+2*n+1) p.1∈points (run (oneSide h c) (4+2*n+1)) := by
    rw [spot]; exact point_mem.mpr ⟨u,live⟩
  have now:=northOddSigned (h:=h) (by omega) base n size p.1 right (by omega)
  rw [northBit,if_pos occ] at now
  have prevPt : northSite (4+2*n) u.1=u := by apply Prod.ext <;> dsimp [northSite] <;> omega
  have prevMem : northSite (4+2*n) u.1∈points (run (oneSide h c) (4+2*n)) := by rw [prevPt]; exact old
  have prev:=northSigned (h:=h) (by omega) base n size u.1 ur (by omega)
  rw [northBit,if_pos prevMem] at prev
  apply northPocketJet (t:=t+1) (x:=p.1) (by dsimp [t]; omega) _ inside
    (by dsimp [t,d] at *; omega) slantLag
  refine ⟨by dsimp [t]; omega,?_,d,unit,?_,?_⟩
  · rw [show (t+1+1)/2=n+3 by dsimp [t]; omega,←now]; exact one_ne_zero
  · rw [show (t+1)/2=n+2 by dsimp [t]; omega,show p.1-1-d=u.1-1 by dsimp [d]; omega,←prev]
    exact one_ne_zero
  · apply Prod.ext <;> dsimp [d,t] at * <;> omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- An occupied Pascal cell sends a single northeast arrival. Its actual
prior endpoint, as recorded by the executable, is the even cell itself. -/
theorem slantOddRecord {h i j : ℕ} {c : ℤ} (jp : 0<j) (size : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2+2<c) (on : Primary.cell i j≠0) :
    (pupil i j+(1,1),pupil i j)∈(run (oneSide h c) (nodeClock i j+1)).live := by
  let p:=pupil i j
  let t:=nodeClock i j
  have even : t%2=0 := by dsimp [t,nodeClock]; omega
  have high : p.1+p.2=level t := by dsimp [p,pupil,slantNode,t,nodeClock,level]; omega
  have high' : (p+(1,1)).1+(p+(1,1)).2=level (t+1) := by
    dsimp; unfold level at high ⊢; omega
  have cell:=slantCell h c i j size (by omega)
  rw [nodeValue,if_neg (by omega)] at cell
  have shifted:=slantAdvance (h:=h) even high (by dsimp [p,pupil,slantNode]; omega)
    (by dsimp [p,pupil,slantNode]; omega) cap
  have active : p+(1,1)∈points (run (oneSide h c) (t+1)) := by
    by_contra absent
    exact on (cell.symm.trans (shifted.symm.trans (if_neg absent)))
  obtain ⟨u,hl⟩:=point_mem.mp active
  have inc:=(maximalHeading (allTips _ _ _ _ _ hl).2 (oldEnd hl).2 high').2
  simp only [slantSteps,if_pos even,Finset.mem_singleton] at inc
  have ux:=congrArg Prod.fst inc
  have uy:=congrArg Prod.snd inc
  have eq : u=p := by apply Prod.ext <;> dsimp at ux uy ⊢ <;> omega
  simpa only [eq] using hl

/-- The two cardinal forward links are installed even when the next even
node is not live, e.g. because of a double arrival or boundary clipping. -/
theorem slantForwardLink {h i j : ℕ} {c : ℤ} (jp : 0<j) (size : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2+2<c) (on : Primary.cell i j≠0)
    (b : Point) (step : b=(1,0) ∨ b=(0,1)) :
    mkEdge (pupil i j+(1,1)) (pupil i j+(1,1)+b)∈(run (oneSide h c) (nodeClock i j+1+1)).edges := by
  let p:=pupil i j
  let t:=nodeClock i j
  have hl:= slantOddRecord (h:=h) jp size cap on
  have br : b∈branchDirs ((p+(1,1)).1-p.1,(p+(1,1)).2-p.2) := by
    rcases step with rfl|rfl <;> simp [branchDirs]
  have raw:=offeredTurn (s:=oneSide h c) (t:=t+1+1) hl br
  have high : (p+(1,1)+b).1+(p+(1,1)+b).2=level (t+1+1) := by
    rcases step with rfl|rfl <;> dsimp [p,pupil,slantNode,t,nodeClock,level] <;> omega
  have right : 1<(p+(1,1)+b).1 := by
    rcases step with rfl|rfl <;> dsimp [p,pupil,slantNode] <;> omega
  have above : ((p+(1,1)+b).1-1)/2<(p+(1,1)+b).2 := by
    rcases step with rfl|rfl <;> dsimp [p,pupil,slantNode] <;> omega
  apply Finset.mem_union_right
  exact (slantAccepted high right above).mpr raw

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Both ordinary and virtual nodes provide the northeast roof link.
A real node may install an edge to an ineligible target. -/
theorem slantNELink {h i j : ℕ} {c : ℤ} (size : nodeClock i j≤2*h)
    (cap : (pupil i j).1+(pupil i j).2<c) (on : Primary.cell i j≠0) :
    mkEdge (pupil i j) (pupil i j+(1,1))∈(run (oneSide h c) (nodeClock i j+1)).edges := by
  let p:=pupil i j
  let T:=nodeClock i j
  by_cases zero : j=0
  · subst j
    let k:=2*i+1
    have a : sideLip h false k=p := by apply Prod.ext <;> dsimp [p,pupil,slantNode,sideLip,k] <;> omega
    have b : sideLip h false (k+1)=p+(1,1) := by apply Prod.ext <;> dsimp [p,pupil,slantNode,sideLip,k] <;> omega
    have wall : mkEdge p (p+(1,1))∈(oneSide h c).walls := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by dsimp [k,nodeClock] at size ⊢; omega),by rw [a,b]⟩
    exact wallsRemain _ _ wall
  · have jp : 0<j := by omega
    have cell:=slantCell h c i j size cap
    rw [nodeValue,if_neg zero] at cell
    have active : p∈points (run (oneSide h c) T) := by
      by_contra off; exact on (cell.symm.trans (if_neg off))
    obtain ⟨u,hl⟩:=point_mem.mp active
    have high : p.1+p.2=level T := by dsimp [p,T,pupil,slantNode,nodeClock,level]; omega
    have step : (1,1)∈slantSteps T := by simp [slantSteps,show T%2=0 by dsimp [T,nodeClock]; omega]
    have raw:=offeredTurn (s:=oneSide h c) (t:=T+1) hl (slantTurns hl high step)
    apply Finset.mem_union_right
    apply (slantAccepted (u:=p) (q:=p+(1,1)) (by dsimp [p,pupil,slantNode,T,nodeClock,level]; omega)
      (by dsimp [p,pupil,slantNode]; omega) (by dsimp [p,pupil,slantNode]; omega)).mpr raw

/-- The virtual lower edge is completed by exactly the scripted north
jet. This covers holes abutting the original south roof. -/
theorem slantVirtualNorth {h i : ℕ} {c : ℤ} (size : nodeClock i 0+2≤2*h)
    (cap : (pupil i 0).1+(pupil i 0).2+2<c) :
    mkEdge (pupil i 0+(1,1)) (pupil i 0+(1,1)+(0,1))∈(run (oneSide h c) (nodeClock i 0+1+1)).edges := by
  let p:=pupil i 0+(1,1)
  let T:=nodeClock i 0+1+1
  have src : ((T:ℤ)-1,(T:ℤ)/2-1)=p := by apply Prod.ext <;> dsimp [T,p,pupil,slantNode,nodeClock] <;> omega
  have dst : ((T:ℤ)-1,(T:ℤ)/2)=p+(0,1) := by apply Prod.ext <;> dsimp [T,p,pupil,slantNode,nodeClock] <;> omega
  have jet : mkEdge p (p+(0,1))∈oneJet h T c := by
    unfold oneJet
    rw [if_pos ⟨by dsimp [T,nodeClock]; omega,size,by dsimp [T,nodeClock]; omega,
      by dsimp [T,pupil,slantNode,nodeClock] at cap ⊢; omega⟩,src,dst]
    exact Finset.mem_singleton_self _
  have raw : mkEdge p (p+(0,1))∈offers (oneSide h c) T (run (oneSide h c) (nodeClock i 0+1)) :=
    Finset.mem_union_right _ jet
  apply Finset.mem_union_right
  apply (slantAccepted (u:=p) (q:=p+(0,1)) (by dsimp [p,pupil,slantNode,nodeClock,level]; omega)
    (by dsimp [p,pupil,slantNode]; omega) (by dsimp [p,pupil,slantNode]; omega)).mpr raw

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def slantPlace (s : Seed) (p : Point) : Point :=
  (2*(s.U:ℤ)+s.V+s.H+2+p.1,(s.U:ℤ)+2*s.V+s.H+p.2)

theorem slantCardinalLink {h i j : ℕ} {c : ℤ} (size : nodeClock i j+2≤2*h)
    (cap : (pupil i j).1+(pupil i j).2+2<c) (on : Primary.cell i j≠0)
    (b : Point) (step : b=(1,0) ∨ b=(0,1)) :
    mkEdge (pupil i j+(1,1)) (pupil i j+(1,1)+b)∈(run (oneSide h c) (nodeClock i j+1+1)).edges := by
  by_cases zero : j=0
  · subst j; rcases step with rfl|rfl
    · let k:=2*i+2
      have a : sideLip h false k=pupil i 0+(1,1) := by
        apply Prod.ext <;> dsimp [pupil,slantNode,sideLip,k] <;> omega
      have b : sideLip h false (k+1)=pupil i 0+(1,1)+(1,0) := by
        apply Prod.ext <;> dsimp [pupil,slantNode,sideLip,k] <;> omega
      apply wallsRemain
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by dsimp [k,nodeClock] at size ⊢; omega),by rw [a,b]⟩
    · exact slantVirtualNorth size cap
  · exact slantForwardLink (by omega) (by omega) cap on b step

theorem slantRearEdge (s : Seed) {h k : ℕ} {c : ℤ} (ik : k<s.H)
    (size : s.r+1≤h)
    (cap : (slantPlace s (k,(s.H:ℤ)-1-k)).1+(slantPlace s (k,(s.H:ℤ)-1-k)).2<c)
    (b : Point) (step : b=(1,0) ∨ b=(0,1)) :
    let p:=slantPlace s (k,(s.H:ℤ)-1-k)
    mkEdge p (p+b)∈(run (oneSide h c) (2*(s.r+1))).edges := by
  dsimp only
  let I:=s.U+k
  let J:=s.V+(s.H-1-k)
  have low : k+(s.H-1-k)+1=s.H := by omega
  have nz:=Primary.rearRow s.h s.u s.v k (s.H-1-k) low
  change Primary.cell I J=Primary.cell s.u s.v at nz
  have eq : pupil I J+(1,1)=slantPlace s (k,(s.H:ℤ)-1-k) := by
    apply Prod.ext <;> dsimp [I,J,pupil,slantNode,slantPlace] <;> omega
  have clock : nodeClock I J+1+1=2*(s.r+1) := by dsimp [I,J,nodeClock,Seed.r]; omega
  have co : (pupil I J).1+(pupil I J).2+2<c := by rw [←eq] at cap; dsimp at cap; omega
  have got:=slantCardinalLink (h:=h) (i:=I) (j:=J) (by omega) co (nz ▸ s.alive) b step
  rw [eq,clock] at got; exact got

/-- All lower and upper staircases of every slant hole, including its
static-floor and scripted-floor corner. -/
theorem slantRoofEdge (s : Seed) {h i : ℕ} {c : ℤ} (low : Bool) (range : i<2*s.H)
    (limit : 2*(s.r+1)+i+1≤2*h)
    (cap : let p:=obLip s.H i; let q:=slantPlace s (if low then p.swap else p); q.1+q.2<c) :
    let f : Point→Point := fun p => if low then p.swap else p
    mkEdge (slantPlace s (f (obLip s.H i))) (slantPlace s (f (obLip s.H (i+1))))∈
      (run (oneSide h c) (2*(s.r+1)+i+1)).edges := by
  let d:=i/2
  let I:=s.U+(if low then s.H else d)
  let J:=s.V+(if low then d else s.H)
  let f : Point→Point := fun p => if low then p.swap else p
  let p:=slantPlace s (f (obLip s.H i))
  let q:=slantPlace s (f (obLip s.H (i+1)))
  have lit:=Primary.lipRows s d (by dsimp [d]; omega)
  have nz : Primary.cell I J≠0 := by
    have row : I+J=s.r+d := by cases low <;> dsimp [I,J,Seed.r] <;> omega
    unfold Primary.cell
    rw [row]
    cases low
    · rw [show (I:ℤ)-J=s.y+d by dsimp [I,J,Seed.y]; omega]; exact lit.1
    · rw [show (I:ℤ)-J=s.y+2*s.H-d by dsimp [I,J,Seed.y]; omega]; exact lit.2
  have T : nodeClock I J=2*(s.r+d+1) := by cases low <;> dsimp [I,J,nodeClock,Seed.r] <;> omega
  change mkEdge p q∈_
  change p.1+p.2<c at cap
  by_cases even : i%2=0
  · have pe : pupil I J=p := by
      cases low <;> apply Prod.ext <;> dsimp [p,f,d,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have qe : pupil I J+(1,1)=q := by
      cases low <;> apply Prod.ext <;> dsimp [q,f,d,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have time : nodeClock I J+1=2*(s.r+1)+i+1 := by dsimp [d] at T; omega
    have got:=slantNELink (h:=h) (by omega : nodeClock I J≤2*h) (by rwa [pe]) nz
    rwa [qe,pe,time] at got
  · let b : Point := if low then (0,1) else (1,0)
    have pe : pupil I J+(1,1)=p := by
      cases low <;> apply Prod.ext <;> dsimp [p,f,d,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have qe : pupil I J+(1,1)+b=q := by
      cases low <;> apply Prod.ext <;> dsimp [q,f,d,b,I,J,pupil,slantNode,slantPlace,obLip] <;> omega
    have time : nodeClock I J+1+1=2*(s.r+1)+i+1 := by dsimp [d] at T; omega
    have co : (pupil I J).1+(pupil I J).2+2<c := by rw [←pe] at cap; dsimp at cap; omega
    have got:=slantCardinalLink (h:=h) (by omega : nodeClock I J+2≤2*h) co nz b (by cases low <;> simp [b])
    rwa [qe,pe,time] at got

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantAddressesFacts
end SlantAddressesFacts
open SlantAddressesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def SlantPocket (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ w, obInside s.H w ∧ slantPlace s w=p

def SlantPocketOrRim (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ w, (obInside s.H w ∨ obVertex s.H w) ∧ slantPlace s w=p

private theorem SlantAddressesFacts.lipCoords {i j : ℕ} (lip : Lip i j) :
    i=lip.toSeed.U+lip.d ∧ j=lip.toSeed.V+lip.toSeed.H ∧ lip.toSeed.r=lip.start := by
  obtain ⟨n,u,v,d,b,ix,jy,seed⟩:=lip
  dsimp [Lip.toSeed,Seed.U,Seed.V,Seed.H,Seed.r,Lip.start,Lip.half] at *
  rw [pow_succ]
  constructor
  · rw [ix]; ring
  · constructor
    · rw [jy]; ring
    · ring

theorem slantInsideAddress {i j k : ℕ} (ip : 0 < i) (jp : 0<j) (live : Primary.cell i j≠0)
    (prior : Primary.cell (i-1) j≠0) (early : i+j<2^k) :
    SlantPocketOrRim k (pupil i j+(1,-1)) := by
  obtain ⟨l⟩:=locate ip jp live prior
  let s:=l.toSeed
  have args:=lipCoords l
  have place : i=s.U+l.d ∧ j=s.V+s.H := ⟨args.1,args.2.1⟩
  have small : 0<l.d ∧ l.d<s.H := l.inner
  refine ⟨s,by omega,by rw [show s.r=l.start from args.2.2]; exact finishesBy l early,
    (2*(l.d:ℤ)+1,(s.H:ℤ)+l.d-1),?_,?_⟩
  · change obInside (s.H:ℤ) _ ∨ obVertex (s.H:ℤ) _
    dsimp [obInside,obVertex,obRim]; omega
  · apply Prod.ext <;> dsimp [slantPlace,pupil,slantNode] <;> omega
theorem slantMirrorPocket {k : ℕ} {p : Point} (inside : SlantPocketOrRim k p) :
    SlantPocketOrRim k (p.2+2,p.1-2) := by
  obtain ⟨s,sz,ending,w,what,rfl⟩:=inside
  have clock : s.swap.r=s.r := by change s.V+s.U+s.H=s.U+s.V+s.H; omega
  refine ⟨s.swap,sz,by rwa [clock],w.swap,?_,?_⟩
  · change obInside (s.H:ℤ) w.swap ∨ obVertex (s.H:ℤ) w.swap
    rcases w with ⟨x,y⟩; dsimp [obInside,obVertex,obRim] at what ⊢; omega
  · change ((2*(s.V:ℤ)+s.U+s.H+2+w.2),(s.V:ℤ)+2*s.U+s.H+w.1)=_
    apply Prod.ext <;> dsimp [slantPlace] <;> omega

theorem slantInsideAddressMirror {i j k : ℕ} (ip : 0 < i) (jp : 0<j) (live : Primary.cell i j≠0)
    (prior : Primary.cell i (j-1)≠0) (early : i+j<2^k) :
    SlantPocketOrRim k (pupil i j+(-1,1)) := by
  have A:=slantInsideAddress jp ip (cellSwap _ _ ▸ live) (cellSwap _ _ ▸ prior) (by omega : j+i<2^k)
  have B:=slantMirrorPocket A
  convert B using 1
  apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- The rising wall of a slant hole is physically installed whenever its
lower endpoint survives the cut. The opposite diagonal can never install. -/
theorem slantDiagonalBorn (s : Seed) {h : ℕ} {c : ℤ} {a b : Point}
    (wall : obDiagonal s.H a b) (range : c≤3*(h:ℤ))
    (cap : (slantPlace s a).1+(slantPlace s a).2<c) :
    ∃ t, mkEdge (slantPlace s a) (slantPlace s b)∈(run (oneSide h c) t).edges := by
  obtain ⟨x,y⟩:=a; obtain ⟨X,Y⟩:=b
  have use (i j : ℕ) (pe : pupil i j=slantPlace s (x,y)) (next : X=x+1 ∧ Y=y+1)
      (bit : Primary.cell i j≠0) :
      ∃ t, mkEdge (slantPlace s (x,y)) (slantPlace s (X,Y))∈(run (oneSide h c) t).edges := by
    have co : (pupil i j).1+(pupil i j).2<c := by rwa [pe]
    have stop : nodeClock i j≤2*h := by dsimp [pupil,slantNode,nodeClock] at co ⊢; omega
    have qe : pupil i j+(1,1)=slantPlace s (X,Y) := by
      rw [pe]; apply Prod.ext <;> dsimp [slantPlace] <;> omega
    refine ⟨nodeClock i j+1,?_⟩
    have edge:=slantNELink stop co bit
    rwa [qe,pe] at edge
  rcases wall with front|front
  · change 0≤x ∧ x<2*(s.H:ℤ) ∧ x%2=0 ∧ y=s.H+x/2 ∧ X=x+1 ∧ Y=y+1 at front
    let d:=(x/2).toNat
    have di : (d:ℤ)=x/2 := Int.toNat_of_nonneg (by omega)
    have row:=lipRows s d (by omega)
    apply use (s.U+d) (s.V+s.H) (by apply Prod.ext <;> dsimp [pupil,slantNode,slantPlace] <;> omega) (by omega)
    unfold Primary.cell
    rw [show s.U+d+(s.V+s.H)=s.r+d by dsimp [Seed.r]; omega,
      show ((s.U+d:ℕ):ℤ)-((s.V+s.H:ℕ):ℤ)=s.y+d by dsimp [Seed.y]; omega]; exact row.1
  · change 0≤y ∧ y<2*(s.H:ℤ) ∧ y%2=0 ∧ x=s.H+y/2 ∧ Y=y+1 ∧ X=x+1 at front
    let d:=(y/2).toNat
    have di : (d:ℤ)=y/2 := Int.toNat_of_nonneg (by omega)
    have row:=lipRows s d (by omega)
    apply use (s.U+s.H) (s.V+d) (by apply Prod.ext <;> dsimp [pupil,slantNode,slantPlace] <;> omega) (by omega)
    unfold Primary.cell
    rw [show s.U+s.H+(s.V+d)=s.r+d by dsimp [Seed.r]; omega,
      show ((s.U+s.H:ℕ):ℤ)-((s.V+d:ℕ):ℤ)=s.y+2*s.H-d by dsimp [Seed.y]; omega]; exact row.2

theorem slantEntryFromRim (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (range : c≤3*(h:ℤ)) (inside : obInside s.H q) (adj : Adjacent p q)
    (pc : (slantPlace s p).1+(slantPlace s p).2<c)
    (qc : (slantPlace s q).1+(slantPlace s q).2<c)
    (acceptedEdge : mkEdge (slantPlace s p) (slantPlace s q)∈
      accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    obInside s.H p ∨ obVertex s.H p := by
  by_cases inner : obInside s.H p
  · exact Or.inl inner
  right
  by_contra outside
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  obtain ⟨xx,yy,which⟩:=(obBarrier (by omega) inside inner adj).resolve_left outside
  have diag : isDiag (mkEdge (slantPlace s p) (slantPlace s q))=true := by
    simp only [slantPlace,diag_mk,Bool.and_eq_true,bne_iff_ne]; exact ⟨by omega,by omega⟩
  have ex (n : ℕ):=Oblique.noFuture (k:=n) acceptedEdge diag
  have order {a b : Point} (wall : obDiagonal s.H a b) : a.1≤b.1 ∧ a.2≤b.2 := by
    rcases wall with w|w <;> dsimp [roofDiagonal] at w <;> omega
  rcases which with w|w
  · have o:=order w
    obtain ⟨n,edge⟩:=slantDiagonalBorn s w range (by dsimp [slantPlace] at pc qc o ⊢; omega)
    apply @ex n; rw [opp_mk]; exact edge
  · have o:=order w
    obtain ⟨n,edge⟩:=slantDiagonalBorn s w range (by dsimp [slantPlace] at pc qc o ⊢; omega)
    apply @ex n; rw [opp_mk,mk_swap]; exact edge

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem slantVertexBorn (s : Seed) {h : ℕ} {c : ℤ} {w : Point}
    (range : c≤3*(h:ℤ)) (cap : (slantPlace s w).1+(slantPlace s w).2<c)
    (wall : obVertex s.H w) : ∃ t, (slantPlace s w).1+(slantPlace s w).2=level t ∧
      slantPlace s w∈vertices (run (oneSide h c) t).edges := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  let S:=2*(s.r+1)
  have top (t : ℕ) (a : level t<c) : t≤2*h := by unfold level at a; omega
  have lowerRear (z : Point) (z0 : 0≤z.1 ∧ 0≤z.2) (sum : z.1+z.2=s.H-1)
      (cut : (slantPlace s z).1+(slantPlace s z).2<c) :
      slantPlace s z∈vertices (run (oneSide h c) (S-1)).edges := by
    let k:=z.1.toNat
    have kk : (k:ℤ)=z.1 := Int.toNat_of_nonneg z0.1
    let I:=s.U+k
    let J:=s.V+(s.H-1-k)
    have ik : k+(s.H-1-k)+1=s.H := by omega
    have coeff:=rearRow s.h s.u s.v k (s.H-1-k) ik
    change Primary.cell I J=Primary.cell s.u s.v at coeff
    have pe : pupil I J+(1,1)=slantPlace s z := by
      apply Prod.ext <;> dsimp [I,J,pupil,slantNode,slantPlace] <;> omega
    have time : nodeClock I J+1=S-1 := by dsimp [I,J,nodeClock,S,Seed.r]; omega
    have low : (pupil I J).1+(pupil I J).2<c := by rw [←pe] at cut; dsimp at cut; omega
    have stop : nodeClock I J≤2*h := by dsimp [pupil,slantNode,nodeClock] at low ⊢; omega
    have seen:=(bothVertices (slantNELink stop low (coeff ▸ s.alive))).2
    rwa [pe,time] at seen
  have upperRear (z : Point) (z0 : 0≤z.1 ∧ 0≤z.2) (sum : z.1+z.2=s.H)
      (cut : (slantPlace s z).1+(slantPlace s z).2<c) :
      slantPlace s z∈vertices (run (oneSide h c) S).edges := by
    have height : (slantPlace s z).1+(slantPlace s z).2=level S := by dsimp [S,slantPlace,level,Seed.r]; omega
    have stop : s.r+1≤h := by have lim:=top S (height ▸ cut); dsimp [S] at lim; omega
    have pred : ∃ k : ℕ, ∃ b : Point, k<s.H ∧ (b=(1,0) ∨ b=(0,1)) ∧
        ((k:ℤ),(s.H:ℤ)-1-k)+b=z := by
      by_cases zero : z.1=0
      · exact ⟨0,(0,1),hp,Or.inr rfl,by apply Prod.ext <;> dsimp <;> omega⟩
      · let k:=(z.1-1).toNat
        have kv : (k:ℤ)=z.1-1 := Int.toNat_of_nonneg (by omega)
        exact ⟨k,(1,0),by omega,Or.inl rfl,by apply Prod.ext <;> dsimp <;> omega⟩
    obtain ⟨k,b,small,dir,eq⟩:=pred
    let p : Point := (k,(s.H:ℤ)-1-k)
    have shifted : slantPlace s p+b=slantPlace s z := by
      rw [←eq]; apply Prod.ext <;> dsimp [slantPlace,p] <;> ring
    have sub : (slantPlace s p).1+(slantPlace s p).2<c := by
      rw [←shifted] at cut; rcases dir with rfl|rfl <;> dsimp at cut <;> omega
    have edge:=slantRearEdge (h:=h) s small stop sub b dir
    exact shifted ▸ (bothVertices edge).2
  rcases wall with ⟨x,y,row|row⟩|roof|roof
  · exact ⟨S-1,by dsimp [S,slantPlace,level,Seed.r]; omega,lowerRear w ⟨x,y⟩ row cap⟩
  · exact ⟨S,by dsimp [S,slantPlace,level,Seed.r]; omega,upperRear w ⟨x,y⟩ row cap⟩
  case inr.inl =>
    let i:=w.1.toNat
    have ii : (i:ℤ)=w.1 := Int.toNat_of_nonneg roof.1
    have wh : obLip s.H i=w := by apply Prod.ext <;> dsimp [obLip,obRim] at roof ⊢ <;> omega
    by_cases zero : i=0
    · exact ⟨S,by dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega,
        upperRear w (by dsimp [obRim] at roof; omega) (by dsimp [obRim] at roof; omega) cap⟩
    · have hh : (slantPlace s w).1+(slantPlace s w).2=level (S+i) := by
        dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega
      have bound : S+i≤2*h := top _ (hh ▸ cap)
      have cur : i-1+1=i := by omega
      have co : (slantPlace s (obLip s.H (i-1))).1+(slantPlace s (obLip s.H (i-1))).2<c := by
        dsimp [slantPlace,obLip,obRim] at cap roof ⊢; omega
      have e:=slantRoofEdge (h:=h) (i:=i-1) (c:=c) s false (by dsimp [obRim] at roof; omega)
        (by dsimp [S] at bound; omega) co
      dsimp only [Bool.false_eq_true,if_false] at e
      rw [cur,wh,show 2*(s.r+1)+(i-1)+1=S+i by dsimp [S]; omega] at e
      exact ⟨S+i,hh,(bothVertices e).2⟩
  case inr.inr =>
    let i:=w.2.toNat
    have ii : (i:ℤ)=w.2 := Int.toNat_of_nonneg roof.1
    have wh : (obLip s.H i).swap=w := by apply Prod.ext <;> dsimp [obLip,obRim] at roof ⊢ <;> omega
    by_cases zero : i=0
    · exact ⟨S,by dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega,
        upperRear w (by dsimp [obRim] at roof; omega) (by dsimp [obRim] at roof; omega) cap⟩
    · have hh : (slantPlace s w).1+(slantPlace s w).2=level (S+i) := by
        dsimp [S,slantPlace,level,Seed.r,obRim] at roof ⊢; omega
      have bound : S+i≤2*h := top _ (hh ▸ cap)
      have cur : i-1+1=i := by omega
      have co : (slantPlace s (obLip s.H (i-1)).swap).1+(slantPlace s (obLip s.H (i-1)).swap).2<c := by
        dsimp [slantPlace,obLip,obRim] at cap roof ⊢; omega
      have e:=slantRoofEdge (h:=h) (i:=i-1) (c:=c) s true (by dsimp [obRim] at roof; omega)
        (by dsimp [S] at bound; omega) co
      dsimp only [if_true] at e
      rw [cur,wh,show 2*(s.r+1)+(i-1)+1=S+i by dsimp [S]; omega] at e
      exact ⟨S+i,hh,(bothVertices e).2⟩

theorem slantKeepsDelayed (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (range : c≤3*(h:ℤ)) (in0 : obInside s.H p) (adj : Adjacent q p)
    (pc : (slantPlace s p).1+(slantPlace s p).2<c) (qc : (slantPlace s q).1+(slantPlace s q).2<c)
    (edge : mkEdge (slantPlace s p) (slantPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (tip : (slantPlace s q,u)∈(run (oneSide h c) (t+1)).live)
    (lag : (slantPlace s q).1+(slantPlace s q).2<level (t+1)) : obInside s.H q := by
  rcases slantEntryFromRim s range in0 adj qc pc (mk_swap _ _ ▸ edge) with done|wall
  · exact done
  obtain ⟨n,l,seen⟩:=slantVertexBorn s range qc wall
  have eq:=slantWallClock (a:=n) l seen tip
  rw [eq] at lag; omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem replaceArrival {s : Script} {earlier added : Finset Edge} {p u w : Point}
    (some : (p,w)∈arrivals s earlier added) (neighbor : u∈neighbors added p) :
    (p,u)∈arrivals s earlier added := by
  obtain ⟨old,ok,one,_⟩:=memArrivals.mp some
  exact memArrivals.mpr ⟨old,ok,one,neighbor⟩

/-- An odd-clock north site with a live incoming diagonal source has this
precise incoming record. Both bit tests and the clip concern actual sites. -/
theorem northOddFrom {h : ℕ} {c : ℤ} (size : 2≤h) (start : 5<c) (n : ℕ)
    (stop : n+2≤h) (x d : ℤ) (unit : d=1 ∨ d= -1) (right : 1<x)
    (source : 1<x-d) (cap : x+3+2*(n:ℤ)<c)
    (now : pascal (n+3) (x-1)≠0) (before : pascal (n+2) (x-d-1)≠0) :
    ((x,3+2*(n:ℤ)),(x-d,2+2*(n:ℤ)))∈(run (oneSide h c) (4+2*n+1)).live := by
  let t:=4+2*n
  let q:=northSite (t+1) x
  let p:=northSite t (x-d)
  have cap' : x-d+2+2*(n:ℤ)<c := by omega
  have earlier:=northEvenRecord size start n stop (x-d) source cap' before
  have pe : p=(x-d,2+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [p,northSite,t] <;> omega
  have qe : q=(x,3+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [q,northSite,t] <;> omega
  have active : q∈points (run (oneSide h c) (t+1)) := by
    by_contra off
    exact now ((northOddSigned size start n stop x right cap).symm.trans (if_neg off))
  have step : q-p∈northSteps t := by
    have ev : t%2=0 := by dsimp [t]; omega
    rcases unit with rfl|rfl <;> simp [northSteps,ev,Prod.ext_iff,q,p,northSite,t]
  obtain ⟨w,live⟩:=point_mem.mp active
  have bound:=(allTips _ _ _ _ _ live).1.1
  have nbr:= (northNeighbor (h:=h) (c:=c) (t:=t) (q:=q) (u:=p) (by dsimp [t]; omega)
    (by dsimp [q,northSite]; omega) right (by dsimp [q,northSite] at bound ⊢; omega)).mpr
      ⟨pe ▸ point_mem.mpr ⟨_,earlier⟩,step⟩
  have result : (q,p)∈(run (oneSide h c) (t+1)).live := replaceArrival live nbr
  simpa only [qe,pe] using result

/-- Two endpoints of a new face may have been touched at the last step,
but no installed segment can join them unless it was static: every
dynamic segment has an endpoint strictly behind that new supporting line. -/
theorem lastEdgeBehind {h t : ℕ} {c : ℤ} {p q : Point}
    (edge : mkEdge p q∈(run (oneSide h c) (t+1)).edges) :
    (p.1≤1 ∧ q.1≤1) ∨ (onLip p ∧ onLip q) ∨
    (p.2≤(t:ℤ)-2 ∧ p.1+p.2≤level t) ∨ (q.2≤(t:ℤ)-2 ∧ q.1+q.2≤level t) := by
  rcases Finset.mem_union.mp edge with old|added
  · rcases oldSegment old with rear|roof|both
    · exact Or.inl rear
    · exact Or.inr (Or.inl roof)
    · exact Or.inr (Or.inr (Or.inl both.1.2))
  · obtain ⟨hf,_⟩:=Finset.mem_filter.mp added
    obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
    obtain ⟨a,b,eq,_,bound,_⟩:=offerOrigin (liveColor h c t) raw
    rcases in_mk_edge eq with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact Or.inr (Or.inr (Or.inl bound))
    · exact Or.inr (Or.inr (Or.inr bound))
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- All allowed off-leading inputs to a positive row of the slant
gasket, including the forced lower lip. The predecessor address supplies
the direction in the actual incoming record. -/
theorem slantEvenFrom {h i j : ℕ} {c : ℤ} (jp : 0<j)
    (size : nodeClock i j≤2*h) (cap : (pupil i j).1+(pupil i j).2<c)
    (on : Primary.cell i j≠0) (d : Point)
    (parent : (d=(1,0) ∧ 0 < i ∧ Primary.cell (i-1) j≠0) ∨
      (d=(0,1) ∧ Primary.cell i (j-1)≠0)) :
    (pupil i j,pupil i j-d)∈(run (oneSide h c) (nodeClock i j)).live := by
  let p:=pupil i j
  let T:=nodeClock i j
  let t:=T-1
  have back : t+1=T := by dsimp [t,T,nodeClock]; omega
  have odd : t%2≠0 := by dsimp [t,T,nodeClock]; omega
  have sz : 4≤T := by dsimp [T,nodeClock]; omega
  have high : p.1+p.2=level (t+1) := by rw [back]; dsimp [p,T,pupil,slantNode,nodeClock,level]; omega
  have right : 1<p.1 := by dsimp [p,pupil,slantNode]; omega
  have above : (p.1-1)/2<p.2 := by dsimp [p,pupil,slantNode]; omega
  have active : p∈points (run (oneSide h c) (t+1)) := by
    rw [back]
    by_contra off
    have cell:= slantCell h c i j size cap
    rw [nodeValue,if_neg (by omega)] at cell
    exact on (cell.symm.trans (if_neg off))
  obtain ⟨v,live⟩:=point_mem.mp active
  have nbr : p-d∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) p := by
    apply (slantNeighbor high right above).mpr
    rcases parent with ⟨rfl,ip,lit⟩|⟨rfl,lit⟩
    · left
      have old:=slantOddRecord (h:=h) (i:=i-1) (j:=j) (c:=c) jp
        (by dsimp [nodeClock] at size ⊢; omega)
        (by dsimp [pupil,slantNode] at cap ⊢; omega) lit
      have tm : nodeClock (i-1) j+1=t := by dsimp [nodeClock,t,T]; omega
      have pe : pupil (i-1) j+(1,1)=p-(1,0) := by
        apply Prod.ext <;> dsimp [p,pupil,slantNode] <;> omega
      rw [tm,pe] at old
      exact ⟨point_mem.mpr ⟨_,old⟩,by simp [slantSteps,odd]⟩
    · by_cases first : j=1
      · right
        subst j
        have je : oneJet h (t+1) c={mkEdge ((T:ℤ)-1,(T:ℤ)/2-1) ((T:ℤ)-1,(T:ℤ)/2)} := by
          rw [back]; unfold oneJet
          rw [if_pos ⟨sz,size,by dsimp [T,nodeClock]; omega,by dsimp [T,nodeClock,pupil,slantNode] at cap ⊢; omega⟩]
        have a : p-(0,1)=((T:ℤ)-1,(T:ℤ)/2-1) := by
          apply Prod.ext <;> dsimp [p,pupil,slantNode,T,nodeClock] <;> omega
        have b : p=((T:ℤ)-1,(T:ℤ)/2) := by
          apply Prod.ext <;> dsimp [p,pupil,slantNode,T,nodeClock] <;> omega
        rw [je,Finset.mem_singleton,a,b]
      · left
        have old:=slantOddRecord (h:=h) (i:=i) (j:=j-1) (c:=c) (by omega)
          (by dsimp [nodeClock] at size ⊢; omega)
          (by dsimp [pupil,slantNode] at cap ⊢; omega) lit
        have tm : nodeClock i (j-1)+1=t := by dsimp [nodeClock,t,T]; omega
        have pe : pupil i (j-1)+(1,1)=p-(0,1) := by
          apply Prod.ext <;> dsimp [p,pupil,slantNode] <;> omega
        rw [tm,pe] at old
        exact ⟨point_mem.mpr ⟨_,old⟩,by simp [slantSteps,odd]⟩
  have hl : (p,p-d)∈(run (oneSide h c) (t+1)).live := replaceArrival live nbr
  simpa only [back] using hl
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantCoverageFacts
end SlantCoverageFacts
open SlantCoverageFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

private theorem SlantCoverageFacts.axisBit (j : ℕ) : Primary.cell j 0=1 := by
  induction j using Nat.strong_induction_on with
  | h j old =>
    by_cases zero : j=0
    · subst j; rfl
    · have step : Primary.cell j 0=Primary.cell (j/2) 0 := stripEven j 0
      exact step.trans (old (j/2) (by omega))

private theorem SlantCoverageFacts.cellParents {i j : ℕ} (ip : 0 < i) (jp : 0 < j) (on : Primary.cell i j≠0) :
    Primary.cell (i-1) j≠0 ∨ Primary.cell i (j-1)≠0 := by
  have recu : Primary.cell i j=Primary.cell (i-1) j+Primary.cell i (j-1) := by
    unfold Primary.cell
    rw [show i+j=(i+j-1)+1 by omega]
    change pascal (i+j-1) (_-1)+pascal (i+j-1) (_+1)=_
    congr 1 <;> congr 1 <;> omega
  by_contra! both
  exact on (by rw [recu,both.1,both.2,add_zero])

private theorem SlantCoverageFacts.sameIncoming {s : Script} {T : ℕ} {p u v : Point} (pos : 0<T)
    (a : (p,u)∈(run s T).live) (b : (p,v)∈(run s T).live) : u=v := by
  cases T with
  | zero => omega
  | succ t =>
    obtain ⟨_,_,one,m⟩:=memArrivals.mp a
    obtain ⟨_,_,_,m'⟩:=memArrivals.mp b
    obtain ⟨w,eq⟩:=Finset.card_eq_one.mp one
    rw [eq,Finset.mem_singleton] at m m'; exact m.trans m'.symm

theorem removeSlantRim {h k t : ℕ} {c : ℤ} {p v : Point} (range : c≤3*(h:ℤ))
    (cap : p.1+p.2<c) (live : (p,v)∈(run (oneSide h c) t).live) (lag : p.1+p.2<level t)
    (whereAt : SlantPocketOrRim k p) : SlantPocket k p := by
  obtain ⟨s,big,done,w,inw|rim,rfl⟩:=whereAt
  · exact ⟨s,big,done,w,inw,rfl⟩
  · obtain ⟨n,lev,seen⟩:=slantVertexBorn s range cap rim
    have eq:=slantWallClock (a:=n) lev seen live
    rw [eq] at lag; exact False.elim (by omega)

/-- Every off-leading departure from a live even deep slant face is
placed in a definite canonical pocket unless it still lies on the north
face. The actual successor tip excludes the far corner of that pocket. -/
theorem slantLeavesIntoRoom {h r k : ℕ} {c : ℤ} {p u q v : Point}
    (size : r≤h) (early : r≤2^k) (range : c≤3*(h:ℤ))
    (live : (p,u)∈(run (oneSide h c) (2*r)).live) (high : p.1+p.2=level (2*r))
    (br : q-p∈branchDirs (p.1-u.1,p.2-u.2)) (next : (q,v)∈(run (oneSide h c) (2*r+1)).live)
    (northLag : q.2<((2*r+1:ℕ):ℤ)-2) (slantLag : q.1+q.2<level (2*r+1)) :
    SlantPocket k q := by
  obtain ⟨i,j,jp,T,loc,on⟩:=slantAddress size high live
  have cap : p.1+p.2<c := by
    cases n : 2*r with
    | zero => rw [n] at live; simp [run,initial,oneSide] at live
    | succ a => rw [n] at live; simpa [oneSide,insideCap] using (memArrivals.mp live).2.1
  have qc : q.1+q.2<c := by simpa [oneSide,insideCap] using (memArrivals.mp next).2.1
  have er : i+j<2^k := by dsimp [nodeClock] at T; omega
  have parent (d : Point) (pr : (d=(1,0) ∧ 0 < i ∧ Primary.cell (i-1) j≠0) ∨
      (d=(0,1) ∧ Primary.cell i (j-1)≠0)) : u=p-d := by
    have recd:=slantEvenFrom (h:=h) jp (by omega) (by rwa [loc]) on d pr
    rw [loc,T] at recd
    exact sameIncoming (by dsimp [nodeClock] at T; omega) live recd
  have horizontal (ip : 0 < i) (pr : Primary.cell (i-1) j≠0) : SlantPocketOrRim k q := by
    have inc:=parent (1,0) (Or.inl ⟨rfl,ip,pr⟩)
    rw [inc] at br
    have head : q=p+(1,-1) := by
      simp [branchDirs,Prod.ext_iff] at br
      apply Prod.ext <;> dsimp <;> unfold level at high slantLag <;> omega
    rw [head,←loc]; exact slantInsideAddress ip jp on pr er
  have vertical (pr : Primary.cell i (j-1)≠0) : SlantPocketOrRim k q := by
    have inc:=parent (0,1) (Or.inr ⟨rfl,pr⟩)
    rw [inc] at br
    have head : q=p+(-1,1) := by
      simp [branchDirs,Prod.ext_iff] at br
      apply Prod.ext <;> dsimp <;> unfold level at high slantLag <;> omega
    by_cases ip : 0 < i
    · rw [head,←loc]; exact slantInsideAddressMirror ip jp on pr er
    · have byy:=congrArg Prod.snd loc
      have qy:=congrArg Prod.snd head
      dsimp [pupil,slantNode] at byy qy
      dsimp [nodeClock] at T
      exact False.elim (by omega)
  apply removeSlantRim range qc next slantLag
  by_cases ip : 0 < i
  · rcases cellParents ip jp on with west|south
    · exact horizontal ip west
    · exact vertical south
  · have z : i=0 := by omega
    apply vertical
    rw [z,cellSwap,axisBit]; exact one_ne_zero

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Behind the slant face, the unique incoming edge came from an active
parent at the preceding clock. Every scripted jet ends exactly on the face. -/
theorem parentOfDelayed {h t : ℕ} {c : ℤ} {q p : Point}
    (live : (q,p)∈(run (oneSide h c) (t+1)).live) (lag : q.1+q.2<level (t+1)) :
    ∃ u, (p,u)∈(run (oneSide h c) t).live ∧ q-p∈branchDirs (p.1-u.1,p.2-u.2) ∧
      mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) ∧ Adjacent q p := by
  obtain ⟨absent,_,_,neighbor⟩:=memArrivals.mp live
  obtain ⟨e,hit,ends⟩:=(neighbor_iff _ _ _).mp neighbor
  obtain ⟨hf,_⟩:=Finset.mem_filter.mp hit
  obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
  have canon : mkEdge e.1 e.2=e := by
    obtain ⟨v,w,rfl,_⟩:=offerOrigin (liveColor h c t) raw
    exact canon_mk _ _
  have edge : mkEdge p q=e := by
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · rw [←a,←b,mk_swap]; exact canon
    · rw [←a,←b]; exact canon
  rw [←edge] at hit raw
  rcases Finset.mem_union.mp raw with launch|jet
  · obtain ⟨⟨v,u⟩,active,br⟩:=Finset.mem_biUnion.mp launch
    obtain ⟨b,dir,eq⟩:=Finset.mem_image.mp br
    change mkEdge v (v+b)=mkEdge p q at eq
    have pv:=liveOld (s:=oneSide h c) rfl active
    rcases in_mk_edge eq with ⟨rfl,child⟩|⟨rfl,_⟩
    · have diff : q-v=b := by rw [←child]; abel
      rw [←diff] at dir
      have hd:= (allTips _ _ _ _ _ live).2
      refine ⟨u,active,List.mem_toFinset.mp dir,hit,?_⟩
      unfold heading at hd; unfold Adjacent; split at hd <;> omega
    · exact False.elim (absent pv)
  · change mkEdge p q∈oneJet h (t+1) c at jet
    unfold oneJet at jet
    split at jet
    next active =>
      have eq:=Finset.mem_singleton.mp jet
      rcases in_mk_edge eq with ⟨_,qr⟩|⟨_,qr⟩
      · rw [qr] at lag; dsimp [level] at lag; omega
      · apply False.elim; apply absent
        rw [qr]
        obtain ⟨e,m,v⟩:=Finset.mem_biUnion.mp (jetSource (c:=c) active.1 active.2.1)
        exact Finset.mem_biUnion.mpr ⟨e,wallsRemain _ _ m,v⟩
    next => simp at jet

theorem northEvenCannotLag {h t : ℕ} {c : ℤ} {p u q : Point} (ev : t%2=0)
    (live : (p,u)∈(run (oneSide h c) t).live) (top : p.2=(t:ℤ)-2)
    (turn : q-p∈branchDirs (p.1-u.1,p.2-u.2)) : q.2=(t:ℤ)-1 := by
  have dy:=topDirection live top
  have hd:=(allTips _ _ _ _ _ live).2
  rw [heading,if_pos ev] at hd
  have dx : p.1-u.1=0 := by omega
  simp [branchDirs,dx,dy,Prod.ext_iff] at turn; omega

theorem slantOddCannotLag {h t : ℕ} {c : ℤ} {p u q : Point} (odd : t%2≠0)
    (live : (p,u)∈(run (oneSide h c) t).live) (high : p.1+p.2=level t)
    (turn : q-p∈branchDirs (p.1-u.1,p.2-u.2)) : q.1+q.2=level (t+1) := by
  cases t with
  | zero => contradiction
  | succ t =>
    have dir:=(maximalHeading (allTips _ _ _ _ _ live).2 (oldEnd live).2 high).2
    have ev : t%2=0 := by omega
    simp only [slantSteps,if_pos ev,Finset.mem_singleton] at dir
    have dx:=congrArg Prod.fst dir; have dy:=congrArg Prod.snd dir
    change p.1-u.1=1 at dx; change p.2-u.2=1 at dy
    simp [branchDirs,dx,dy,Prod.ext_iff] at turn
    unfold level at high ⊢; omega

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
@[simp] theorem reflInj {H : ℤ} {e f : Edge} : refl H e=refl H f ↔ e=f :=
  ⟨fun h => by simpa using congrArg (refl H) h,congrArg _⟩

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
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
theorem acceptedOffer {s : Script} {t : ℕ} {z : State} {e : Edge} (m : e∈accepted s t z) :
    e∈offers s t z := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
end ToothpickGrowth.Room.Frozen.Mirror
end

section

namespace ToothpickGrowth.Room.Frozen.Mirror
namespace MirrorHalfFacts
end MirrorHalfFacts
open MirrorHalfFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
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
end ToothpickGrowth.Room.Frozen.Mirror
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace HorizontalHalfFacts
end HorizontalHalfFacts
open HorizontalHalfFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def NoAxis (H : ℤ) (S : Finset (Point×Point)) : Prop := ∀ p u, (p,u)∈S → p.2≠H
def NoAlong (H : ℤ) (S : Finset Edge) : Prop := ∀ e∈S, ¬(e.1.2=H ∧ e.2.2=H)

theorem noAxis {s : Script} {H : ℤ} (symm : Symmetric H s) (seed : NoAxis H s.seeds)
    (jets : ∀ t, NoAlong H (s.jetsAt t)) (t : ℕ) : NoAxis H (run s t).live := by
  induction t with
  | zero => exact seed
  | succ t ih =>
    intro p u rec on
    let z := run s t
    let A := accepted s (t+1) z
    have live := memArrivals.mp rec
    have pair : u∈neighbors A p := live.2.2.2
    have one : (neighbors A p).card=1 := live.2.2.1
    have sym : Edges H A := addSym symm _ (runSym symm t).1 (runSym symm t).2
    have self : point H p=p := by apply Prod.ext <;> dsimp [point] <;> omega
    have mirror := (star sym p u).mpr pair
    rw [self] at mirror
    obtain ⟨v,only⟩ := Finset.card_eq_one.mp one
    have same : point H u=u := by
      rw [only,Finset.mem_singleton] at pair mirror; exact mirror.trans pair.symm
    have uy : u.2=H := by have h:=congrArg Prod.snd same; dsimp [point] at h; omega
    obtain ⟨e,hit,ends⟩ := (neighbor_iff _ _ _).mp pair
    have line : e.1.2=H ∧ e.2.2=H := by
      rcases ends with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> omega
    have free := (Finset.mem_filter.mp hit).1
    have offer := (Finset.mem_filter.mp free).1
    rcases Finset.mem_union.mp offer with dyn|jet
    · obtain ⟨⟨w,r⟩,prev,branch⟩ := Finset.mem_biUnion.mp dyn
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp branch
      rcases mk_cases w (w.1+b.1,w.2+b.2) with m|m <;> rw [m] at line
      · exact ih w r prev line.1
      · exact ih w r prev line.2
    · exact jets _ _ jet line

def visible (H : ℤ) (e : Edge) : Prop := e.1.2<H ∨ e.2.2<H
instance (H : ℤ) (e : Edge) : Decidable (visible H e) := by unfold visible; infer_instance

@[simp] theorem visibleMk {H : ℤ} {p q : Point} :
    visible H (mkEdge p q) ↔ p.2<H ∨ q.2<H := by
  rcases mk_cases p q with h|h <;> rw [h] <;> dsimp [visible] <;> tauto

@[simp] theorem visibleOpp (H : ℤ) (e : Edge) : visible H (oppDiag e) ↔ visible H e := by
  unfold oppDiag; rw [visibleMk]; exact or_comm

def half (H : ℤ) (s : Script) : Script where
  walls := s.walls
  jetsAt t := (s.jetsAt t).filter (visible H)
  seeds := s.seeds.filter fun z => z.1.2<H
  allowed p := s.allowed p && decide (p.2<H)
  allowsEdge := s.allowsEdge

structure Fits (H : ℤ) (full lower : State) : Prop where
  edges (e) : visible H e → (e∈lower.edges ↔ e∈full.edges)
  live (p u) : ((p,u)∈lower.live ↔ p.2<H ∧ (p,u)∈full.live)

private theorem HorizontalHalfFacts.branchDrop {p u : Point} {e : Edge} {H : ℤ} (m : e∈branches p u)
    (look : visible H e) (shape : Adjacent p u) (off : p.2≠H) : p.2<H := by
  obtain ⟨b,mem,rfl⟩ := Finset.mem_image.mp m
  rw [visibleMk] at look
  have bd := direction_bounds shape (List.mem_toFinset.mp mem)
  dsimp at look; omega

private theorem HorizontalHalfFacts.offersFit {H : ℤ} {s : Script} {g l : State} (f : Fits H g l)
    (off : NoAxis H g.live) (short : Mirror.ShortLive g.live) (t : ℕ) {e} (vis : visible H e) :
    e∈offers (half H s) t l ↔ e∈offers s t g := by
  simp only [offers,Finset.mem_union,Finset.mem_biUnion,half,Finset.mem_filter,vis,and_true]
  apply or_congr_left
  constructor
  · rintro ⟨⟨p,u⟩,tip,branch⟩; exact ⟨(p,u),((f.live p u).mp tip).2,branch⟩
  · rintro ⟨⟨p,u⟩,tip,branch⟩
    exact ⟨(p,u),(f.live p u).mpr ⟨branchDrop branch vis (short p u tip) (off p u tip),tip⟩,branch⟩

private theorem HorizontalHalfFacts.acceptFit {H : ℤ} {s : Script} {g l : State} (f : Fits H g l)
    (off : NoAxis H g.live) (short : Mirror.ShortLive g.live) (t : ℕ) {e} (vis : visible H e) :
    e∈accepted (half H s) t l ↔ e∈accepted s t g := by
  have free' {q : Edge} (look : visible H q) : q∈free (half H s) t l ↔ q∈free s t g := by
    unfold free; rw [Finset.mem_filter,Finset.mem_filter,offersFit f off short t look,f.edges _ look,
      f.edges _ ((visibleOpp H q).mpr look)]; rfl
  unfold accepted; rw [Finset.mem_filter,Finset.mem_filter,free' vis,free' ((visibleOpp H e).mpr vis)]

private theorem HorizontalHalfFacts.stars {H : ℤ} {A B : Finset Edge} (f : ∀ e, visible H e → (e∈A ↔ e∈B))
    {p} (inside : p.2<H) : neighbors A p=neighbors B p := by
  ext u; rw [neighbor_iff,neighbor_iff]
  have choose {e : Edge} (atP : e.1=p ∧ e.2=u ∨ e.1=u ∧ e.2=p) := f e
    (atP.elim (fun h => Or.inl (h.1 ▸ inside)) (fun h => Or.inr (h.2 ▸ inside)))
  exact ⟨fun ⟨e,m,h⟩ => ⟨e,(choose h).mp m,h⟩,fun ⟨e,m,h⟩ => ⟨e,(choose h).mpr m,h⟩⟩

theorem exactHalf {H : ℤ} {s : Script} (symm : Symmetric H s) (seed : NoAxis H s.seeds)
    (jets : ∀ t, NoAlong H (s.jetsAt t)) (unitSeed : Mirror.ShortLive s.seeds)
    (unitJet : ∀ t, Mirror.Short (s.jetsAt t)) (t : ℕ) : Fits H (run s t) (run (half H s) t) := by
  induction t with
  | zero =>
    exact ⟨fun _ _ => Iff.rfl,fun p u => by change _∈s.seeds.filter _ ↔ _; rw [Finset.mem_filter]; exact and_comm⟩
  | succ t ih =>
    let g := run s t
    let l := run (half H s) t
    have A (e : Edge) (look : visible H e) := acceptFit (s:=s) ih (noAxis symm seed jets t)
      (Mirror.shortRun unitSeed unitJet t) (t+1) look
    constructor
    · intro e look
      change e∈l.edges∪accepted _ _ _ ↔ e∈g.edges∪accepted _ _ _
      rw [Finset.mem_union,Finset.mem_union,ih.edges _ look,A _ look]
    · intro p u
      change (p,u)∈arrivals (half H s) l.edges _ ↔ _ ∧ (p,u)∈arrivals s g.edges _
      rw [memArrivals,memArrivals]; by_cases pos : p.2<H
      · have old := stars ih.edges pos; have new' := stars A pos
        rw [vertex_iff,vertex_iff,old,new']; simp [half,pos,g]
      · simp [half,pos]
end ToothpickGrowth.Room.Frozen.Horizontal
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

theorem lowVertical (t : ℕ) :
    (lowEdge t).1=((t:ℤ)-1,(t:ℤ)/2-1) ∧ (lowEdge t).2=((t:ℤ)-1,(t:ℤ)/2) := by
  have ord : ptLe ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2)=true := by simp [ptLe]
  simp [lowEdge,mkEdge,ord]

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

theorem jetFacts (H t : ℕ) :
    NoAlong H (unoriented (axialJets H t)) ∧ Mirror.Short (unoriented (axialJets H t)) := by
  rw [jetsPair]
  split
  · obtain ⟨a,b⟩ := lowVertical t
    have flip : refl H (lowEdge t)=(point H (lowEdge t).2,point H (lowEdge t).1) :=
      if_pos (by rw [a,b])
    constructor <;> intro e m <;> rcases Finset.mem_insert.mp m with rfl|m
    · rw [a,b]; dsimp; omega
    · obtain rfl := Finset.mem_singleton.mp m
      rw [flip,a,b]; dsimp [point]; omega
    · rw [a,b]; dsimp [Adjacent]; omega
    · obtain rfl := Finset.mem_singleton.mp m
      rw [flip,a,b]; dsimp [point,Adjacent]; omega
  · simp [NoAlong,Mirror.Short]

def lowJets (H t : ℕ) : Finset Edge :=
  if 4≤t ∧ t≤2*H ∧ t%2=0 then {lowEdge t} else ∅

theorem halfJets (H t : ℕ) (rear : Finset Edge) :
    ((half H (standard H rear)).jetsAt t)=lowJets H t := by
  change (unoriented (axialJets H t)).filter _=_
  rw [jetsPair]; unfold lowJets
  split
  · rename_i h
    obtain ⟨a,b⟩ := lowVertical t
    have lo : visible H (lowEdge t) := Or.inl (by rw [a]; dsimp; omega)
    have hi : ¬visible H (refl H (lowEdge t)) := by
      rw [lowEdge,reflMk,visibleMk]; dsimp [point]; omega
    ext e
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨eq|eq,vis⟩
      · exact eq
      · exact (hi (eq ▸ vis)).elim
    · rintro rfl; exact ⟨Or.inl rfl,lo⟩
  · simp

theorem standardFits (H t : ℕ) {rear : Finset Edge} (back : Edges H rear) :
    Fits H (run (standard H rear) t) (run (half H (standard H rear)) t) :=
  exactHalf (standardSym H back) (by simp [NoAxis,standard]) (fun k => (jetFacts H k).1)
    (by simp [Mirror.ShortLive,standard]) (fun k => (jetFacts H k).2) t
end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace LowerPhaseFacts
end LowerPhaseFacts
open LowerPhaseFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber

def looseCap (H : ℕ) : ℤ := 8*(H:ℤ)+20

def lower (H : ℕ) (rear : Finset Edge) : Script :=
  {oneSide H (looseCap H) with walls := rear∪oneRoof H}

theorem lowerStraight (H : ℕ) : lower H (axialRear H)=oneSide H (looseCap H) := rfl

theorem lowerJets (H t : ℕ) (rear : Finset Edge) :
    (lower H rear).jetsAt t=lowJets H t := by
  change oneJet H t (looseCap H)=_
  unfold oneJet lowJets looseCap; split_ifs <;> first | rfl | omega

theorem lowerTips (H : ℕ) (rear : Finset Edge) (t : ℕ) :
    ∀ p u, (p,u)∈(run (lower H rear) t).live → TipBound t p u := by
  induction t with
  | zero => simp [run,initial,lower,oneSide]
  | succ t ih =>
    intro p u rec
    obtain ⟨_,_,_,nbr⟩ := memArrivals.mp rec
    obtain ⟨e,mem,h⟩ := (neighbor_iff _ _ _).mp nbr
    have edge := currentEdges (h:=H) (c:=looseCap H) ih (e:=e) mem
    obtain ⟨a,b,d⟩ := edge
    rcases h with ⟨x,y⟩|⟨y,x⟩
    · exact ⟨x ▸ a,by simpa [x,y] using d⟩
    · exact ⟨x ▸ b,by simpa [x,y,neg_sub] using reverseHeading d⟩

theorem oldRoofs {H : ℕ} {e : Edge} (vis : visible H e) :
    e∈axialRoofs H ↔ e∈oneRoof H := by
  constructor
  · intro roof
    obtain ⟨i,lt,mem⟩ := Finset.mem_biUnion.mp roof
    rcases Finset.mem_insert.mp mem with eq|eq
    · exact Finset.mem_image.mpr ⟨i,lt,eq.symm⟩
    · obtain rfl := Finset.mem_singleton.mp eq
      rw [visibleMk] at vis
      have idx := Finset.mem_range.mp lt
      dsimp [sideLip] at vis; omega
  · intro roof
    obtain ⟨i,lt,rfl⟩ := Finset.mem_image.mp roof
    exact Finset.mem_biUnion.mpr ⟨i,lt,Finset.mem_insert_self ..⟩

private theorem LowerPhaseFacts.visibleVertex {H : ℤ} {A B : Finset Edge}
    (same : ∀ e, visible H e → (e∈A ↔ e∈B)) {p : Point} (inside : p.2<H) :
    p∈vertices A ↔ p∈vertices B := by
  simp only [vertices,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  have vis {e : Edge} (endp : p=e.1 ∨ p=e.2) : visible H e :=
    endp.elim (fun h => Or.inl (h ▸ inside)) (fun h => Or.inr (h ▸ inside))
  exact ⟨fun ⟨e,h,k⟩ => ⟨e,(same e (vis k)).mp h,k⟩,fun ⟨e,h,k⟩ => ⟨e,(same e (vis k)).mpr h,k⟩⟩

/-- Up to first contact at tick H+2 the strict lower half agrees with the
one-spout process, including the directed records installed at that tick.
The unrestricted process may have fresh sites on the line itself. -/
theorem lowerPhase (H : ℕ) (rear : Finset Edge) (t : ℕ) (time : t≤H+2) :
    Fits H (run (lower H rear) t) (run (half H (standard H rear)) t) := by
  induction t with
  | zero =>
    constructor
    · intro e vis
      change e∈rear∪axialRoofs H ↔ e∈rear∪oneRoof H
      simp only [Finset.mem_union,oldRoofs vis]
    · intro p u; simp [run,initial,lower,half,standard,oneSide]
  | succ t ih =>
    let a := lower H rear
    let b := half H (standard H rear)
    let g := run a t
    let l := run b t
    have f : Fits H g l := ih (by omega)
    have all := lowerTips H rear t
    have inside {p u : Point} (mem : (p,u)∈g.live) : p.2<(H:ℤ) := by
      have y := (all p u mem).1.2.1; omega
    have live : l.live=g.live := by
      ext z
      obtain ⟨p,u⟩ := z
      rw [f.live]; exact ⟨And.right,fun m => ⟨inside m,m⟩⟩
    have jets : b.jetsAt (t+1)=a.jetsAt (t+1) := (halfJets _ _ _).trans (lowerJets _ _ _).symm
    have raws : offers b (t+1) l=offers a (t+1) g := by unfold offers; rw [live,jets]
    have seen {e : Edge} (offer : e∈offers a (t+1) g) : visible H e := by
      rcases Finset.mem_union.mp offer with d|j
      · obtain ⟨⟨p,u⟩,mem,branch⟩ := Finset.mem_biUnion.mp d
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp branch
        exact visibleMk.mpr (Or.inl (inside mem))
      · change e∈(lower H rear).jetsAt (t+1) at j
        rw [lowerJets] at j; unfold lowJets at j; split at j
        · obtain rfl := Finset.mem_singleton.mp j
          rw [lowEdge,visibleMk]; dsimp; omega
        · simp at j
    have freeEq : free b (t+1) l=free a (t+1) g := by
      ext e
      by_cases h : e∈offers a (t+1) g
      · have v := seen h
        simp only [free,Finset.mem_filter,raws,f.edges _ v,f.edges _ ((visibleOpp _ _).mpr v)]
        rfl
      · simp [free,raws,h]
    have adds : accepted b (t+1) l=accepted a (t+1) g := by unfold accepted; rw [freeEq]
    constructor
    · intro e v
      change e∈l.edges∪accepted b (t+1) l ↔ e∈g.edges∪accepted a (t+1) g
      rw [Finset.mem_union,Finset.mem_union,f.edges _ v,adds]
    · intro p u
      change (p,u)∈arrivals b l.edges _ ↔ p.2<(H:ℤ) ∧ (p,u)∈arrivals a g.edges _
      rw [adds,memArrivals,memArrivals]
      by_cases side : p.2<(H:ℤ)
      · rw [visibleVertex f.edges side]
        have ok (m : u∈neighbors (accepted a (t+1) g) p) : a.allowed p=true := by
          obtain ⟨e,mem,ends⟩ := (neighbor_iff _ _ _).mp m
          obtain ⟨lft,rgt,_⟩ := currentEdges (h:=H) (c:=looseCap H) all mem
          have bd : siteBound (t+1) p := ends.elim (fun h => h.1 ▸ lft) (fun h => h.2 ▸ rgt)
          dsimp [a,lower,oneSide,insideCap,looseCap] at *
          simp only [decide_eq_true_eq]; obtain ⟨x,y,_⟩ := bd; omega
        have allow : b.allowed p=true := by simp [b,half,standard,side]
        rw [allow]; tauto
      · simp [b,half,standard,side]

theorem ordinaryLower {H t : ℕ} {rear : Finset Edge} (sym : Edges H rear) (time : t≤H+2)
    {p u : Point} (side : p.2<(H:ℤ)) :
    (p,u)∈(run (standard H rear) t).live ↔ (p,u)∈(run (lower H rear) t).live := by
  have f := (standardFits H t sym).live p u
  have g := (lowerPhase H rear t time).live p u
  rw [and_iff_right side] at f g
  exact f.symm.trans g

end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber

theorem rearLinks (H i : ℕ) (idx : i<H) :
    let y := 2*(i:ℤ)+1
    mkEdge (0,y) (1,y-1)∈axialRear H ∧ mkEdge (0,y) (1,y+1)∈axialRear H := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨i,Finset.mem_range.mpr idx,?_⟩ <;> simp

/-- The straight rear leaves the odd sites at x=1 initially unoccupied.
A westward arrival may light one; neither of its next turns can create a
fresh site. A diagonal arrival has two old endpoints as targets. -/
theorem terminal (H i : ℕ) (idx : i<H) (z : ℤ) (unit : -1≤z ∧ z≤1) {b : Point}
    (turn : b∈branchDirs (-1,z)) :
    let y := 2*(i:ℤ)+1
    let p : Point := (1,y)
    p+b∈vertices (axialRear H) ∨
      (isDiag (mkEdge p (p+b))=true ∧ oppDiag (mkEdge p (p+b))∈axialRear H) := by
  let y := 2*(i:ℤ)+1
  obtain ⟨lo,hi⟩ := rearLinks H i idx
  change mkEdge (0,y) (1,y-1)∈axialRear H at lo
  change mkEdge (0,y) (1,y+1)∈axialRear H at hi
  by_cases straight : z=0
  · subst z
    simp [branchDirs] at turn
    rcases turn with rfl|rfl
    · right; change isDiag (mkEdge (1,y) (0,y+1))=true ∧ _
      constructor
      · simp [diag_mk] <;> omega
      · rw [opp_mk]; exact mk_swap (0,y) (1,y+1) ▸ hi
    · right; change isDiag (mkEdge (1,y) (0,y-1))=true ∧ _
      constructor
      · simp [diag_mk] <;> omega
      · rw [opp_mk]; exact mk_swap (0,y) (1,y-1) ▸ lo
  · simp [branchDirs,straight] at turn
    rcases turn with rfl|rfl
    · left; change ((1:ℤ)+ -1,y+0)∈vertices (axialRear H); simpa using (bothVertices lo).1
    · left
      have dir : z= -1 ∨ z=1 := by omega
      rcases dir with rfl|rfl
      · simpa [y] using (bothVertices lo).2
      · simpa [y] using (bothVertices hi).2

end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace TwoGasketCoverageFacts
end TwoGasketCoverageFacts
open TwoGasketCoverageFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def OldNorthPocket (k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 3 ≤ s.r ∧ 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ ∃ v, sideInside (2*s.H) v ∧ northPlace s v=p

def Terminal (h : ℕ) (p u : Point) : Prop :=
  ∃ i<h, p=(1,2*(i:ℤ)+1) ∧ u.1=2

def GasketCensus (h k t : ℕ) (p u : Point) : Prop :=
  Terminal h p u ∨ (1<p.1 ∧ 2≤p.2 ∧
    (p.2=(t:ℤ)-2 ∨ p.1+p.2=level t ∨ OldNorthPocket k p ∨ SlantPocket k p))

private theorem TwoGasketCoverageFacts.oldEnough {k : ℕ} {q : Point} (room : NorthPocket k q)
    (right : 1<q.1) (high : 3≤q.2) : OldNorthPocket k q := by
  obtain ⟨s,big,fin,v,inside,rfl⟩:=room
  refine ⟨s,?_,big,fin,v,inside,rfl⟩
  dsimp [northPlace,Seed.y,Seed.r,sideInside] at right high inside ⊢
  omega

private theorem TwoGasketCoverageFacts.northMin {k : ℕ} {q : Point} (room : OldNorthPocket k q) : 2≤q.2 := by
  obtain ⟨s,age,_,_,v,inside,rfl⟩:=room
  dsimp [sideInside,northPlace] at inside ⊢; omega

private theorem TwoGasketCoverageFacts.slantMin {k : ℕ} {q : Point} (room : SlantPocket k q) : 2≤q.2 := by
  obtain ⟨s,big,_,v,inside,rfl⟩:=room
  dsimp [obInside,slantPlace] at inside ⊢; omega

private theorem TwoGasketCoverageFacts.fromTerminal {h t : ℕ} {c : ℤ} {p u q : Point} (terminal : Terminal h p u)
    (hl : (p,u)∈(run (oneSide h c) t).live)
    (br : q-p∈branchDirs (p.1-u.1,p.2-u.2))
    (edge : mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (new : (q,p)∈(run (oneSide h c) (t+1)).live) : False := by
  obtain ⟨i,ih,rfl,x⟩:=terminal
  let y:=2*(i:ℤ)+1
  let z:=y-u.2
  have head:=(allTips _ _ _ _ _ hl).2
  have unit : -1≤z ∧ z≤1 := by dsimp [z,y] at *; unfold heading at head; split at head <;> omega
  change q-(1,y)∈branchDirs (1-u.1,z) at br
  rw [show 1-u.1= -1 by omega] at br
  have turn := br
  have no:=Horizontal.terminal h i ih z unit turn
  have eq : (1,y)+(q-(1,y))=q := by abel
  change (1,y)+(q-(1,y))∈vertices (axialRear h) ∨
    (isDiag (mkEdge (1,y) ((1,y)+(q-(1,y))))=true ∧ oppDiag (mkEdge (1,y) ((1,y)+(q-(1,y))))∈axialRear h) at no
  have test : q∈vertices (axialRear h) ∨
      (isDiag (mkEdge (1,y) q)=true ∧ oppDiag (mkEdge (1,y) q)∈axialRear h) := by simpa only [eq] using no
  rcases test with old|⟨diag,wall⟩
  · have absent:=(memArrivals.mp new).1
    obtain ⟨e,mem,site⟩:=Finset.mem_biUnion.mp old
    exact absent (Finset.mem_biUnion.mpr ⟨e,wallsRemain (oneSide h c) t (Finset.mem_union_left _ mem),site⟩)
  · have rejected:=(Finset.mem_filter.mp (Finset.mem_filter.mp edge).1).2.2.2
    exact rejected ⟨diag,wallsRemain (oneSide h c) t (Finset.mem_union_left _ wall)⟩

private theorem TwoGasketCoverageFacts.rearAtLeft {h t : ℕ} {c : ℤ} {p q : Point}
    (past : 1<p.1 ∧ 2≤p.2) (left : q.1≤1) (age : t+1≤2*h) (adj : Adjacent q p)
    (child : (q,p)∈(run (oneSide h c) (t+1)).live) : Terminal h q p := by
  have top:=(allTips _ _ _ _ _ child).1.2.1
  dsimp [Adjacent] at adj
  have xx : q.1=1 := by omega
  have up : q.2≤2*(h:ℤ)-2 := by omega
  have lo : 1≤q.2 := by omega
  have odd : q.2%2=1 := by
    by_contra off
    let a:=(q.2/2-1).toNat
    have av : (a:ℤ)=q.2/2-1 := Int.toNat_of_nonneg (by omega)
    have eq : q=(1,2*(a:ℤ)+2) := by apply Prod.ext <;> dsimp <;> omega
    have old:=@oldWallQuiet h (t+1) c q (by rw [eq]; exact rearEven (by omega))
    exact old (point_mem.mpr ⟨p,child⟩)
  let i:=(q.2/2).toNat
  have ii : (i:ℤ)=q.2/2 := Int.toNat_of_nonneg (by omega)
  exact ⟨i,by omega,by apply Prod.ext <;> dsimp <;> omega,by omega⟩

set_option maxHeartbeats 1400000 in
/-- Every true fresh tip through the declared horizon lies on one of
the two physical Pascal faces, at the terminal rear, or in a dyadic
child chamber. The two pocket alternatives include the exact address
and the upper bound on its Pascal closing row. -/
theorem twoGasketCensus (h k : ℕ) (c : ℤ) (base : 5<c) (range : c≤3*(h:ℤ))
    (t : ℕ) (early : t<2*2^k) (stop : t≤2*h) (p u : Point)
    (live : (p,u)∈(run (oneSide h c) t).live) : GasketCensus h k t p u := by
  induction t generalizing p u with
  | zero => simp [run,initial,oneSide] at live
  | succ t old =>
    have cap:=liveInsideCap live
    have all:=(allTips _ _ _ _ _ live).1
    have xmin:=all.1; have yn:=all.2.1
    have sum : p.1+p.2≤level (t+1) := all.2.2
    have active : 4≤t+1 := by
      by_contra lt
      have empty:=(quietBeforeFour h c (t+1) (by omega)).2
      rw [empty] at live; simp at live
    by_cases lead : p.1+p.2=level (t+1)
    · right; refine ⟨?_,?_,Or.inr (Or.inl lead)⟩ <;> unfold level at lead <;> omega
    have lag : p.1+p.2<level (t+1) := by omega
    obtain ⟨v,parent,br,edge,adj⟩:=parentOfDelayed live lag
    have came:=old (by omega) (by omega) u v parent
    rcases came with terminal|⟨east,above,whereFrom⟩
    · exact False.elim (fromTerminal terminal parent br edge live)
    by_cases left : p.1≤1
    · exact Or.inl (rearAtLeft ⟨east,above⟩ left stop adj live)
    right
    have inner : 1<p.1 := by omega
    by_cases north : p.2=((t+1:ℕ):ℤ)-2
    · exact ⟨inner,by omega,Or.inl north⟩
    have buried : p.2<((t+1:ℕ):ℤ)-2 := by omega
    have rooms : OldNorthPocket k p ∨ SlantPocket k p := by
      rcases whereFrom with top|slant|northOld|slantOld
      · left
        by_cases ev : t%2=0
        · have high:=northEvenCannotLag ev parent top br; omega
        let n:=(t-5)/2
        have age : 4≤t := by
          by_contra no; rw [(quietBeforeFour h c t (by omega)).2] at parent; simp at parent
        have tc : t=4+2*n+1 := by dsimp [n]; omega
        have qh : p.2=u.2 := by
          have dy:=topDirection parent top
          have dir:=(allTips _ _ _ _ _ parent).2
          rw [heading,if_neg ev] at dir
          have nz : u.1-v.1≠0 := by omega
          simp [branchDirs,dy,nz,Prod.ext_iff] at br; omega
        rw [tc] at parent lag
        exact oldEnough (northLeavesIntoRoom base (by omega) (by omega) parent (by omega) east inner br (by omega) lag)
          inner (by omega)
      · right
        by_cases odd : t%2≠0
        · have other:=slantOddCannotLag odd parent slant br; omega
        let r:=t/2
        have tm : t=2*r := by dsimp [r]; omega
        rw [tm] at parent slant live buried lag
        exact slantLeavesIntoRoom (by omega) (by omega) range parent slant br live buried lag
      · left
        obtain ⟨s,age,big,done,w,inw,wp⟩:=northOld
        let q:Point:=(p.2-(2*(s.r:ℤ)-4),p.1-(1+s.y))
        have pq : northPlace s q=p := by apply Prod.ext <;> dsimp [q,northPlace] <;> omega
        have ap:=liveInsideCap parent
        have yp:=(allTips _ _ _ _ _ parent).1.2.1
        refine ⟨s,age,big,done,q,?_,pq⟩
        have ad : Adjacent q w := by
          rw [←wp,←pq] at adj; dsimp [Adjacent,northPlace] at adj ⊢; omega
        apply northKeepsDelayed (h:=h) (t:=t) (u:=u) s base age big inw ad (wp ▸ east) (pq ▸ inner)
          (wp ▸ ap) (pq ▸ cap) (by rw [wp]; omega) (by rw [pq]; omega)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
      · right
        obtain ⟨s,big,done,w,inw,wp⟩:=slantOld
        let q : Point := (p.1-(2*(s.U:ℤ)+s.V+s.H+2),p.2-((s.U:ℤ)+2*s.V+s.H))
        have pq : slantPlace s q=p := by apply Prod.ext <;> dsimp [q,slantPlace] <;> omega
        have ap:=liveInsideCap parent
        refine ⟨s,big,done,q,?_,pq⟩
        have ad : Adjacent q w := by
          rw [←wp,←pq] at adj; dsimp [Adjacent,slantPlace] at adj ⊢; omega
        exact slantKeepsDelayed (h:=h) (t:=t) (u:=u) s range inw ad (wp ▸ ap) (pq ▸ cap)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
    exact ⟨inner,rooms.elim northMin slantMin,Or.inr (Or.inr rooms)⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem sameJets (h t : ℕ) (c : ℤ) : oneJet h t (min c (3*(h:ℤ)))=oneJet h t c := by
  unfold oneJet; simp only [lt_min_iff]
  split_ifs <;> first | rfl | omega

/-- Retaining every coordinate under 3h leaves the original executable
history unchanged through clock 2h, including uncapped development runs. -/
theorem capAtWidth (h : ℕ) (c : ℤ) (t : ℕ) (early : t≤2*h) :
    run (oneSide h (min c (3*(h:ℤ)))) t=run (oneSide h c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let a:=oneSide h (min c (3*(h:ℤ)))
    let b:=oneSide h c
    let z:=run b t
    have offersEq : offers a (t+1) z=offers b (t+1) z := by
      unfold offers; rw [show a.jetsAt (t+1)=b.jetsAt (t+1) from sameJets h (t+1) c]
    have batch : accepted a (t+1) z=accepted b (t+1) z := by
      have stage : free a (t+1) z=free b (t+1) z := by unfold free; rw [offersEq]; rfl
      unfold accepted; rw [stage]
    rw [run,run,ih (by omega)]
    change advance a (t+1) z=advance b (t+1) z
    unfold advance; dsimp only; rw [batch]; congr 1
    ext pair
    obtain ⟨p,u⟩:=pair
    rw [memArrivals,memArrivals]
    by_cases nb : u∈neighbors (accepted b (t+1) z) p
    · obtain ⟨e,added,eps⟩:=(neighbor_iff _ _ _).mp nb
      have ⟨bd,bd',_⟩:=currentEdges (h:=h) (c:=c) (allTips h c t) added
      have point : siteBound (t+1) p := eps.elim (fun x => x.1 ▸ bd) (fun x => x.2 ▸ bd')
      have lim : p.1+p.2<3*(h:ℤ) := by dsimp [siteBound] at point; omega
      have allow : a.allowed p=b.allowed p := by simp [a,b,oneSide,insideCap,lim]
      rw [allow]
    · simp [nb]

theorem twoGasketCensusLoose (h k : ℕ) (c : ℤ) (size : 2≤h) (base : 5<c)
    (t : ℕ) (early : t<2*2^k) (stop : t≤2*h) (p u : Point)
    (live : (p,u)∈(run (oneSide h c) t).live) : GasketCensus h k t p u := by
  apply twoGasketCensus h k (min c (3*(h:ℤ))) (by simp; omega) (min_le_right ..) t early stop
  rwa [capAtWidth h c t stop]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- All shadow exceptions, with the interior endpoint written first. -/
theorem northShadowCases {p q : Point} (inner : northInside p) (rim : northClosed q)
    (near : Adjacent p q) :
    (northClosed (p.1,q.2) ∧ northClosed (q.1,p.2) ∧
       (northInside (p.1,q.2) ∨ northInside (q.1,p.2))) ∨
      (p=(4,1) ∧ q=(3,0)) := by
  rcases p with ⟨x,y⟩;rcases q with ⟨a,b⟩
  simp only [northClosed,northInside,Adjacent,Prod.mk.injEq] at *;omega

theorem middleShadowCases {p q : Point} (inner : middleInside p) (rim : middleClosed q)
    (near : Adjacent p q) :
    (middleClosed (p.1,q.2) ∧ middleClosed (q.1,p.2) ∧
       (middleInside (p.1,q.2) ∨ middleInside (q.1,p.2))) ∨
      (p=(1,1) ∧ (q=(0,0) ∨ q=(2,2))) ∨ (p=(2,2) ∧ q=(1,1)) := by
  rcases p with ⟨x,y⟩;rcases q with ⟨a,b⟩
  simp only [middleClosed,middleInside,Adjacent,Prod.mk.injEq] at *;omega

/-- The exceptional northern edge has no physical source at either end. -/
theorem apexInactive {h k t : ℕ} {c : ℤ} (size : 2≤h) (base : 5<c)
    (early : t<2*2^k) (stop : t≤2*h) {p u : Point} (atApex : p=(1,0) ∨ p=(2,1)) :
    (p,u)∉(run (oneSide h c) t).live := by
  intro yes
  rcases twoGasketCensusLoose h k c size base t early stop p u yes with endp|interior
  · obtain ⟨i,_,pos,_⟩:=endp
    rcases atApex with rfl|rfl <;> simp only [Prod.mk.injEq] at pos <;> omega
  · rcases atApex with rfl|rfl <;> dsimp at interior <;> omega

theorem apexUnproposed {h k t : ℕ} {c : ℤ} (size : 2≤h) (base : 5<c)
    (early : t<2*2^k) (stop : t≤2*h) :
    mkEdge (1,0) (2,1)∉offers (oneSide h c) (t+1) (run (oneSide h c) t) := by
  intro raw
  rcases Finset.mem_union.mp raw with fan|jet
  · obtain ⟨⟨p,u⟩,live,group⟩:=Finset.mem_biUnion.mp fan
    obtain ⟨b,_,edge⟩:=Finset.mem_image.mp group
    rcases in_mk_edge edge with same|rev
    · exact apexInactive size base early stop (Or.inl same.1) live
    · exact apexInactive size base early stop (Or.inr rev.1) live
  · change mkEdge (1,0) (2,1)∈oneJet h (t+1) c at jet
    unfold oneJet at jet
    split at jet
    · obtain e:=Finset.mem_singleton.mp jet
      rcases in_mk_edge e with l|l <;>
        have a:=congrArg Prod.fst l.1 <;> have b:=congrArg Prod.fst l.2 <;>
        dsimp at a b <;> omega
    · exact Finset.notMem_empty _ jet

end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
/-- On the pre-dyadic slant face, the surviving tips are already on one
of the coordinate fronts. The available dyadic native slant law transfers
because both adjacent clocks have the same Pascal row. -/
theorem preSlantSquare (k : ℕ) {p : Point}
    (one : (neighbors (structureAt (2^(k+1)-1)) p).card=1)
    (face : p.1+p.2=((2^(k+1)-1:ℕ):ℤ)+((2^(k+1)-1:ℕ):ℤ)/2) :
    OnSquare (2^(k+1)-1) p := by
  let N := 2^(k+1)
  let n := N-1
  let H : ℕ := 2^k
  have pos : 0 < H := by dsimp [H]; positivity
  have base : N=2*H := by dsimp [N,H]; rw [pow_succ]; ring
  have eq : n+1=N := by dsimp [n]; omega
  have half : (n+1)/2=(N+1)/2 := by omega
  let i : ℤ := (n:ℤ)-p.2
  have form : p=alongSlant n i := by apply Prod.ext <;> dsimp [alongSlant,i]; all_goals change p.1+p.2=(n:ℤ)+(n:ℤ)/2 at face; omega
  have angle (t : ℕ) (late : 1 ≤ t) : (neighbors (structureAt t) (alongSlant t i)).card=1 ↔ slantBit t i :=
    slantLeaf_iff_bit (fun _ h => slant_neighbors h) late i
  have bit := (angle n (by omega)).mp (by rw [←form]; exact one)
  change pascal ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ))≠0 at bit
  rw [half] at bit
  have choices := (slant_face_dyadic (k:=k+1) (by omega) i).mp ((angle N (by omega)).mpr bit)
  simp only [Nat.add_sub_cancel] at choices
  have castH : (H:ℤ)=(2:ℤ)^k := by simp [H]
  have X := congrArg Prod.fst form
  have Y := congrArg Prod.snd form
  change p.1=i+(n:ℤ)/2 at X
  change p.2=(n:ℤ)-i at Y
  rcases choices with c|c
  · right; change |p.2|=(n:ℤ); rw [abs_of_nonneg (by omega)]; omega
  · left; change |p.1|=(n:ℤ); rw [abs_of_nonneg (by omega)]; omega
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def Seed.start (s : Seed) := 2*s.r-1
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace NativeDynamicsFacts
end NativeDynamicsFacts
open NativeDynamicsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Frozen

def nativeState (t : ℕ) : State where
  edges := structureAt t
  live := (tips t).biUnion fun p => (neighbors (structureAt t) p).image fun u => (p,u)

theorem nativeLive {t : ℕ} {p u : Point} : (p,u)∈(nativeState t).live ↔
    p∈tips t ∧ u∈neighbors (structureAt t) p := by
  simp only [nativeState,Finset.mem_biUnion,Finset.mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hot,w,inc,rfl,rfl⟩; exact ⟨hot,inc⟩
  · rintro ⟨hot,inc⟩; exact ⟨p,hot,u,inc,rfl,rfl⟩

def unforced (n : ℕ) : Script where
  walls := (nativeState n).edges
  seeds := (nativeState n).live
  jetsAt _ := ∅

private theorem NativeDynamicsFacts.offerRaw {n t tick : ℕ} {e : Edge} (offer : e∈offers (unforced n) tick (nativeState t)) :
    e∈rawCandidates (structureAt t) := by
  simp only [offers,unforced,Finset.union_empty,Finset.mem_biUnion] at offer
  obtain ⟨⟨p,u⟩,live,branch⟩ := offer
  obtain ⟨site,adj⟩ := nativeLive.mp live
  obtain ⟨b,dir,eq⟩ := Finset.mem_image.mp branch
  exact raw_of_proposes ⟨(mem_freshLeaves.mp site).2.2,u,adj,b,List.mem_toFinset.mp dir,eq⟩

theorem nativeFree (n t tick : ℕ) (late : 2≤t) :
    free (unforced n) tick (nativeState t)=freeCandidates (structureAt t) := by
  ext e
  simp only [free,Finset.mem_filter,unforced,nativeState,eq_self,true_and] 
  constructor
  · rintro ⟨hit,old,cross⟩
    exact Finset.mem_filter.mpr ⟨@offerRaw n t tick e hit,old,cross⟩
  · intro hit
    obtain ⟨raw,old,cross⟩ := Finset.mem_filter.mp hit
    obtain ⟨p,origin⟩ := exists_proposes raw
    have fresh := stage_age t late p e origin hit
    obtain ⟨degree,u,hu,b,hb,eq⟩ := origin
    have tip : p∈tips t := mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨u,hu⟩,fresh,degree⟩
    refine ⟨?_,old,cross⟩
    apply Finset.mem_union_left _
    exact Finset.mem_biUnion.mpr ⟨(p,u),nativeLive.mpr ⟨tip,hu⟩,
      Finset.mem_image.mpr ⟨b,List.mem_toFinset.mpr hb,eq⟩⟩

theorem nativeAccepted (n t tick : ℕ) (late : 2≤t) :
    accepted (unforced n) tick (nativeState t)=addedEdges (structureAt t) := by
  unfold accepted addedEdges; rw [nativeFree n t tick late]

private theorem NativeDynamicsFacts.neighborsUnion' (S T : Finset Edge) (p : Point) :
    neighbors (S∪T) p=neighbors S p∪neighbors T p := by
  ext u
  simp only [neighbor_iff,Finset.mem_union]
  constructor
  · rintro ⟨e,mem|mem,incident⟩ <;> first | exact Or.inl ⟨e,mem,incident⟩ | exact Or.inr ⟨e,mem,incident⟩
  · rintro (⟨e,mem,incident⟩|⟨e,mem,incident⟩)
    · exact ⟨e,Or.inl mem,incident⟩
    · exact ⟨e,Or.inr mem,incident⟩

theorem nativeAdvance (n t tick : ℕ) (late : 2≤t) :
    advance (unforced n) tick (nativeState t)=nativeState (t+1) := by
  have next := structure_next (by omega : 1≤t)
  have fields : ∀ {a b : State}, a.edges=b.edges → a.live=b.live → a=b := by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl
  apply fields
  · change structureAt t ∪ accepted (unforced n) tick (nativeState t)=structureAt (t+1)
    rw [nativeAccepted n t tick late,next]
  · ext ⟨p,u⟩
    change (p,u)∈arrivals _ _ _ ↔ _
    rw [memArrivals,nativeAccepted n t tick late,nativeLive]
    change (p∉vertices (structureAt t) ∧ true=true ∧
      (neighbors (addedEdges (structureAt t)) p).card=1 ∧ u∈neighbors (addedEdges (structureAt t)) p) ↔ _
    rw [show p∈tips (t+1) ↔ _ from mem_freshLeaves,Nat.add_sub_cancel]
    by_cases old : p∈vertices (structureAt t)
    · simp [old]
    · have empty : neighbors (structureAt t) p=∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun w h => old ((vertex_iff _ _).mpr ⟨w,h⟩)
      have star : neighbors (structureAt (t+1)) p=neighbors (addedEdges (structureAt t)) p := by
        rw [next,neighborsUnion',empty,Finset.empty_union]
      rw [vertex_iff (structureAt (t+1)) p,star]; simp only [old,not_false_eq_true,true_and]
      exact ⟨fun ⟨one,h⟩ => ⟨⟨⟨u,h⟩,one⟩,h⟩,fun ⟨⟨_,one⟩,h⟩ => ⟨one,h⟩⟩
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Frozen
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- The nonswapped case places a slant hole; the swapped case places a north hole. -/
structure Frame where
  swap : Bool
  offset : Point

namespace Frame
def linear (g : Frame) (p : Point) : Point := if g.swap then p.swap else p
def point (g : Frame) (p : Point) : Point := g.offset + g.linear p
def inverse (g : Frame) (p : Point) : Point := g.linear (p-g.offset)
def edge (g : Frame) (e : Edge) : Edge := mkEdge (g.point e.1) (g.point e.2)
def record (g : Frame) (r : Point×Point) : Point×Point := (g.point r.1,g.point r.2)
def edges (g : Frame) (s : Finset Edge) := s.image g.edge
def records (g : Frame) (s : Finset (Point×Point)) := s.image g.record

@[simp] theorem inverse_point (g : Frame) (p : Point) : g.inverse (g.point p)=p := by
  rcases g with ⟨b,⟨x,y⟩⟩; rcases p with ⟨a,c⟩
  cases b <;> simp [inverse,point,linear]
@[simp] theorem point_inverse (g : Frame) (p : Point) : g.point (g.inverse p)=p := by
  rcases g with ⟨b,⟨x,y⟩⟩; rcases p with ⟨a,c⟩
  cases b <;> simp [inverse,point,linear]

theorem point_injective (g : Frame) : Function.Injective g.point :=
  fun p q h => by simpa using congrArg g.inverse h

@[simp] theorem pt_inj {g : Frame} {p q : Point} : g.point p=g.point q ↔ p=q :=
  g.point_injective.eq_iff

@[simp] theorem edge_mk (g : Frame) (p q : Point) :
    g.edge (mkEdge p q) = mkEdge (g.point p) (g.point q) := by
  rcases mk_cases p q with h|h <;> rw [h] <;> dsimp [edge]
  exact mk_swap _ _

@[simp] theorem edge_diag (g : Frame) (e : Edge) : isDiag (g.edge e)=isDiag e := by
  rcases g with ⟨b,⟨x,y⟩⟩; rcases e with ⟨⟨a,c⟩,⟨r,s⟩⟩
  unfold edge
  rw [diag_mk]
  cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [point,linear,isDiag,and_comm]

@[simp] theorem edge_opp (g : Frame) (e : Edge) :
    g.edge (oppDiag e) = oppDiag (g.edge e) := by
  change g.edge (mkEdge _ _)=oppDiag (mkEdge _ _)
  rw [edge_mk,opp_mk]
  rcases g with ⟨b,⟨x,y⟩⟩; rcases e with ⟨⟨a,c⟩,⟨r,s⟩⟩
  cases b <;> simp [point,linear] <;> exact mk_swap _ _

theorem edge_inj_iff (g : Frame) (e f : Edge) : g.edge e=g.edge f ↔
    mkEdge e.1 e.2=mkEdge f.1 f.2 := by
  constructor
  · intro eq
    rcases in_mk_edge eq with ⟨a,b⟩|⟨a,b⟩
    · rw [g.point_injective a,g.point_injective b]
    · rw [g.point_injective a,g.point_injective b,mk_swap]
  · intro eq
    change mkEdge _ _ = mkEdge _ _
    simpa using congrArg g.edge eq

theorem ends (g : Frame) (e : Edge) (p q : Point) :
    ((g.edge e).1=g.point p ∧ (g.edge e).2=g.point q ∨
      (g.edge e).1=g.point q ∧ (g.edge e).2=g.point p) ↔
    (e.1=p ∧ e.2=q ∨ e.1=q ∧ e.2=p) := by
  rcases mk_cases (g.point e.1) (g.point e.2) with h|h <;>
    simp only [edge,h,pt_inj] <;> tauto

theorem neighbor (g : Frame) (S : Finset Edge) (p q : Point) :
    g.point q∈neighbors (g.edges S) (g.point p) ↔ q∈neighbors S p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨f,hf,link⟩
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hf
    exact ⟨e,he,(g.ends e p q).mp link⟩
  · rintro ⟨e,he,link⟩
    exact ⟨g.edge e,Finset.mem_image_of_mem _ he,(g.ends e p q).mpr link⟩

theorem neighbors_image (g : Frame) (S : Finset Edge) (p : Point) :
    neighbors (g.edges S) (g.point p)=(neighbors S p).image g.point := by
  ext x
  obtain ⟨q,rfl⟩ : ∃q,g.point q=x := ⟨g.inverse x,g.point_inverse x⟩
  simp [g.neighbor,Finset.mem_image]

theorem vertex (g : Frame) (S : Finset Edge) (p : Point) :
    g.point p∈vertices (g.edges S) ↔ p∈vertices S := by
  rw [vertex_iff,vertex_iff]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨g.inverse q,(g.neighbor S p _).mp (by simpa using hq)⟩
  · rintro ⟨q,hq⟩
    exact ⟨g.point q,(g.neighbor S p _).mpr hq⟩

@[simp] theorem mem_records (g : Frame) (A : Finset (Point×Point)) (p q : Point) :
    (g.point p,g.point q)∈g.records A ↔ (p,q)∈A := by
  simp only [records,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hm,h⟩
    have hp := g.point_injective (congrArg Prod.fst h)
    have hq := g.point_injective (congrArg Prod.snd h)
    change a=p at hp
    change b=q at hq
    simpa [hp,hq] using hm
  · intro hm
    exact ⟨(p,q),hm,rfl⟩

theorem direction (g : Frame) (p b : Point) (nz : p≠0) :
    g.linear b∈branchDirs (g.linear p) ↔ b∈branchDirs p := by
  rcases g with ⟨s,o⟩; rcases p with ⟨x,y⟩; rcases b with ⟨u,v⟩
  cases s
  · rfl
  · have nn : ¬(x=0 ∧ y=0) := by simpa [Prod.mk.injEq] using nz
    by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      simp [linear,branchDirs,hx,hy,Prod.mk.injEq] <;> tauto

theorem point_add (g : Frame) (p b : Point) :
    g.point (p+b)=g.point p+g.linear b := by
  rcases g with ⟨s,⟨i,j⟩⟩; rcases p with ⟨x,y⟩; rcases b with ⟨u,v⟩
  cases s <;> apply Prod.ext <;> dsimp [point,linear] <;> omega

theorem point_sub (g : Frame) (p q : Point) :
    g.point p-g.point q=g.linear (p-q) := by
  rcases g with ⟨s,⟨i,j⟩⟩; rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  cases s <;> apply Prod.ext <;> dsimp [point,linear] <;> omega

theorem branches_image {g : Frame} {p u : Point} (hd : p≠u) :
    g.edges (branches p u)=branches (g.point p) (g.point u) := by
  ext e
  change e∈(branches p u).image g.edge ↔
    e∈(branchDirs (g.point p-g.point u)).toFinset.image (fun b => mkEdge (g.point p) (g.point p+b))
  rw [point_sub]
  constructor
  · rintro he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨g.linear b,List.mem_toFinset.mpr ((g.direction _ _ (sub_ne_zero.mpr hd)).mpr (List.mem_toFinset.mp hb)),?_⟩
    change mkEdge _ _=g.edge (mkEdge p (p+b))
    rw [edge_mk,point_add]
  · intro he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    have inv (x : Point) : g.linear (g.linear x)=x := by rcases g with ⟨s,o⟩; cases s <;> simp [linear]
    have mem : g.linear b∈branchDirs (p-u) := (g.direction _ _ (sub_ne_zero.mpr hd)).mp (by simpa [inv] using List.mem_toFinset.mp hb)
    apply Finset.mem_image.mpr
    refine ⟨mkEdge p (p+g.linear b),Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr mem,rfl⟩,?_⟩
    rw [edge_mk,point_add,inv]

end Frame
end ToothpickGrowth.Room.Frozen
end

section

namespace ToothpickGrowth.Room.Frozen
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def Canonical (S : Finset Edge) : Prop := ∀ e∈S, mkEdge e.1 e.2=e
def Nonloops (S : Finset Edge) : Prop := ∀ e∈S, e.1≠e.2

structure ScriptOK (s : Script) : Prop where
  walls : Canonical s.walls
  jets : ∀ t, Canonical (s.jetsAt t)
  jetEnds : ∀ t, Nonloops (s.jetsAt t)
  seeds : ∀ r∈s.seeds, r.1≠r.2

namespace Frame
namespace TransportRoomFacts
end TransportRoomFacts
open TransportRoomFacts
def inverseEdge (g : Frame) (e : Edge) := mkEdge (g.inverse e.1) (g.inverse e.2)
def state (g : Frame) (z : State) : State := ⟨g.edges z.edges,g.records z.live⟩
def script (g : Frame) (s : Script) : Script where
  walls := g.edges s.walls
  jetsAt t := g.edges (s.jetsAt t)
  seeds := g.records s.seeds
  allowed p := s.allowed (g.inverse p)
  allowsEdge e := s.allowsEdge (g.inverseEdge e)

theorem inverseEdge_edge (g : Frame) (e : Edge) : g.inverseEdge (g.edge e)=mkEdge e.1 e.2 := by
  rcases mk_cases (g.point e.1) (g.point e.2) with eq|eq <;>
    simp only [inverseEdge,edge,eq,inverse_point]
  exact mk_swap _ _

theorem mem_edges {g : Frame} {S : Finset Edge} {e} (hc : Canonical S)
    (ce : mkEdge e.1 e.2=e) : g.edge e∈g.edges S ↔ e∈S := by
  constructor
  · intro hit
    obtain ⟨f,hf,eq⟩:=Finset.mem_image.mp hit
    have same := (g.edge_inj_iff f e).mp eq
    rw [hc f hf,ce] at same
    exact same ▸ hf
  · exact fun h => Finset.mem_image_of_mem _ h

theorem filter_edges {g : Frame} {S : Finset Edge} {p q : Edge → Prop}
    [DecidablePred p] [DecidablePred q] (same : ∀ e∈S, q (g.edge e) ↔ p e) :
    (g.edges S).filter q = g.edges (S.filter p) := by
  ext e
  constructor
  · intro he
    obtain ⟨im,keep⟩:=Finset.mem_filter.mp he
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp im
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,(same _ hx).mp keep⟩,rfl⟩
  · intro he
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp he
    obtain ⟨hs,keep⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs,(same _ hs).mpr keep⟩

theorem offers_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) :
    offers (g.script s) t (g.state z) = g.edges (offers s t z) := by
  ext e
  constructor
  · intro sup
    rcases Finset.mem_union.mp sup with ours|jet
    · obtain ⟨r,mem,br⟩:=Finset.mem_biUnion.mp ours
      obtain ⟨⟨p,u⟩,live,rfl⟩:=Finset.mem_image.mp mem
      change e∈branches (g.point p) (g.point u) at br
      rw [←g.branches_image (ok _ live)] at br
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp br
      exact Finset.mem_image.mpr ⟨x,Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),live,hx⟩),rfl⟩
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp jet
      exact Finset.mem_image.mpr ⟨x,Finset.mem_union_right _ hx,rfl⟩
  · intro hit
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hit
    rcases Finset.mem_union.mp hx with ours|jet
    · obtain ⟨⟨p,u⟩,live,br⟩:=Finset.mem_biUnion.mp ours
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨g.record (p,u),Finset.mem_image_of_mem _ live,?_⟩
      change g.edge x∈branches (g.point p) (g.point u)
      rw [←g.branches_image (ok _ live)]
      exact Finset.mem_image_of_mem _ br
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ jet)

theorem rawCanonical {s : Script} {t : ℕ} {z : State} (jets : Canonical (s.jetsAt t)) :
    Canonical (offers s t z) := by
  intro e he
  rcases Finset.mem_union.mp he with ours|jet
  · obtain ⟨_,_,hit⟩:=Finset.mem_biUnion.mp ours
    obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hit
    exact canon_mk _ _
  · exact jets e jet

theorem free_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) (hist : Canonical z.edges) (jets : Canonical (s.jetsAt t)) :
    free (g.script s) t (g.state z)=g.edges (free s t z) := by
  unfold free
  rw [g.offers_image s t z ok]
  apply filter_edges
  intro e he
  have canon := rawCanonical jets e he
  have cross := @mem_edges g z.edges (oppDiag e) hist (canon_mk _ _)
  simp only [state,script,inverseEdge_edge,canon,mem_edges hist canon,edge_diag,←edge_opp,cross]

theorem accepted_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) (hist : Canonical z.edges) (jets : Canonical (s.jetsAt t)) :
    accepted (g.script s) t (g.state z)=g.edges (accepted s t z) := by
  have freeCanon : Canonical (free s t z) :=
    fun e he => rawCanonical jets e (Finset.mem_filter.mp he).1
  unfold accepted
  rw [g.free_image _ _ _ ok hist jets]
  apply filter_edges
  intro e _
  have cross := @mem_edges g _ (oppDiag e) freeCanon (canon_mk _ _)
  simp only [edge_diag,←edge_opp,cross]

theorem arrivals_image (g : Frame) (s : Script) (old new : Finset Edge) :
    arrivals (g.script s) (g.edges old) (g.edges new)=g.records (arrivals s old new) := by
  ext r
  rcases r with ⟨p,u⟩
  obtain ⟨v,rfl⟩ : ∃v,g.point v=p := ⟨g.inverse p,g.point_inverse p⟩
  obtain ⟨w,rfl⟩ : ∃w,g.point w=u := ⟨g.inverse u,g.point_inverse u⟩
  rw [mem_records,memArrivals,memArrivals,g.vertex,g.neighbor,g.neighbors_image,Finset.card_image_of_injective _ g.point_injective]
  simp [script]

theorem advance_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) (hist : Canonical z.edges) (jets : Canonical (s.jetsAt t)) :
    advance (g.script s) t (g.state z)=g.state (advance s t z) := by
  unfold advance
  rw [g.accepted_image s t z ok hist jets]
  change State.mk (g.edges z.edges ∪ g.edges (accepted s t z))
      (arrivals (g.script s) (g.edges z.edges) (g.edges (accepted s t z))) = _
  rw [arrivals_image]
  simp only [state,edges,Finset.image_union]

private theorem TransportRoomFacts.branch_nonloop {p u b : Point} (hb : b∈branchDirs (p.1-u.1,p.2-u.2)) :
    p≠(p.1+b.1,p.2+b.2) := by
  rcases b with ⟨a,d⟩; by_cases x : p.1-u.1=0 <;> by_cases y : p.2-u.2=0 <;>
    simp [branchDirs,x,y] at hb <;> rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    intro same <;> have x':=congrArg Prod.fst same <;> have y':=congrArg Prod.snd same <;>
    dsimp at x' y' <;> omega

private theorem TransportRoomFacts.goodRun (s : Script) (fine : ScriptOK s) (t : ℕ) :
    Canonical (run s t).edges ∧ ∀ r∈(run s t).live, r.1≠r.2 := by
  induction t with
  | zero => exact ⟨fine.walls,fine.seeds⟩
  | succ t ih =>
    have rc := @rawCanonical s (t+1) (run s t) (fine.jets _)
    have raw {e} (he : e∈accepted s (t+1) (run s t)) : e∈offers s (t+1) (run s t) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with old|new
      · exact ih.1 e old
      · exact rc e (raw new)
    · rintro ⟨p,u⟩ hr
      obtain ⟨_,_,_,hn⟩:=memArrivals.mp hr
      obtain ⟨e,he,ends⟩:=(neighbor_iff _ _ _).mp hn
      have nl : e.1≠e.2 := by
        rcases Finset.mem_union.mp (raw he) with internal|jet
        · obtain ⟨⟨v,w⟩,_,br⟩:=Finset.mem_biUnion.mp internal
          obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp br
          have diff:=branch_nonloop (List.mem_toFinset.mp hb)
          rcases mk_cases v (v.1+b.1,v.2+b.2) with eq|eq <;> rw [eq]
          · exact diff
          · exact Ne.symm diff
        · exact fine.jetEnds _ _ jet
      rcases ends with ⟨eq,eq'⟩|⟨eq,eq'⟩ <;> rw [eq,eq'] at nl
      · exact nl
      · exact Ne.symm nl

theorem run_image (g : Frame) (s : Script) (fine : ScriptOK s) (t : ℕ) :
    run (g.script s) t = g.state (run s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance _ (t+1) _=g.state (advance s (t+1) (run s t))
    rw [ih]
    obtain ⟨canon,live⟩:=goodRun s fine t
    exact g.advance_image _ _ _ live canon (fine.jets _)

end Frame
end ToothpickGrowth.Room.Frozen
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

theorem spoutScriptOK (h : ℕ) (c : ℤ) : ScriptOK (oneSide h c) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e inWall
    rcases Finset.mem_union.mp inWall with back|lip
    · obtain ⟨i,_,m⟩:=Finset.mem_biUnion.mp back
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> exact canon_mk _ _
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp lip
      exact canon_mk _ _
  · intro t e jet
    change e∈oneJet h t c at jet
    unfold oneJet at jet
    split at jet
    · obtain rfl:=Finset.mem_singleton.mp jet;exact canon_mk _ _
    · exact (Finset.notMem_empty _ jet).elim
  · intro t e jet
    change e∈oneJet h t c at jet
    unfold oneJet at jet
    split at jet
    · obtain rfl:=Finset.mem_singleton.mp jet
      rcases mk_cases (((t:ℤ)-1,(t:ℤ)/2-1):Point) ((t:ℤ)-1,(t:ℤ)/2) with eq|eq <;>
        rw [eq] <;> intro same <;> have bad:=congrArg Prod.snd same <;> dsimp at bad <;> omega
    · exact (Finset.notMem_empty _ jet).elim
  · simp [oneSide]

theorem physicalFree (f : Frame) (h t : ℕ) (c : ℤ) :
    let s:=oneSide h c; let z:=run s t
    accepted (f.script s) (t+1) (f.state z)=free (f.script s) (t+1) (f.state z) := by
  let s:=oneSide h c
  have ok:=spoutScriptOK h c
  obtain ⟨hist,live⟩:=Frame.TransportRoomFacts.goodRun s ok t
  dsimp only
  rw [f.accepted_image _ _ _ live hist (ok.jets _),f.free_image _ _ _ live hist (ok.jets _),accepted_eq_free]

theorem actualFree (n tick : ℕ) (late : 2≤n) :
    accepted (unforced 2) tick (nativeState n)=free (unforced 2) tick (nativeState n) := by
  rw [nativeAccepted _ _ _ late,nativeFree _ _ _ late,no_same_stage_cross]

theorem actualEdge {p q : Point} {n : ℕ} (positive : 1≤n) (new : mkEdge p q∈addedEdges (structureAt n)) :
    mkEdge p q∈structureAt (n+1) := by
  rw [structure_next positive]
  exact Finset.mem_union_right _ new

theorem actualBox {p q : Point} {n : ℕ} (positive : 1≤n) (new : mkEdge p q∈addedEdges (structureAt n)) :
    p.1≤n+1 ∧ p.2≤n+1 ∧ q.1≤n+1 ∧ q.2≤n+1 := by
  have z:=bothVertices (actualEdge positive new)
  have tr:=bothVertices (actualEdge positive (transpose_new new))
  have a:=(vertex_bound z.1).1
  have b:=(vertex_bound z.2).1
  have c:=(vertex_bound tr.1).1
  have d:=(vertex_bound tr.2).1
  dsimp at c d;push_cast at a b c d;omega

theorem middleNewStays {p q : Point} {n : ℕ} (positive : 1≤n) (inner : middleInside p)
    (near : Adjacent p q) (new : mkEdge p q∈addedEdges (structureAt n)) : middleClosed q := by
  have pos : 1≤p.1 ∧ 1≤p.2 := by dsimp [middleInside] at inner;omega
  have across {a b : Point} (above : a.1/2<a.2) (aPos : 1≤a.1)
      (adj : Adjacent a b) (old : mkEdge a b ∈ structureAt (n+1)) : b.1/2≤b.2 := by
    by_contra! low
    apply noCrossBeam (p:=b) (q:=a) aPos low above (by dsimp [Adjacent] at adj ⊢;omega)
    rwa [mk_swap]
  constructor
  · exact across inner.1 pos.1 near (actualEdge positive new)
  · exact across (a:=p.swap) (b:=q.swap) inner.2 pos.2
      (by dsimp [Adjacent] at near ⊢;omega) (actualEdge positive (transpose_new new))

end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem obRearNative (s : Seed) (size : 2 ≤ s.H) {p : Point}
    (lo : 0≤p.1 ∧ 0≤p.2) (sum : p.1+p.2=(s.H:ℤ)-1) :
    let P := s.obTranslate p
    mkEdge P (P.1+1,P.2)∈structureAt s.start ∧
      mkEdge P (P.1,P.2+1)∈structureAt s.start := by
  let n := 2*s.r-2
  have rp : 2 ≤ s.r := by dsimp [Seed.r]; omega
  have pos : 1≤n := by dsimp [n]; omega
  have even : n%2=0 := by dsimp [n]; omega
  have endT : s.start=n+1 := by dsimp [n,Seed.start]; omega
  let i := (s.U:ℤ)+p.1
  have cell := rearLives s (2*p.1+1) (by omega) (by omega) (by omega)
  have bit : slantBit n i := by
    unfold slantBit
    rw [show (n+1)/2=s.r-1 by dsimp [n]; omega]
    convert cell using 2 <;> dsimp [i,Seed.r,Seed.y] <;> omega
  have hot := (slantLeaf_iff_bit (fun _ h => slant_neighbors h) pos i).mpr bit
  have east := slant_added (n:=n) (i:=i) (j:=i+1) hot (by simp [even])
  have north := slant_added (n:=n) (i:=i) (j:=i) hot (by simp [even])
  let P := s.obTranslate p
  have a : alongSlant n i=P := by
    dsimp [alongSlant,n,i,P,Seed.obTranslate,Seed.r]; apply Prod.ext <;> dsimp <;> omega
  have e : alongSlant (n+1) (i+1)=(P.1+1,P.2) := by
    dsimp [alongSlant,n,i,P,Seed.obTranslate,Seed.r]; apply Prod.ext <;> dsimp <;> omega
  have f : alongSlant (n+1) i=(P.1,P.2+1) := by
    dsimp [alongSlant,n,i,P,Seed.obTranslate,Seed.r]; apply Prod.ext <;> dsimp <;> omega
  change mkEdge (alongSlant n i) (alongSlant (n+1) (i+1))∈_ at east
  change mkEdge (alongSlant n i) (alongSlant (n+1) i)∈_ at north
  rw [a,e] at east; rw [a,f] at north
  rw [endT,structure_next pos]
  exact ⟨Finset.mem_union_right _ east,Finset.mem_union_right _ north⟩
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Frozen.Compact
namespace NativeFrontChartsFacts
end NativeFrontChartsFacts
open NativeFrontChartsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber
open ToothpickGrowth.Room.FrontScriptsFacts (priorColumn)

/-- The native axial and oblique chambers use exactly these two physical charts. -/
def north (p : Point) : Point := (p.2+3,p.1-1)
private theorem NativeFrontChartsFacts.northValue {h t : ℕ} {c : ℤ} {p : Point} (base : 5<c) (age : 4 ≤ t) (endp : t ≤ 2*h+1)
    (face : p.2=(t:ℤ)-2) (right : 1<p.1) (cut : p.1+p.2<c) :
    p∈points (run (oneSide h c) t) ↔ pascal ((t+1)/2) (p.1-1)≠0 := by
  let n:=(t-4)/2
  have loc : northSite t p.1=p := Prod.ext rfl (by dsimp [northSite];omega)
  have val : northBit h c t p.1=pascal ((t+1)/2) (p.1-1) := by
    by_cases ev : t%2=0
    · have tm : 4+2*n=t := by dsimp [n];omega
      have v:=northSigned (h:=h) (by omega) base n (by omega) p.1 right (by omega)
      rwa [tm,show n+2=(t+1)/2 by omega] at v
    · have tm : 4+2*n+1=t := by dsimp [n];omega
      have v:=northOddSigned (h:=h) (by omega) base n (by omega) p.1 right (by omega)
      rwa [tm,show n+3=(t+1)/2 by omega] at v
  rw [←val];simp [northBit,loc]

private theorem NativeFrontChartsFacts.columnRecord {t : ℕ} {a b : ℤ} (age : 1 ≤ t) (hot : pascal ((t+1)/2) a≠0)
    (previous : pascal (t/2) b≠0) (step : if t%2=0 then a=b else a=b-1 ∨ a=b+1) :
    ((((t:ℤ)+1,a),((t:ℤ),b)) : Point×Point)∈(nativeState (t+1)).live := by
  have near := (priorColumn t age a ((t:ℤ),b)).mpr ⟨b,rfl,previous,step⟩
  have degree := (columnLeaf_iff_bit (fun _ h=>column_neighbors h) (by omega : 1 ≤ t+1) a).mpr hot
  rw [nativeLive];refine ⟨mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨_,near⟩,?_,by simpa using degree⟩,near⟩
  intro before;have bnd:=(vertex_bound before).1;dsimp at bnd;omega

/-- A genuine clipped northern receipt has exactly the incoming direction
of the native east front. The crop tests the source of each segment. -/
theorem northRecord {h a : ℕ} {c : ℤ} {p u : Point} (base : 5<c) (age : 4 ≤ a) (endp : a ≤ 2*h)
    (face : p.2=(a:ℤ)-1) (right : 1<p.1)
    (record : (p,u)∈(run (oneSide h c) (a+1)).live) :
    (north p,north u)∈(nativeState (a+1+1)).live := by
  have cur:=point_mem.mpr ⟨u,record⟩
  have previous := (northNeighbor age face right (by have:=((allTips _ _ _ _ _ record).1).1;omega)).mp
    (memArrivals.mp record).2.2.2
  have up : u.2=(a:ℤ)-2 := by
    have b:=topDirection record (by push_cast;omega)
    omega
  have dir :=previous.2
  have left : 1<u.1 := by
    unfold northSteps at dir;split at dir
    next ev =>
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at dir
      by_contra! no
      have one : u.1=1 := by rcases dir with eq|eq <;> have x:=congrArg Prod.fst eq <;> dsimp at x <;> omega
      let n:=(a-4)/2
      have loc : u=(1,2*(n:ℤ)+2) := Prod.ext one (by dsimp [n];omega)
      have dead:=@oldWallQuiet h a c _ (rearEven (by dsimp [n];omega : n<h))
      exact dead (loc ▸ previous.1)
    next od =>
      have eq:=Finset.mem_singleton.mp dir
      have x:=congrArg Prod.fst eq;dsimp at x;omega
  have alive:=northValue base (by omega) (by omega) (by push_cast;omega) right (liveInsideCap record) |>.mp cur
  obtain ⟨v,prior⟩:=point_mem.mp previous.1
  have old:=(northValue base age (by omega) up left (liveInsideCap prior)).mp previous.1
  have turn : if (a+1)%2=0 then p.1-1=u.1-1 else p.1-1=(u.1-1)-1 ∨ p.1-1=(u.1-1)+1 := by
    unfold northSteps at dir;split at dir
    next ev =>
      rw [if_neg (by omega)]
      rcases Finset.mem_insert.mp dir with h|h
      · have x:=congrArg Prod.fst h;dsimp at x;omega
      · have x:=congrArg Prod.fst (Finset.mem_singleton.mp h);dsimp at x;omega
    next od =>
      rw [if_pos (by omega)]
      have x:=congrArg Prod.fst (Finset.mem_singleton.mp dir);dsimp at x;omega
  have np : north p=((((a+1:ℕ):ℤ)+1),p.1-1) := Prod.ext (by dsimp [north];omega) rfl
  have nu : north u=(((a+1:ℕ):ℤ),u.1-1) := Prod.ext (by dsimp [north];omega) rfl
  rw [np,nu];exact columnRecord (by omega) alive old turn

end ToothpickGrowth.Room.Frozen.Compact
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber Compact
open ToothpickGrowth.Room.Frozen.Compact.NativeFrontChartsFacts (northValue)
open ToothpickGrowth.Room.Frozen.AxialChamber.SlantPascalFacts (extremes)

/-- The live seam in the spout, transported to the axial native sector as
the usual beam and to the central sector as its transpose four ticks earlier. -/
def spine (t : ℕ) : Point := (((t:ℤ)+1)/2+1,(t:ℤ)-2)

theorem mapsSpine (t : ℕ) : north (spine t)=beam (t+1) := by
  apply Prod.ext <;> dsimp [north,spine,beam] <;> omega
/-- Every point on this moving seam receives its recorded edge at the scheduled clock
and never emits as a fresh tip at any other clock. -/
theorem spoutSeamRecord {h a : ℕ} {c : ℤ} (base : 5<c) (start : 4≤a) (stop : a≤2*h)
    (cut : (spine (a+1)).1+(spine (a+1)).2<c) (t : ℕ) (u : Point) :
    (spine (a+1),u)∈(run (oneSide h c) t).live ↔ t=a+1 ∧ u=spine a := by
  have alive : spine (a+1)∈points (run (oneSide h c) (a+1)) := by
    apply (northValue base (by omega) (by omega) rfl (by dsimp [spine];omega) cut).mpr
    rw [show (spine (a+1)).1-1=((((a+1+1)/2:ℕ)):ℤ) by dsimp [spine];omega]
    rw [(extremes _).1];decide
  obtain ⟨v,hit⟩ := point_mem.mp alive
  have unique {q : Point} (fresh : (spine (a+1),q)∈(run (oneSide h c) (a+1)).live) :
      q=spine a := by
    have n:=nativeLive.mp (northRecord base start stop (by dsimp [spine];omega)
      (by dsimp [spine];omega) fresh)
    rw [mapsSpine] at n
    have list : neighbors (structureAt (a+1+1)) (beam (a+1+1))={beam (a+1)} := by
      simpa [beam] using tip_neighbors (peak_link (a+1+1) (by omega))
    have near:=n.2
    rw [list,Finset.mem_singleton,←mapsSpine] at near
    have x:=congrArg Prod.fst near
    have y:=congrArg Prod.snd near
    apply Prod.ext <;> dsimp [north] at x y <;> omega
  constructor
  · intro fresh
    have time:=northWallClock (a:=a+1) rfl (liveOld (by rfl) hit) fresh
    exact ⟨time,unique (time ▸ fresh)⟩
  · rintro ⟨rfl,rfl⟩
    exact unique hit ▸ hit

end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

theorem spoutAcceptedCanon {h t : ℕ} {c : ℤ} :
    Canonical (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) := by
  intro e new
  exact Frame.rawCanonical ((spoutScriptOK h c).jets _) _ (Finset.mem_filter.mp (Finset.mem_filter.mp new).1).1

/-- The entire sloping divider, including the initial footprint at ordinate
zero, blocks any accepted edge from joining opposite open sides. -/
theorem spoutDivider {H t : ℕ} (big : 4≤H) {P Q : Point}
    (lower : P.1-1<(P.2+3)/2) (upper : (Q.2+3)/2<Q.1-1)
    (near : Adjacent P Q) (lo : 0≤Q.2) (hi : Q.2≤2*(H:ℤ)+3) :
    mkEdge P Q ∉accepted (oneSide (8*H) (24*(H:ℤ))) (t+1) (run (oneSide (8*H) (24*(H:ℤ))) t) := by
  let s:=oneSide (8*H) (24*(H:ℤ))
  intro new
  have dx : P.1+1=Q.1 := by dsimp [Adjacent] at near;omega
  have dy : P.2=Q.2+1 := by dsimp [Adjacent] at near;omega
  let a:= (Q.2+2).toNat
  have av : (a:ℤ)=Q.2+2:= Int.toNat_of_nonneg (by omega)
  have shade : oppDiag (mkEdge P Q)=mkEdge (spine a) (spine (a+1)) := by
    rw [opp_mk];congr 1 <;> apply Prod.ext <;> dsimp [spine] <;> push_cast <;> omega
  have diag : isDiag (mkEdge P Q)=true := by simp [diag_mk];omega
  have opposite : ∃n,mkEdge (spine a) (spine (a+1))∈(run s n).edges := by
    by_cases first : Q.2=0
    · have two : a=2:=by omega
      refine ⟨0,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr ?_,?_⟩)⟩
      · change 1<2*(8*H);omega
      · rw [two];rfl
    · have start : 4≤a := by omega
      have scheduled:=(spoutSeamRecord (h:=8*H) (c:=24*(H:ℤ)) (by omega) start (by omega)
        (by dsimp [spine];push_cast;omega) (a+1) (spine a)).mpr ⟨rfl,rfl⟩
      have neighbor := (memArrivals.mp scheduled).2.2.2
      have add := (neighbor_mk (spoutAcceptedCanon (h:=8*H) (t:=a) (c:=24*(H:ℤ))) _ _).mp neighbor
      refine ⟨a+1,Finset.mem_union_right _ ?_⟩
      rwa [mk_swap]
  obtain ⟨n,wall⟩:=opposite
  apply Oblique.noFuture (k:=n) new diag
  rwa [shade]

/-- The lower roof follows y=floor((x−1)/2) from x=1. -/
theorem spoutRoofBarrier {H t : ℕ} {P Q : Point}
    (above : (P.1-1)/2<P.2) (below : Q.2<(Q.1-1)/2)
    (near : Adjacent P Q) (lo : 1≤P.1) (hi : P.1≤2*(8*(H:ℤ))) :
    mkEdge P Q∉accepted (oneSide (8*H) (24*(H:ℤ))) (t+1) (run (oneSide (8*H) (24*(H:ℤ))) t) := by
  let i:=(P.1-1).toNat
  have iv : (i:ℤ)=P.1-1 := Int.toNat_of_nonneg (by omega)
  have dx : Q.1=P.1+1 := by dsimp [Adjacent] at near;omega
  have dy : Q.2=P.2-1 := by dsimp [Adjacent] at near;omega
  have shadow : oppDiag (mkEdge P Q)=mkEdge (sideLip (8*H) false i) (sideLip (8*H) false (i+1)) := by
    rw [opp_mk];congr 1 <;>apply Prod.ext <;> dsimp [sideLip] <;> push_cast <;> omega
  intro new
  apply Oblique.noFuture (k:=0) new (by simp [diag_mk];omega)
  rw [shadow]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)

end ToothpickGrowth.Room.Frozen.Sector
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

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

inductive Side where
  | north
  | middle
deriving DecidableEq

def frame : Side → Frame
  | .north => ⟨true,(3,-1)⟩
  | .middle => ⟨false,(-3,-1)⟩

def clock : Side → ℕ → ℕ
  | .north,n => n-1
  | .middle,n => n+3

def program (H : ℕ) := oneSide (8*H) (24*(H:ℤ))

def box (H : ℕ) (p : Point) : Prop :=
  0≤p.1 ∧ p.1≤4*(H:ℤ) ∧ 0≤p.2 ∧ p.2≤4*(H:ℤ)

def inside (s : Side) (H : ℕ) (p : Point) : Prop :=
  (match s with | .north => northInside p | .middle => middleInside p) ∧ box H p

def closed (s : Side) (H : ℕ) (p : Point) : Prop :=
  (match s with | .north => northClosed p | .middle => middleClosed p) ∧ box H p

def basic (s : Side) (H : ℕ) (e : Edge) : Prop :=
  mkEdge e.1 e.2=e ∧ e.1≠e.2 ∧ Adjacent e.1 e.2 ∧ closed s H e.1 ∧ closed s H e.2 ∧
  (inside s H e.1 ∨ inside s H e.2)

def extra (e : Edge) : Prop := e=mkEdge (0,1) (1,0) ∨ e=mkEdge (1,2) (2,1)

def tracked (s : Side) (H : ℕ) (e : Edge) : Prop :=
  basic s H e ∨ s=.middle ∧ extra e

def physical (s : Side) (H n : ℕ) : State := (frame s).state (run (program H) (clock s n))

abbrev fits (s : Side) (H n : ℕ) :=
  AcceptedReplay.Fits (inside s H) (tracked s H) (nativeState n) (physical s H n)

abbrev coupled (s : Side) (H n : ℕ) :=
  AcceptedReplay.Coupled (inside s H) (tracked s H) (unforced 2) ((frame s).script (program H))
    (n+1) (clock s n+1) (nativeState n) (physical s H n)

/-- The one-tick interface, with the previous clock's full relation available. -/
def Tick (s : Side) (H : ℕ) : Prop :=
  ∀ n : ℕ, 2≤n → n<2*H-1 → fits s H n → coupled s H n

@[simp] theorem clock_succ (s : Side) {n : ℕ} (pos : 1≤n) : clock s (n+1)=clock s n+1 := by
  cases s <;> dsimp [clock] <;> omega

@[simp] theorem northPoint (p : Point) : (frame .north).point p=(p.2+3,p.1-1) := by
  apply Prod.ext <;> dsimp [frame,Frame.point,Frame.linear] <;> omega

@[simp] theorem middlePoint (p : Point) : (frame .middle).point p=(p.1-3,p.2-1) := by
  apply Prod.ext <;> dsimp [frame,Frame.point,Frame.linear] <;> omega

@[simp] theorem northInverse (p : Point) : (frame .north).inverse p=(p.2+1,p.1-3) := by
  apply Prod.ext <;> dsimp [frame,Frame.inverse,Frame.linear] <;> omega

@[simp] theorem middleInverse (p : Point) : (frame .middle).inverse p=(p.1+3,p.2+1) := by
  apply Prod.ext <;> dsimp [frame,Frame.inverse,Frame.linear] <;> omega

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

theorem withinClosed {s : Side} {H : ℕ} {p : Point} (insideP : inside s H p) : closed s H p := by
  obtain ⟨openP,boxP⟩:=insideP
  refine ⟨?_,boxP⟩
  cases s <;> dsimp [northInside,middleInside,northClosed,middleClosed] at openP ⊢ <;> omega

theorem basicAt {s : Side} {H : ℕ} {p q : Point} (inner : inside s H p) (outer : closed s H q)
    (near : Adjacent p q) (different : p≠q) : basic s H (mkEdge p q) := by
  refine ⟨canon_mk _ _,?_⟩
  rcases mk_cases p q with eq|eq <;> rw [eq]
  · exact ⟨different,near,withinClosed inner,outer,Or.inl inner⟩
  · exact ⟨Ne.symm different,by dsimp [Adjacent] at near ⊢;omega,outer,withinClosed inner,Or.inr inner⟩

theorem nativeArrives {s : Side} {H n : ℕ} (age : 2≤n) (stop : n<2*H-1)
    {p : Point} {e : Edge} (ip : inside s H p)
    (hit : e∈accepted (unforced 2) (n+1) (nativeState n)) (touch : AcceptedReplay.touches e p) :
    tracked s H e := by
  rw [nativeAccepted _ _ _ age] at hit
  have history : e∈structureAt (n+1) := by rw [structure_next (by omega : 1≤n)];exact Finset.mem_union_right _ hit
  have can:=(structure_invariants _).2.1 _ history
  obtain ⟨x,X,y,Y,nonloop⟩:=(structure_invariants _).2.2 _ history
  have near : Adjacent e.1 e.2:=⟨x,X,y,Y⟩
  have run {a b : Point} (ins : inside s H a) (adj : Adjacent a b) (different : a≠b)
      (add : mkEdge a b∈addedEdges (structureAt n)) : basic s H (mkEdge a b) := by
    have bounds:=actualBox (by omega) add
    apply basicAt ins _ adj different
    have left := ins.1
    have pos : 1≤a.1 ∧ 1≤a.2 := by
      cases s <;> dsimp [northInside,middleInside] at left <;> omega
    refine ⟨?_,by dsimp [box,Adjacent] at adj ⊢;omega⟩
    cases s with
    | north=>exact northEdgesStay left adj (actualEdge (by omega) add)
    | middle=>exact middleNewStays (by omega) left adj add
  left
  rcases touch with eq|eq
  · rw [←can];exact run (eq ▸ ip) near nonloop (can.symm ▸ hit)
  · rw [←can,mk_swap e.2 e.1]
    exact run (eq ▸ ip) (by dsimp [Adjacent] at near ⊢;omega) (Ne.symm nonloop)
      (by rwa [mk_swap,can])

theorem masksAgree {s : Side} {H : ℕ} (big : 4≤H) {p : Point} (inner : inside s H p) :
    (unforced 2).allowed p=((frame s).script (program H)).allowed p := by
  obtain ⟨_,bounds⟩:=inner
  dsimp [box] at bounds
  change true=decide (((frame s).inverse p).1+((frame s).inverse p).2<24*(H:ℤ))
  cases s <;> simp <;> omega

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeLocalBoundsFacts
end WedgeLocalBoundsFacts
open WedgeLocalBoundsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

private theorem WedgeLocalBoundsFacts.slopes {t : ℕ} {p q : Point} (dir : heading t (p.1-q.1) (p.2-q.2)) :
    Adjacent p q ∧ p≠q := by
  refine ⟨⟨dir.1,dir.2.1,dir.2.2.1,dir.2.2.2.1⟩,?_⟩
  rintro rfl
  dsimp [heading] at dir;split at dir <;> omega

theorem spoutEdgeInfo {h t : ℕ} {c : ℤ} {p q : Point}
    (add : mkEdge p q∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    siteBound (t+1) p ∧ siteBound (t+1) q ∧ Adjacent p q ∧ p≠q := by
  have stats:=currentEdges (allTips h c t) add
  rcases mk_cases p q with eq|eq <;> rw [eq] at stats
  · exact ⟨stats.1,stats.2.1,slopes stats.2.2⟩
  · obtain ⟨near,diff⟩:=slopes stats.2.2
    exact ⟨stats.2.1,stats.1,by dsimp [Adjacent] at near ⊢;omega,Ne.symm diff⟩

theorem physicalNeighbor {s : Side} {H n : ℕ} (big : 4≤H) (pos : 2≤n) (endp : n<2*H-1)
    {a b : Point} (inner : inside s H ((frame s).point a))
    (add : mkEdge a b∈accepted (program H) (clock s n+1) (run (program H) (clock s n))) :
    basic s H (mkEdge ((frame s).point a) ((frame s).point b)) := by
  obtain ⟨speedA,speedB,near,diff⟩:=spoutEdgeInfo add
  apply basicAt inner _ _ ((frame s).point_injective.ne diff)
  swap
  · cases s <;> simp only [northPoint,middlePoint] <;> dsimp [Adjacent] at near ⊢ <;>omega
  obtain ⟨ip,boxA⟩:=inner
  cases s with
  | north =>
    change northInside ((frame .north).point a) at ip
    rw [northPoint] at ip
    dsimp [northInside] at ip
    have lowB : b.1-1≤(b.2+3)/2 := by
      by_contra! violates
      exact spoutDivider big ip.2 violates near (by dsimp [Adjacent] at near;omega)
        (by dsimp [siteBound,clock] at speedB;omega) add
    change northClosed _ ∧ box H _
    rw [northPoint]
    dsimp [northClosed,box,Adjacent,siteBound,clock] at near speedA speedB ⊢
    omega
  | middle =>
    change middleInside ((frame .middle).point a) at ip
    rw [middlePoint] at ip
    dsimp [middleInside] at ip
    have bot : (b.1-3)/2≤b.2-1 := by
      by_contra! fails
      exact spoutRoofBarrier (H:=H) (by omega) (by omega) near (by omega)
        (by dsimp [siteBound,clock] at speedA;omega) add
    have top : (b.2-1)/2≤b.1-3 := by
      by_contra! fails
      apply spoutDivider (P:=b) (Q:=a) big (by omega) (by omega) (by dsimp [Adjacent] at near ⊢;omega)
        (by omega) (by dsimp [siteBound,clock] at speedA;omega)
      rwa [mk_swap]
    change middleClosed _ ∧ box H _
    rw [middlePoint]
    dsimp [middleClosed,box,Adjacent,siteBound,clock] at near speedA speedB ⊢
    omega

theorem physicalArrives {s : Side} {H n : ℕ} (big : 4≤H) (pos : 2≤n) (endp : n<2*H-1)
    {p : Point} {e : Edge} (inner : inside s H p)
    (new : e∈accepted ((frame s).script (program H)) (clock s n+1) (physical s H n))
    (touch : AcceptedReplay.touches e p) : tracked s H e := by
  let f:=frame s
  let a:=program H
  let t:=clock s n
  have ok:=spoutScriptOK (8*H) (24*(H:ℤ))
  have advance : accepted (f.script a) (t+1) (physical s H n)=f.edges (accepted a (t+1) (run a t)) := by
    obtain ⟨past,hits⟩:=Frame.TransportRoomFacts.goodRun a ok t
    exact f.accepted_image _ _ _ hits past (ok.jets _)
  rw [advance] at new
  obtain ⟨k,add,rfl⟩:=Finset.mem_image.mp new
  have can:=spoutAcceptedCanon k add
  rw [←can] at add
  change AcceptedReplay.touches (mkEdge (f.point k.1) (f.point k.2)) p at touch
  have sides : f.point k.1=p ∨ f.point k.2=p := by
    rcases mk_cases (f.point k.1) (f.point k.2) with eq|eq <;> unfold AcceptedReplay.touches at touch <;>rw [eq] at touch
    · exact touch
    · exact touch.symm
  change tracked s H (mkEdge (f.point k.1) (f.point k.2))
  left
  rcases sides with l|r
  · exact physicalNeighbor big pos endp (l ▸ inner) add
  · rw [mk_swap (f.point k.2) (f.point k.1)]
    exact physicalNeighbor big pos endp (r ▸ inner) (by rwa [mk_swap])

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeShadowsFacts
end WedgeShadowsFacts
open WedgeShadowsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

def northApex : Edge := mkEdge (3,0) (4,1)

private theorem WedgeShadowsFacts.cornerBox {H : ℕ} {a b : Point} (p : box H a) (q : box H b) :
    box H (a.1,b.2) ∧ box H (b.1,a.2) := by dsimp [box] at *;omega

private theorem WedgeShadowsFacts.shadowAt {s : Side} {H : ℕ} {p q : Point}
    (inner : inside s H p) (outer : closed s H q) (near : Adjacent p q)
    (diag : isDiag (mkEdge p q)=true) :
    tracked s H (oppDiag (mkEdge p q)) ∨ (s=.north ∧ mkEdge p q=northApex) := by
  have corners:=cornerBox inner.2 outer.2
  have dx : p.1≠q.1 ∧ p.2≠q.2 := by simpa only [diag_mk,Bool.and_eq_true,bne_iff_ne] using diag
  have near' : Adjacent (p.1,q.2) (q.1,p.2) := by dsimp [Adjacent] at near ⊢;omega
  have diff : (p.1,q.2)≠(q.1,p.2) := fun h => dx.1 (Prod.mk.inj h).1
  have cover (A : inside s H (p.1,q.2) ∨ inside s H (q.1,p.2))
      (C : closed s H (p.1,q.2) ∧ closed s H (q.1,p.2)) : tracked s H (oppDiag (mkEdge p q)) := by
    left;rw [opp_mk]
    rcases A with f|g
    · exact basicAt f C.2 near' diff
    · rw [mk_swap (q.1,p.2) (p.1,q.2)]
      exact basicAt g C.1 (by dsimp [Adjacent] at near' ⊢;omega) (Ne.symm diff)
  cases s with
  | north=>
    rcases northShadowCases inner.1 outer.1 near with ⟨a,b,on⟩|⟨rfl,rfl⟩
    · left
      apply cover _ ⟨⟨a,corners.1⟩,⟨b,corners.2⟩⟩
      exact on.imp (fun x=>⟨x,corners.1⟩) (fun x=>⟨x,corners.2⟩)
    · right; exact ⟨rfl,mk_swap ..⟩
  | middle=>
    rcases middleShadowCases inner.1 outer.1 near with ⟨a,b,on⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · left
      apply cover _ ⟨⟨a,corners.1⟩,⟨b,corners.2⟩⟩
      exact on.imp (fun x=>⟨x,corners.1⟩) (fun x=>⟨x,corners.2⟩)
    all_goals left;right;refine ⟨rfl,?_⟩;unfold extra;decide

theorem watchShadow {s : Side} {H : ℕ} (big : 4≤H) {e : Edge} (w : tracked s H e) (diag : isDiag e=true) :
    tracked s H (oppDiag e) ∨ s=.north ∧ e=northApex := by
  rcases w with ⟨can,_,near,l,r,inL|inR⟩|⟨rfl,ex⟩
  · rw [←can] at diag ⊢;exact shadowAt inL r near diag
  · rw [←can,mk_swap e.2 e.1] at diag ⊢
    exact shadowAt inR l (by dsimp [Adjacent] at near ⊢;omega) diag
  · rcases ex with rfl|rfl
    all_goals left;left
    all_goals norm_num [basic,inside,closed,box,middleInside,middleClosed,Adjacent,oppDiag,mkEdge,ptLe] <;> omega

theorem physicalApexAbsent (H n : ℕ) (big : 4≤H) (before : n<2*H-1) :
    northApex∉offers ((frame .north).script (program H)) (clock .north n+1) (physical .north H n) := by
  let f:=frame .north; let s:=program H; let t:=clock .north n
  have ok:=spoutScriptOK (8*H) (24*(H:ℤ))
  have can:=Frame.rawCanonical (s:=s) (t:=t+1) (z:=run s t) (ok.jets (t+1))
  have early : t<2*2^n:=by dsimp [t,clock];have:=Nat.lt_two_pow_self (n:=n);omega
  have absent:=apexUnproposed (h:=8*H) (k:=n) (t:=t) (c:=24*(H:ℤ)) (by omega) (by omega) early
    (by dsimp [t,clock];omega)
  have edgeEq : f.edge (mkEdge (1,0) (2,1))=northApex := by rw [Frame.edge_mk];rfl
  change northApex∉offers (f.script s) (t+1) (f.state (run s t))
  rw [f.offers_image s _ _ (Frame.TransportRoomFacts.goodRun s ok t).2,←edgeEq,Frame.mem_edges can (canon_mk ..)]
  exact absent

theorem shadowFromOffer {s : Side} {H n : ℕ} (big : 4≤H) (before : n<2*H-1)
    {e : Edge} (w : tracked s H e) (diag : isDiag e=true)
    (sup : e∈offers ((frame s).script (program H)) (clock s n+1) (physical s H n)) :
    tracked s H (oppDiag e) := by
  rcases watchShadow big w diag with yes|⟨rfl,rfl⟩
  · exact yes
  · exact (physicalApexAbsent H n big before sup).elim

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace NativeWedgeBaseFacts
end NativeWedgeBaseFacts
open NativeWedgeBaseFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

private def NativeWedgeBaseFacts.firstFan : Finset Edge :=
  {mkEdge (3,1) (3,2),mkEdge (3,2) (2,3),mkEdge (3,2) (4,3)}

private theorem NativeWedgeBaseFacts.fiveSubset (h : ℕ) (c : ℤ) (size : 2≤h) (cap : 5<c) :
    (run (oneSide h c) 5).edges ⊆ (oneSide h c).walls ∪ firstFan := by
  have four : (run (oneSide h c) 4).edges=
      (oneSide h c).walls ∪ {mkEdge (3,1) (3,2)} := by
    change (run (oneSide h c) 3).edges ∪ accepted _ 4 _ = _
    rw [(quietBeforeFour h c 3 (by decide)).1,firstEdges h c size cap]
  have fan : offers (oneSide h c) 5 (run (oneSide h c) 4) =
      {mkEdge (3,2) (2,3),mkEdge (3,2) (4,3)} := by
    unfold offers
    rw [firstLive h c size cap]
    change _ ∪ oneJet h 5 c = _
    rw [show oneJet h 5 c=∅ by unfold oneJet; rw [if_neg (by omega)]]
    decide +kernel
  intro e hit
  rcases Finset.mem_union.mp hit with old|new
  · rw [four] at old
    rcases Finset.mem_union.mp old with wall|one
    · exact Finset.mem_union_left _ wall
    · apply Finset.mem_union_right
      obtain rfl:=Finset.mem_singleton.mp one
      simp [firstFan]
  · have raw : e∈offers (oneSide h c) 5 (run (oneSide h c) 4) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp new).1).1
    rw [fan] at raw
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem raw)

private theorem NativeWedgeBaseFacts.wallSite {h : ℕ} {c : ℤ} {p : Point} (old : p∈vertices (oneSide h c).walls) :
    (p.1=0 ∨ p.1=1) ∨ ∃ i : ℕ, p=sideLip h false i := by
  obtain ⟨e,wall,ep⟩:=Finset.mem_biUnion.mp old
  have ends {a b : Point} (eq : e=mkEdge a b) : p=a ∨ p=b := by
    rcases mk_cases a b with m|m <;> rw [eq,m] at ep <;> simpa [or_comm] using ep
  rcases Finset.mem_union.mp wall with rear|roof
  · obtain ⟨i,_,e1⟩:=Finset.mem_biUnion.mp rear
    rcases Finset.mem_insert.mp e1 with m|m
    · rcases ends m with rfl|rfl <;> simp
    · rcases ends (Finset.mem_singleton.mp m) with rfl|rfl <;> simp
  · obtain ⟨i,_,m⟩:=Finset.mem_image.mp roof
    rcases ends m.symm with v|v
    · exact Or.inr ⟨_,v⟩
    · exact Or.inr ⟨_,v⟩

private theorem NativeWedgeBaseFacts.violatesWall {s : Side} {H h : ℕ} {c : ℤ} {p : Point}
    (inner : inside s H ((frame s).point p)) (v : p∈vertices (oneSide h c).walls) : False := by
  rcases wallSite v with (r|r)|⟨i,rfl⟩ <;> cases s <;>
    simp only [inside,northPoint,middlePoint,northInside,middleInside,box,sideLip,
      Bool.false_eq_true,if_false] at inner <;> omega

private theorem NativeWedgeBaseFacts.absentNative {s : Side} {H : ℕ} {p : Point} (inner : inside s H p) :
    p∉vertices (nativeState 2).edges := by
  have check : ∀ v∈vertices (structureAt 2),
      ¬(0<v.2 ∧ v.2<v.1/2) ∧ ¬(v.1/2<v.2 ∧ v.2/2<v.1) := by decide +kernel
  intro v
  cases s
  · exact (check p v).1 inner.1
  · exact (check p v).2 inner.1

private theorem NativeWedgeBaseFacts.fanClear : ∀ q∈vertices firstFan,
    ¬((q.1-3)/2<q.2-1 ∧ (q.2-1)/2<q.1-3) := by decide +kernel

private theorem NativeWedgeBaseFacts.absentPhysical {s : Side} {H : ℕ} (size : 4≤H) {p : Point}
    (inner : inside s H p) : p∉vertices (physical s H 2).edges := by
  obtain ⟨q,rfl⟩ : ∃ q,(frame s).point q=p := ⟨_,(frame s).point_inverse p⟩
  intro old
  have v:=((frame s).vertex _ q).mp old
  cases s
  · change q∈vertices (run (oneSide (8*H) (24*(H:ℤ))) 1).edges at v
    rw [(quietBeforeFour _ _ 1 (by decide)).1] at v
    exact violatesWall inner v
  · obtain ⟨e,he,ep⟩:=Finset.mem_biUnion.mp v
    have bound := fiveSubset (8*H) (24*(H:ℤ)) (by omega) (by omega) he
    rcases Finset.mem_union.mp bound with wall|fan
    · exact violatesWall inner (Finset.mem_biUnion.mpr ⟨e,wall,ep⟩)
    · apply fanClear q (Finset.mem_biUnion.mpr ⟨e,fan,ep⟩)
      simpa only [middlePoint,inside,middleInside] using inner.1

private theorem NativeWedgeBaseFacts.absentExtra {H : ℕ} (size : 4≤H) {e : Edge} (extraEdge : extra e) :
    e∉(physical .middle H 2).edges := by
  intro present
  obtain ⟨orig,member,mapped⟩:=Finset.mem_image.mp present
  have bound:=fiveSubset (8*H) (24*(H:ℤ)) (by omega) (by omega) member
  rcases Finset.mem_union.mp bound with wall|fan
  · have has : e∈(frame .middle).edges (oneSide (8*H) (24*(H:ℤ))).walls :=
      Finset.mem_image.mpr ⟨orig,wall,mapped⟩
    rcases extraEdge with rfl|rfl
    · have site:=((frame .middle).vertex _ (3,2)).mp (bothVertices has).1
      rcases wallSite site with (m|m)|⟨i,m⟩ <;>
        simp [sideLip,Prod.ext_iff] at * <;> omega
    · have site:=((frame .middle).vertex _ (4,3)).mp (bothVertices has).1
      rcases wallSite site with (m|m)|⟨i,m⟩ <;>
        simp [sideLip,Prod.ext_iff] at * <;> omega
  · have has : e∈(frame .middle).edges firstFan := Finset.mem_image.mpr ⟨orig,fan,mapped⟩
    have check : mkEdge (0,1) (1,0)∉(frame .middle).edges firstFan ∧
        mkEdge (1,2) (2,1)∉(frame .middle).edges firstFan := by decide +kernel
    rcases extraEdge with rfl|rfl
    · exact check.1 has
    · exact check.2 has

private theorem NativeWedgeBaseFacts.endpoints {F : Finset Edge} {e : Edge} (he : e∈F) :
    e.1∈vertices F ∧ e.2∈vertices F := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> exact ⟨e,he,by simp⟩

theorem base (s : Side) (H : ℕ) (size : 4≤H) : fits s H 2 := by
  constructor
  · intro e watch
    rcases watch with basic|⟨rfl,exc⟩
    · rcases basic.2.2.2.2.2 with i|i
      · exact iff_of_false (fun h=>absentNative i (endpoints h).1)
          (fun h=>absentPhysical size i (endpoints h).1)
      · exact iff_of_false (fun h=>absentNative i (endpoints h).2)
          (fun h=>absentPhysical size i (endpoints h).2)
    · apply iff_of_false _ (absentExtra size exc)
      rcases exc with rfl|rfl <;> decide +kernel
  · intro p inner
    exact iff_of_false (absentNative inner) (absentPhysical size inner)
  · intro p u inner
    apply iff_of_false
    · exact fun h=>absentNative inner ((vertex_iff _ p).mpr ⟨u,(nativeLive.mp h).2⟩)
    · obtain ⟨q,rfl⟩ : ∃ q,(frame s).point q=p := ⟨_,(frame s).point_inverse p⟩
      obtain ⟨w,rfl⟩ : ∃ w,(frame s).point w=u := ⟨_,(frame s).point_inverse u⟩
      intro tip
      have old:=@liveOld (program H) rfl (clock s 2) q w (((frame s).mem_records _ q w).mp tip)
      exact absentPhysical size inner (((frame s).vertex _ q).mpr old)

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section
namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Frozen

theorem sideRoofNative (s : Seed) (i : ℕ) (hi : i<2*s.H) (upper : Bool) :
    mkEdge (s.translate (sideLip s.H upper i)) (s.translate (sideLip s.H upper (i+1)))∈
      structureAt (2*s.r+i+1) := by
  let n := 2*s.r+i
  let d := i/2
  let y := (s.translate (sideLip s.H upper i)).2
  let w := (s.translate (sideLip s.H upper (i+1))).2
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have rp : 0<s.r := by dsimp [Seed.r]; omega
  have pos : 1≤n := by dsimp [n]; omega
  have ends := lipRows s d (by dsimp [d]; omega)
  have ny : pascal (n/2) y≠0 := by
    rw [show n/2=s.r+d by dsimp [n,d]; omega]
    cases upper
    · convert ends.1 using 2 <;> dsimp [y,Seed.translate,sideLip,d] <;> omega
    · convert ends.2 using 2 <;> dsimp [y,Seed.translate,sideLip,d] <;> omega
  have hot := (columnLeaf_iff_bit (fun _ h => column_neighbors h) pos y).mpr ny
  have added := outgoing_column_added (n:=n) (z:=y) (y:=w) hot (by
    cases upper <;> dsimp [n,y,w,Seed.translate,sideLip] <;> split <;> omega)
  have src : s.translate (sideLip s.H upper i)=((n:ℤ),y) := by
    apply Prod.ext <;> dsimp [Seed.translate,sideLip,n,y,w] <;> omega
  have dst : s.translate (sideLip s.H upper (i+1))=((n:ℤ)+1,w) := by
    apply Prod.ext <;> dsimp [Seed.translate,sideLip,n,y,w] <;> omega
  rw [src,dst,structure_next pos]; exact Finset.mem_union_right _ added

theorem obRoofNative (s : Seed) (i : ℕ) (hi : i<2*s.H) (lower : Bool) :
    let f : Point→Point := fun p => if lower then p.swap else p
    mkEdge (s.obTranslate (f (obLip s.H i))) (s.obTranslate (f (obLip s.H (i+1))))∈
      structureAt (s.start+i+1) := by
  let n := s.start+i
  let d := i/2
  let j := if lower then (s.U:ℤ)+s.H else (s.U:ℤ)+d
  let next := if lower then (s.U:ℤ)+s.H else (s.U:ℤ)+(i+1:ℕ)/2
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have rp : 0<s.r := by dsimp [Seed.r]; omega
  have pos : 1≤n := by dsimp [n,Seed.start]; omega
  have ends := lipRows s d (by dsimp [d]; omega)
  have lit : slantBit n j := by
    unfold slantBit
    rw [show (n+1)/2=s.r+d by dsimp [n,d,Seed.start]; omega]
    cases lower
    · convert ends.1 using 2 <;> dsimp [j,Seed.r,Seed.y] <;> omega
    · convert ends.2 using 2 <;> dsimp [j,Seed.r,Seed.y] <;> omega
  have hot := (slantLeaf_iff_bit (fun _ h => slant_neighbors h) pos j).mpr lit
  have ed := slant_added (n:=n) (i:=j) (j:=next) hot (by
    by_cases parity : n%2=0 <;> simp only [parity,if_true,if_false] <;> cases lower <;> dsimp [j,next,d,n,Seed.start] at * <;> omega)
  let f : Point→Point := fun p => if lower then p.swap else p
  have start : s.obTranslate (f (obLip s.H i))=alongSlant n j := by
    cases lower <;> apply Prod.ext <;> dsimp [Seed.obTranslate,f,obLip,alongSlant,n,j,d,Seed.start,Seed.r] <;> omega
  have finish : s.obTranslate (f (obLip s.H (i+1)))=alongSlant (n+1) next := by
    cases lower <;> apply Prod.ext <;> dsimp [Seed.obTranslate,f,obLip,alongSlant,n,next,Seed.start,Seed.r] <;> omega
  change mkEdge (s.obTranslate (f _)) (s.obTranslate (f _))∈structureAt (n+1)
  rw [start,finish,structure_next pos]; exact Finset.mem_union_right _ ed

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

private theorem WallEvidenceFacts.sideLipSite {H i : ℕ} (size : i≤2*H) (up : Bool) :
    sideVertex (2*H) (sideLip H up i) := by
  right; cases up <;> dsimp [sideLip] <;> omega

private theorem WallEvidenceFacts.obLipSite {H i : ℕ} (size : i≤2*H) :
    obVertex H (obLip H i) ∧ obVertex H (obLip H i).swap := by
  constructor
  · right; left; dsimp [obLip,obRim]; omega
  · right; right; dsimp [obLip,obRim,Prod.swap]; omega

def WallEvidence (W : Point→Prop) (place : Point→Point) (e : Edge) : Prop :=
  ∃ a b, mkEdge a b=e ∧ W a ∧ W b ∧ ∃ n, mkEdge (place a) (place b)∈structureAt n

theorem sideWallEvidence (s : Seed) {e : Edge} (hit : e∈(Frozen.axial s.H).walls) :
    WallEvidence (sideVertex (2*s.H)) s.translate e := by
  rcases Finset.mem_union.mp hit with back|roof
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp back
    have hi : i<s.H := Finset.mem_range.mp ih
    let j : ℤ := 2*(i:ℤ)+1
    let a : Point := (0,j)
    have lo : 0<j := by dsimp [j]; omega
    have top : j<2*s.H := by dsimp [j]; omega
    have odd : j%2=1 := by dsimp [j]; omega
    have one (b : ℤ) (step : b=j-1 ∨ b=j+1) : WallEvidence (sideVertex (2*s.H)) s.translate (mkEdge a (1,b)) := by
      have diag : sideDiagonal (2*s.H) a (1,b) := Or.inl ⟨rfl,lo,top,odd,rfl,step⟩
      obtain ⟨n,_,found⟩ := sideDiagonalPlaced s diag
      exact ⟨a,(1,b),rfl,Or.inl (by dsimp [a]; omega),Or.inl (by dsimp; omega),n,found⟩
    rcases Finset.mem_insert.mp link with rfl|last
    · exact one _ (Or.inl rfl)
    · rw [Finset.mem_singleton] at last; subst e; exact one _ (Or.inr rfl)
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp roof
    have hi : i<2*s.H := Finset.mem_range.mp ih
    have one (up : Bool) : WallEvidence (sideVertex (2*s.H)) s.translate
        (mkEdge (sideLip s.H up i) (sideLip s.H up (i+1))) :=
      ⟨_,_,rfl,sideLipSite (by omega) up,sideLipSite (by omega) up,_,sideRoofNative s i hi up⟩
    rcases Finset.mem_insert.mp link with rfl|last
    · exact one false
    · rw [Finset.mem_singleton] at last; subst e; exact one true

theorem obWallEvidence (s : Seed) (size : 2 ≤ s.H) {e : Edge} (hit : e∈(oblique s.H).walls) :
    WallEvidence (obVertex s.H) s.obTranslate e := by
  rcases Finset.mem_union.mp hit with back|roof
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp back
    have hi : i<s.H := Finset.mem_range.mp ih
    let p : Point := (i,(s.H:ℤ)-1-i)
    have low : 0≤p.1 ∧ 0≤p.2 := by dsimp [p]; omega
    have sum : p.1+p.2=s.H-1 := by dsimp [p]; omega
    have old := obRearNative s size low sum
    have w : obVertex s.H p := Or.inl ⟨low.1,low.2,Or.inl sum⟩
    rcases Finset.mem_insert.mp link with rfl|last
    · refine ⟨p,(p.1+1,p.2),rfl,w,Or.inl (by dsimp; omega),s.start,?_⟩
      convert old.1 using 2 <;> dsimp [Seed.obTranslate] <;> congr 1 <;> omega
    · rw [Finset.mem_singleton] at last; subst e
      refine ⟨p,(p.1,p.2+1),rfl,w,Or.inl (by dsimp; omega),s.start,?_⟩
      convert old.2 using 2 <;> dsimp [Seed.obTranslate] <;> congr 1 <;> omega
  · obtain ⟨i,ih,link⟩ := Finset.mem_biUnion.mp roof
    have hi : i<2*s.H := Finset.mem_range.mp ih
    rcases Finset.mem_insert.mp link with rfl|last
    · exact ⟨_,_,rfl,(obLipSite (by omega : i≤2*s.H)).1,(obLipSite (by omega : i+1≤2*s.H)).1,
        _,obRoofNative s i hi false⟩
    · rw [Finset.mem_singleton] at last; subst e
      exact ⟨_,_,rfl,(obLipSite (by omega : i≤2*s.H)).2,(obLipSite (by omega : i+1≤2*s.H)).2,
        _,obRoofNative s i hi true⟩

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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace PlacedChildrenFacts
end PlacedChildrenFacts
open PlacedChildrenFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def northFrame (s : Seed) : Frame := ⟨true,(1+s.y,2*(s.r:ℤ)-4)⟩
def slantFrame (s : Seed) : Frame := ⟨false,(2*(s.U:ℤ)+s.V+s.H+2,(s.U:ℤ)+2*s.V+s.H)⟩

@[simp] theorem northAt (s : Seed) (p : Point) : (northFrame s).point p=northPlace s p := rfl
@[simp] theorem slantAt (s : Seed) (p : Point) : (slantFrame s).point p=slantPlace s p := rfl

def northMask (s : Seed) (c : ℤ) (p : Point) : Bool :=
  decide (1<(northPlace s p).1 ∧ (northPlace s p).1+(northPlace s p).2<c)
def slantMask (s : Seed) (c : ℤ) (p : Point) : Bool := insideCap c (slantPlace s p)
def northChild (s : Seed) (c : ℤ) : Script :=
  withCuts (axial s.H).walls (axialJets s.H) (northMask s c)
def slantChild (s : Seed) (c : ℤ) : Script :=
  withCuts (oblique s.H).walls (obJets s.H) (slantMask s c)

private theorem PlacedChildrenFacts.withCutsOK {wall : Finset Edge} {jets : ℕ→Finset (Point×Point)} (M : Point→Bool)
    (canon : Canonical wall) (sep : ∀ t r, r∈jets t → r.1≠r.2) :
    ScriptOK (withCuts wall jets M) := by
  refine ⟨canon,?_,?_,?_⟩
  · intro t e m
    obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp m; exact canon_mk _ _
  · intro t e m
    obtain ⟨r,yes,rfl⟩:=Finset.mem_image.mp m
    have ne:=sep t r (Finset.mem_filter.mp yes).1
    change (mkEdge r.1 r.2).1≠(mkEdge r.1 r.2).2
    rcases mk_cases r.1 r.2 with ord|ord <;> rw [ord] <;> first | exact ne | exact Ne.symm ne
  · simp [withCuts]

theorem northOK (s : Seed) (c : ℤ) : ScriptOK (northChild s c) := by
  apply withCutsOK
  · intro e m
    rcases Finset.mem_union.mp m with rear|roof
    all_goals obtain ⟨_,_,m⟩:=Finset.mem_biUnion.mp ‹_›
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at m
    all_goals rcases m with rfl|rfl <;> exact canon_mk _ _
  · intro t r m; unfold axialJets at m
    split at m
    · simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> simp <;> omega
    · simp at m

theorem slantOK (s : Seed) (c : ℤ) : ScriptOK (slantChild s c) := by
  apply withCutsOK
  · intro e m
    rcases Finset.mem_union.mp m with rear|roof
    all_goals obtain ⟨_,_,m⟩:=Finset.mem_biUnion.mp ‹_›
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at m
    all_goals rcases m with rfl|rfl <;> exact canon_mk _ _
  · intro t r m; unfold obJets at m
    split at m
    · simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> simp [obLip,Prod.ext_iff]
    · simp at m

theorem northPlacedTips (s : Seed) (c : ℤ) (t : ℕ) (p u : Point) :
    (northPlace s p,northPlace s u)∈(run ((northFrame s).script (northChild s c)) t).live ↔
    (p,u)∈(run (northChild s c) t).live := by
  rw [(northFrame s).run_image _ (northOK s c)]
  exact (northFrame s).mem_records _ _ _

theorem slantPlacedTips (s : Seed) (c : ℤ) (t : ℕ) (p u : Point) :
    (slantPlace s p,slantPlace s u)∈(run ((slantFrame s).script (slantChild s c)) t).live ↔
    (p,u)∈(run (slantChild s c) t).live := by
  rw [(slantFrame s).run_image _ (slantOK s c)]
  exact (slantFrame s).mem_records _ _ _

theorem northLocalSource (s : Seed) (c : ℤ) (t : ℕ) {p u : Point}
    (live : (northPlace s p,northPlace s u)∈(run ((northFrame s).script (northChild s c)) t).live) :
    sideInside (2*s.H) p ∧ northMask s c p=true :=
  ((Oblique.capturedAxial s.H (by dsimp [Seed.H]; positivity) (northMask s c) t p u
    ((northPlacedTips s c t p u).mp live)).imp_right And.left)

end ToothpickGrowth.Room.Frozen.AxialChamber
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

theorem runFitsUntil {I T} (a b : Script) (start lim : ℕ)
    (initial : Fits I T (run a start) (run b 0))
    (data : ∀ t, t<lim → Evidence I T a b (start+t+1) (t+1) (run a (start+t)) (run b t)) :
    ∀ t, t≤lim → Fits I T (run a (start+t)) (run b t) := by
  intro t
  induction t with
  | zero => intro _;simpa using initial
  | succ t ih => intro h;exact step (ih (by omega)) (data t (by omega))

end ToothpickGrowth.Room.Frozen.AcceptedReplay
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace InitialNorthFacts
end InitialNorthFacts
open InitialNorthFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

private theorem InitialNorthFacts.adjMk {p q : Point} (near : Adjacent p q) :
    Adjacent (mkEdge p q).1 (mkEdge p q).2 := by
  rcases mk_cases p q with ab|ab <;> rw [ab] <;> dsimp [Adjacent] at near ⊢ <;> omega

theorem historyUnit {h t : ℕ} {c : ℤ} {e : Edge} (he : e∈(run (oneSide h c) t).edges) :
    Adjacent e.1 e.2 := by
  induction t with
  | zero =>
    rcases Finset.mem_union.mp he with back|roof
    · obtain ⟨_,_,b⟩:=Finset.mem_biUnion.mp back
      simp only [Finset.mem_insert,Finset.mem_singleton] at b
      rcases b with rfl|rfl <;> apply adjMk <;> dsimp [Adjacent] <;> omega
    · obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp roof
      apply adjMk; dsimp [Adjacent,sideLip]; omega
  | succ t ih =>
    rcases Finset.mem_union.mp he with old|add
    · exact ih old
    · obtain ⟨hf,_⟩:=Finset.mem_filter.mp add
      obtain ⟨raw,_⟩:=Finset.mem_filter.mp hf
      obtain ⟨p,q,rfl,_,_,_,_,dir⟩:=offerOrigin (liveColor h c t) raw
      apply adjMk; unfold heading at dir; unfold Adjacent; split at dir <;> omega

def northInterior (s : Seed) (c : ℤ) (p : Point) : Prop :=
  sideInside (2*s.H) ((northFrame s).inverse p) ∧ 1<p.1 ∧ p.1+p.2<c

theorem insideAt {s : Seed} {c : ℤ} {p : Point} :
    northInterior s c (northPlace s p) ↔ sideInside (2*s.H) p ∧ 1<(northPlace s p).1 ∧
      (northPlace s p).1+(northPlace s p).2<c := by
  unfold northInterior; rw [←northAt,Frame.inverse_point,northAt]

def admittedNorth (c : ℤ) (p : Point) : Prop := 1<p.1 ∧ p.1+p.2<c
def northWatched (s : Seed) (c : ℤ) : Edge→Prop :=
  Watch (northInterior s c) (admittedNorth c) ((northFrame s).script (northChild s c)).walls

theorem northInteriorBounds {s : Seed} {c : ℤ} {q : Point} (inn : northInterior s c q) :
    q.1≤(s.r:ℤ) ∧ 2*(s.r:ℤ)-3≤q.2 := by
  let v:=(northFrame s).inverse q
  have eq : northPlace s v=q := (northFrame s).point_inverse _
  have iv : sideInside (2*s.H) v := inn.1
  rw [←eq]; dsimp [sideInside,northPlace,Seed.r,Seed.y] at iv ⊢; omega

private theorem InitialNorthFacts.northInitiallyClear {s : Seed} {h : ℕ} {c : ℤ} {p q v : Point}
    (age : 3 ≤ s.r) (inside : northInterior s c v)
    (x : v.1=p.1 ∨ v.1=q.1) (y : v.2=p.2 ∨ v.2=q.2)
    (old : mkEdge p q∈(run (oneSide h c) (2*s.r-2)).edges) : False := by
  have east:=inside.2.1
  have xy:=northInteriorBounds inside
  have dist:=historyUnit old
  rcases mk_cases p q with ab|ab <;> rw [ab] at dist <;> dsimp [Adjacent] at dist
  all_goals
    have alt:=oldSegment old
    unfold onLip siteBound at alt; omega

private theorem InitialNorthFacts.quietStart {s : Seed} {h : ℕ} {c : ℤ} {p : Point}
    (age : 3 ≤ s.r) (inside : northInterior s c p) :
    p∉vertices (run (oneSide h c) (2*s.r-2)).edges := by
  have bd:=northInteriorBounds inside
  exact topVacant (by omega) inside.2.1 (by omega)

private theorem InitialNorthFacts.localNotWall {s : Seed} {c : ℤ} {p : Point} (inside : northInterior s c p) :
    p∉vertices ((northFrame s).script (northChild s c)).walls := by
  let g:=northFrame s
  let a:=g.inverse p
  have round : g.point a=p := g.point_inverse _
  intro on
  change p∈vertices (g.edges (axial s.H).walls) at on
  rw [←round,g.vertex] at on
  obtain ⟨e,he,ends⟩:=Finset.mem_biUnion.mp on
  obtain ⟨v,w,eq,rv,rw',_⟩:=sideWallEvidence s he
  rw [←eq] at ends
  have iv : sideInside (2*s.H) a := inside.1
  rcases mk_cases v w with eq|eq <;> rw [eq] at ends <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] at ends <;>
    rcases ends with rfl|rfl <;> dsimp [sideInside,sideVertex] at iv rv rw' <;> omega

/-- At the addressed start tick, both compared runs have empty
watched history and no internal live records. -/
theorem northInitial (s : Seed) (h : ℕ) (c : ℤ) (age : 3 ≤ s.r) :
    Fits (northInterior s c) (northWatched s c)
      (run (oneSide h c) (2*s.r-2)) (initial ((northFrame s).script (northChild s c))) := by
  constructor
  · intro e tr
    have new : e∉(run (oneSide h c) (2*s.r-2)).edges := by
      intro old
      have base : mkEdge e.1 e.2∈(run (oneSide h c) (2*s.r-2)).edges := by rw [tr.1]; exact old
      rcases tr.2.2 with direct|⟨_,shadow⟩
      · rcases direct.2.2 with l|r
        · exact northInitiallyClear (p:=e.1) (q:=e.2) age l (Or.inl rfl) (Or.inl rfl) base
        · exact northInitiallyClear (p:=e.1) (q:=e.2) age r (Or.inr rfl) (Or.inr rfl) base
      · rcases shadow.2.2 with v|v
        all_goals unfold oppDiag at v
        all_goals
          rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with sq|sq <;> rw [sq] at v <;>
            first | exact northInitiallyClear (p:=e.1) (q:=e.2) age v (Or.inl rfl) (Or.inr rfl) base
                  | exact northInitiallyClear (p:=e.1) (q:=e.2) age v (Or.inr rfl) (Or.inl rfl) base
    change _ ↔ e∈((northFrame s).script (northChild s c)).walls
    exact iff_of_false new tr.2.1
  · intro p inside
    exact iff_of_false (quietStart age inside) (localNotWall inside)
  · intro p u inside
    have clear := quietStart (h:=h) age inside
    have left : (p,u)∉(run (oneSide h c) (2*s.r-2)).live := fun hl=>clear (liveOld (s:=oneSide h c) rfl hl)
    have right : (p,u)∉(initial ((northFrame s).script (northChild s c))).live := by
      simp [initial,Frame.script,Frame.records,northChild,withCuts]
    exact iff_of_false left right

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- The turn of a leading north tip in the child's swapped coordinates.
At odd local X it either advances toward the next row or makes one
horizontal physical move along the present row. -/
def northTravel (p q : Point) : Prop :=
  if p.1%2=0 then q.1=p.1+1 ∧ (q.2=p.2-1 ∨ q.2=p.2+1)
  else (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ (q.2=p.2-1 ∨ q.2=p.2+1))

theorem northRimTravel (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (wall : sideVertex (2*s.H) p) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) (reach : (northPlace s p).2≤2*(h:ℤ)-2)
    (hl : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (br : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    northTravel p q ∧ (t:ℤ)=2*(s.r:ℤ)-2+p.1 := by
  obtain ⟨n,y,seen⟩:=northVertexBorn s base age big wall right cap reach
  have tc:=northWallClock (a:=n) (by omega) seen hl
  have top : (northPlace s p).2=(t:ℤ)-2 := by omega
  have hy:=topDirection hl top
  have old:=(allTips _ _ _ _ _ hl).2
  have ts : (t:ℤ)=2*(s.r:ℤ)-2+p.1 := by dsimp [northPlace] at y; omega
  refine ⟨?_,ts⟩
  dsimp [northPlace] at hy old br
  by_cases ev : p.1%2=0
  · have even : t%2=0 := by omega
    rw [heading,if_pos even] at old
    have hz : 1+s.y+p.2-u.1=0 := by omega
    simp only [branchDirs,hz,hy,decide_true,if_true,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at br
    rw [northTravel,if_pos ev]; omega
  · have odd : t%2≠0 := by omega
    rw [heading,if_neg odd] at old
    have nz : 1+s.y+p.2-u.1≠0 := by omega
    simp only [branchDirs,nz,hy,if_false,one_ne_zero,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at br
    rw [northTravel,if_neg ev]; omega

/-- Apart from the local x=1 rear contacts, the only geometric entry
into a north chamber from a maximal-row source is its canonical nozzle. -/
theorem northGeometricInlet {H : ℕ} {p q : Point} (wall : sideVertex (2*H) p)
    (inside : sideInside (2*H) q) (move : northTravel p q) :
    p.1=1 ∨ (p,q)∈axialJets H (p.1+1).toNat := by
  by_cases one : p.1=1
  · exact Or.inl one
  right
  rcases p with ⟨x,y⟩; rcases q with ⟨X,Y⟩
  dsimp only [sideVertex,sideInside,Prod.fst,Prod.snd] at wall inside
  have facts : 3≤x ∧ x+1≤2*(H:ℤ) ∧ x%2=1 ∧ X=x ∧
      ((y=(x-1)/2 ∧ Y=y+1) ∨ (y=2*(H:ℤ)-(x-1)/2 ∧ Y=y-1)) := by
    unfold northTravel at move; dsimp at move one
    split at move <;> omega
  have tx : (((x+1).toNat:ℕ):ℤ)=x+1 := Int.toNat_of_nonneg (by omega)
  unfold axialJets
  rw [if_pos ⟨by omega,by omega,by omega⟩]
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  rcases facts.2.2.2.2 with lower|upper
  · left; omega
  · right; omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- Every interior upper endpoint of the horizontal chamber back receives
two distinct tips and is never live at any clock of the parent process. -/
theorem northRearQuiet (s : Seed) {h : ℕ} {c y : ℤ} (base : 5<c) (age : 3 ≤ s.r)
    (big : 2 ≤ s.H) (size : s.r-1≤h) (lo : 0<y) (hi : y<2*s.H) (even : y%2=0)
    (right : 1<(northPlace s (1,y)).1) (cap : (northPlace s (1,y)).1+(northPlace s (1,y)).2<c)
    (t : ℕ) (u : Point) : (northPlace s (1,y),u)∉(run (oneSide h c) t).live := by
  let p:=northPlace s (1,y)
  intro record
  obtain ⟨n,yn,seen⟩:=northRearSeen (h:=h) s base age big size (p:=(1,y))
    (by dsimp; omega) right cap
  have tclock:=northWallClock (p:=p) (a:=n) (by dsimp [p]; omega) seen record
  have tm : t=2*s.r-1 := by dsimp [northPlace] at yn; omega
  have row : pascal s.r (s.y+y)=0 := by
    have left:=rearLives s (y-1) (by omega) (by omega) (by omega)
    have right':=rearLives s (y+1) (by omega) (by omega) (by omega)
    have one : ∀ a : ZMod 2, a≠0 → a=1 := by decide
    have recurrence := congrFun (show pascal s.r=pascal ((s.r-1)+1) by congr 1; omega) (s.y+y)
    change pascal s.r (s.y+y)=pascal (s.r-1) (s.y+y-1)+pascal (s.r-1) (s.y+y+1) at recurrence
    rw [show s.y+y-1=s.y+(y-1) by omega,show s.y+y+1=s.y+(y+1) by omega,one _ left,one _ right'] at recurrence
    exact recurrence.trans (by decide)
  let n0:=s.r-3
  have ni : n0+3=s.r := by dsimp [n0]; omega
  have time : 4+2*n0+1=t := by omega
  have pos : 1<p.1 := right
  have clip : p.1+3+2*(n0:ℤ)<c := by dsimp [p,northPlace] at cap ⊢; omega
  have form:=northOddSigned (h:=h) (by omega) base n0 (by omega) p.1 pos clip
  rw [time,ni,show p.1-1=s.y+y by dsimp [p,northPlace]; omega,row] at form
  have pe : northSite t p.1=p := by
    apply Prod.ext <;> dsimp [northSite,p,northPlace] <;> omega
  have hit : northSite t p.1∈points (run (oneSide h c) t) := by rw [pe]; exact point_mem.mpr ⟨u,record⟩
  rw [northBit,if_pos hit] at form
  exact one_ne_zero form

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthNozzleOnlyFacts
end NorthNozzleOnlyFacts
open NorthNozzleOnlyFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

private theorem NorthNozzleOnlyFacts.centerZero (n : ℕ) : pascal (n+1) 0=0 := by
  have sym (r : ℕ) (z : ℤ) : pascal r (-z)=pascal r z := by
    induction r generalizing z with
    | zero => simp [pascal]
    | succ r ih =>
      change pascal r (-z-1)+pascal r (-z+1)=pascal r (z-1)+pascal r (z+1)
      rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
  change pascal n (-1)+pascal n 1=0
  rw [sym,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem uniqueOrigin {s : Script} {earlier added : Finset Edge} {p u v : Point}
    (left : (p,u)∈arrivals s earlier added) (right : (p,v)∈arrivals s earlier added) : u=v := by
  obtain ⟨_,_,one,m⟩:=memArrivals.mp left
  obtain ⟨_,_,_,m'⟩:=memArrivals.mp right
  obtain ⟨w,eq⟩:=Finset.card_eq_one.mp one
  rw [eq,Finset.mem_singleton] at m m'; exact m.trans m'.symm

private theorem NorthNozzleOnlyFacts.noRearLaunch (s : Seed) {h t : ℕ} {c y : ℤ} {q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (lim : s.r-1≤h)
    (yl : 0≤y) (yu : y≤2*s.H) (even : y%2=0)
    (inside : sideInside (2*s.H) q)
    (right : 1<(northPlace s (1,y)).1) (cap : (northPlace s (1,y)).1+(northPlace s (1,y)).2<c)
    (hot : (northPlace s (1,y),u)∈(run (oneSide h c) t).live)
    (branch : northPlace s q-northPlace s (1,y)∈branchDirs ((northPlace s (1,y)).1-u.1,(northPlace s (1,y)).2-u.2)) : False := by
  by_cases mid : 0<y ∧ y<2*s.H
  · exact northRearQuiet s base age big lim mid.1 mid.2 even right cap t u hot
  have ends : y=0 ∨ y=2*s.H := by omega
  let dx : ℤ:=if y=0 then -1 else 1
  let x:=(northPlace s (1,y)).1
  let prior:=x-dx
  have unit : dx=1 ∨ dx= -1 := by dsimp [dx]; split <;> simp_all
  have now:=lipRows s 0 (by omega)
  have row := rearLives s (y-dx) (by dsimp [dx]; split <;> omega) (by dsimp [dx]; split <;> omega)
    (by dsimp [dx]; split <;> omega)
  have num : pascal s.r (x-1)≠0 := by
    rcases ends with v|v
    · convert now.1 using 2 <;> dsimp [x,northPlace] <;> omega
    · convert now.2 using 2 <;> dsimp [x,northPlace] <;> omega
  have previous : pascal (s.r-1) (x-dx-1)≠0 := by
    rwa [show x-dx-1=s.y+(y-dx) by dsimp [x,northPlace]; omega]
  have off : x-dx-1≠0 := by
    intro eq; rw [eq] at previous
    have z:=centerZero (s.r-2)
    rw [show s.r-2+1=s.r-1 by omega] at z
    exact previous z
  have rx : 1<x := right
  let n:=s.r-3
  have nr : n+3=s.r := by dsimp [n]; omega
  have nprev : n+2=s.r-1 := by omega
  have cut : x+3+2*(n:ℤ)<c := by dsimp [x,northPlace,n] at cap ⊢; omega
  have known:=northOddFrom (h:=h) (by omega) base n (by omega) x dx unit right (by omega)
    cut (by rwa [nr]) (by rwa [nprev])
  have seen:=northRearSeen (h:=h) s base age big lim (p:=(1,y)) (by dsimp; omega) right cap
  obtain ⟨j,jtime,jseen⟩:=seen
  have time:=northWallClock (a:=j) (by omega) jseen hot
  have time' : t=4+2*n+1 := by dsimp [northPlace] at jtime; omega
  have pe : (x,3+2*(n:ℤ))=northPlace s (1,y) := by apply Prod.ext <;> dsimp [x,northPlace] <;> omega
  rw [pe] at known
  rw [time'] at hot
  have orig:=uniqueOrigin hot known
  rw [orig] at branch
  have de : northPlace s q-northPlace s (1,y)=(q.2-y,q.1-1) := by
    apply Prod.ext <;> dsimp [northPlace] <;> omega
  have hx : (northPlace s (1,y)).1-(x-dx)=dx := by dsimp [x,northPlace]; omega
  have hy : (northPlace s (1,y)).2-(2+2*(n:ℤ))=1 := by dsimp [northPlace]; omega
  change northPlace s q-northPlace s (1,y)∈
    branchDirs ((northPlace s (1,y)).1-(x-dx),(northPlace s (1,y)).2-(2+2*(n:ℤ))) at branch
  rw [de,hx,hy] at branch
  dsimp [sideInside] at inside
  rcases ends with v|v
  · have mv : dx= -1 := by simp [dx,v]
    rw [mv] at branch; simp [branchDirs,Prod.ext_iff] at branch; omega
  · have non : y≠0 := by omega
    have mv : dx=1 := by simp [dx,non]
    rw [mv] at branch; simp [branchDirs,Prod.ext_iff] at branch; omega

/-- Every actual inward branch from a chamber rim is exactly one of the
child's two scripted inputs at the proper local installation time. -/
theorem northOnlyScripted (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H)
    (wall : sideVertex (2*s.H) p) (inside : sideInside (2*s.H) q) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) (reach : (northPlace s p).2≤2*(h:ℤ)-2)
    (hl : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (br : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    (p,q)∈axialJets s.H (t+1-(2*s.r-2)) := by
  obtain ⟨move,tm⟩:=northRimTravel s base age big wall right cap reach hl br
  have nonneg : 0≤p.1 := by dsimp [sideVertex] at wall; omega
  have step : t+1-(2*s.r-2)=(p.1+1).toNat := by omega
  rw [step]
  rcases northGeometricInlet wall inside move with back|done
  · obtain ⟨x,y⟩:=p; change x=1 at back; subst x
    have data : 0≤y ∧ y≤2*s.H ∧ y%2=0 := by dsimp [sideVertex] at wall; omega
    exact False.elim (noRearLaunch s base age big (by dsimp [northPlace] at reach; omega)
      data.1 data.2.1 data.2.2 inside right cap hl br)
  · exact done

/-- The outer vertical input is spatially separated from each strict
north child; all of the latter's input is generated by live parent tips. -/
theorem northJetMiss (s : Seed) {h t : ℕ} {c : ℤ} {p : Point} (age : 3 ≤ s.r)
    (inside : sideInside (2*s.H) p) : northPlace s p∉vertices (oneJet h t c) := by
  have bounds : (northPlace s p).1≤(s.r:ℤ) ∧ 2*(s.r:ℤ)-3≤(northPlace s p).2 := by
    dsimp [northPlace,Seed.r,Seed.y,sideInside] at inside ⊢; omega
  unfold oneJet
  split
  · intro seen
    obtain ⟨e,old,ends⟩:=Finset.mem_biUnion.mp seen
    obtain rfl:=Finset.mem_singleton.mp old
    simp only [Finset.mem_insert,Finset.mem_singleton] at ends
    rcases mk_cases ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2) with eq|eq <;>
      rw [eq] at ends <;> rcases ends with ep|ep <;> rw [ep] at bounds <;> dsimp at bounds <;> omega
  · simp [vertices]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem northHorizontalOfferAt {h r : ℕ} {c x d : ℤ} (base : 5<c) (age : 3≤r)
    (size : r-1≤h) (unit : d=1 ∨ d= -1) (right : 1<x) (prior : 1<x-d)
    (cap : x+2*(r:ℤ)-3<c) (lit : pascal r (x-1)≠0) (neighbor : pascal (r-1) (x-d-1)≠0) :
    mkEdge (x,2*(r:ℤ)-3) (x+d,2*(r:ℤ)-3)∈
      offers (oneSide h c) (2*r) (run (oneSide h c) (2*r-1)) := by
  let n:=r-3
  have ne : n+3=r := by dsimp [n]; omega
  have nn : n+2=r-1 := by dsimp [n]; omega
  have old:=northOddFrom (h:=h) (by omega) base n (by omega) x d unit right prior
    (by omega) (by rwa [ne]) (by rwa [nn])
  have y1 : 3+2*(n:ℤ)=2*(r:ℤ)-3 := by omega
  have y0 : 2+2*(n:ℤ)=2*(r:ℤ)-4 := by omega
  have time : 4+2*n+1=2*r-1 := by omega
  rw [time,y1,y0] at old
  let p : Point := (x,2*(r:ℤ)-3)
  let u : Point := (x-d,2*(r:ℤ)-4)
  have turn : (d,0)∈branchDirs (p.1-u.1,p.2-u.2) := by
    have yy : p.2-u.2=1 := by dsimp [p,u]; omega
    rcases unit with rfl|rfl <;> simp [p,u,yy,branchDirs]
  have raw:=offeredTurn (s:=oneSide h c) (t:=2*r) old turn
  simpa [p] using raw
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthRankFacts
end NorthRankFacts
open NorthRankFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

/-- An incoming actual edge touching the cap may have a clipped endpoint
at level c. The possible crossing wall starts strictly below that level
because its source has the lower physical ordinate. -/
theorem northEntryClosed (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (base : 5<c) (age : 3 ≤ s.r) (inside : sideInside (2*s.H) q) (adj : Adjacent p q)
    (pr : 1<(northPlace s p).1) (qr : 1<(northPlace s q).1)
    (pc : (northPlace s p).1+(northPlace s p).2≤c)
    (qc : (northPlace s q).1+(northPlace s q).2≤c)
    (ps : (northPlace s p).2≤2*(h:ℤ)-1) (qs : (northPlace s q).2≤2*(h:ℤ)-1)
    (edge : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    sideInside (2*s.H) p ∨ sideVertex (2*s.H) p := by
  by_cases inner : sideInside (2*s.H) p
  · exact Or.inl inner
  right; by_contra outside
  obtain ⟨xx,yy,seam⟩:=(sideBarrier (by omega) inside inner adj).resolve_left outside
  have diag : isDiag (mkEdge (northPlace s p) (northPlace s q))=true := by
    simp only [northPlace,diag_mk,Bool.and_eq_true,bne_iff_ne]; exact ⟨by omega,by omega⟩
  have ex (n : ℕ):=Oblique.noFuture (k:=n) edge diag
  have order {a b : Point} (wall : sideDiagonal (2*s.H) a b) : a.1<b.1 := by
    unfold sideDiagonal at wall; omega
  rcases seam with w|w
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w qr
      (by dsimp [northPlace] at pc qc o ⊢; omega) qs
    apply @ex n; rw [opp_mk,mk_swap]; exact hit
  · have o:=order w
    obtain ⟨n,_,hit⟩:=northDiagonalBorn s base age w pr
      (by dsimp [northPlace] at pc qc o ⊢; omega) ps
    apply @ex n; rw [opp_mk]; exact hit

private theorem NorthRankFacts.directMk {I M : Point→Prop} {p q : Point} :
    Direct I M (mkEdge p q) ↔ M p ∧ M q ∧ (I p ∨ I q) := by
  rcases mk_cases p q with o|o <;> rw [o] <;> dsimp [Direct] <;> tauto

/-- Canonical tracked edges can include the opposite of an internal
diagonal whose high endpoint lands at the cut. Every endpoint is still
strictly to the right of the original terminal back. -/
theorem northWatchRange {s : Seed} {c : ℤ} {p q : Point}
    (near : Adjacent p q) (watch : northWatched s c (mkEdge p q)) :
    1<p.1 ∧ 1<q.1 ∧ p.1+p.2≤c ∧ q.1+q.2≤c := by
  rcases watch.2.2 with direct|⟨_,opp⟩
  · obtain ⟨a,b,_⟩:=directMk.mp direct
    dsimp [admittedNorth] at a b
    omega
  · rw [opp_mk] at opp
    obtain ⟨a,b,_⟩:=directMk.mp opp
    dsimp [admittedNorth,Adjacent] at a b near
    omega

private theorem NorthRankFacts.northFixed {s : Seed} {c : ℤ} {a b : Point} (w : sideDiagonal (2*s.H) a b) :
    mkEdge (northPlace s a) (northPlace s b)∈((northFrame s).script (northChild s c)).walls := by
  change _∈(northFrame s).edges (axial s.H).walls
  rw [←northAt,←northAt,←Frame.edge_mk]
  exact Finset.mem_image_of_mem _ (sideWallDiag w)

/-- The shadow class contributes no edges wholly outside the geometric
north chamber: if both endpoints were exterior the tracked edge would
already be one of the child's canonical walls. -/
theorem northWatchInside {s : Seed} {c : ℤ} {p q : Point}
    (near : Adjacent p q) (watch : northWatched s c (mkEdge (northPlace s p) (northPlace s q))) :
    sideInside (2*s.H) p ∨ sideInside (2*s.H) q := by
  rcases watch.2.2 with direct|⟨diag,shadow⟩
  · rcases (directMk.mp direct).2.2 with left|right
    · exact Or.inl (insideAt.mp left).1
    · exact Or.inr (insideAt.mp right).1
  · rw [opp_mk] at shadow
    have ep : ((northPlace s p).1,(northPlace s q).2)=northPlace s (q.1,p.2) := rfl
    have eq : ((northPlace s q).1,(northPlace s p).2)=northPlace s (p.1,q.2) := rfl
    rw [ep,eq] at shadow
    have xx : p.1≠q.1 ∧ p.2≠q.2 := by
      simp [northPlace,diag_mk] at diag; omega
    rcases (directMk.mp shadow).2.2 with a|b
    · have do':=sideOtherCorners (M:=2*s.H) (by omega) (insideAt.mp a).1
        (show Adjacent (p.1,q.2) (q.1,p.2) by dsimp [Adjacent] at near ⊢; omega)
        (by dsimp; omega) (by dsimp; omega)
      change sideInside (2*s.H) p ∨ sideInside (2*s.H) q ∨
        sideDiagonal (2*s.H) p q ∨ sideDiagonal (2*s.H) q p at do'
      rcases do' with yes|yes|w|w
      · exact Or.inl yes
      · exact Or.inr yes
      · exact False.elim (watch.2.1 (northFixed w))
      · exact False.elim (watch.2.1 (mk_swap _ _ ▸ northFixed w))
    · have do':=sideOtherCorners (M:=2*s.H) (by omega) (insideAt.mp b).1
        (show Adjacent (q.1,p.2) (p.1,q.2) by dsimp [Adjacent] at near ⊢; omega)
        (by dsimp; omega) (by dsimp; omega)
      change sideInside (2*s.H) q ∨ sideInside (2*s.H) p ∨
        sideDiagonal (2*s.H) q p ∨ sideDiagonal (2*s.H) p q at do'
      rcases do' with yes|yes|w|w
      · exact Or.inr yes
      · exact Or.inl yes
      · exact False.elim (watch.2.1 (mk_swap _ _ ▸ northFixed w))
      · exact False.elim (watch.2.1 (northFixed w))

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthSourcesFacts
end NorthSourcesFacts
open NorthSourcesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

theorem northOffWall {s : Seed} {c : ℤ} {e : Edge} {p : Point} (inside : northInterior s c p)
    (tip : touches e p) : e∉((northFrame s).script (northChild s c)).walls := by
  intro wall
  obtain ⟨f,w,eq⟩:=Finset.mem_image.mp wall
  obtain ⟨a,b,repr,ra,rb,_⟩:=sideWallEvidence s w
  rw [←repr,Frame.edge_mk,northAt,northAt] at eq
  rw [←eq] at tip
  rcases mk_cases (northPlace s a) (northPlace s b) with v|v <;> rw [v] at tip <;>
    rcases tip with z|z
  all_goals
    rw [←z] at inside
    have v:=(insideAt.mp inside).1
    dsimp [sideInside,sideVertex] at v ra rb; omega

private theorem NorthSourcesFacts.mkTouches {a b p : Point} (v : touches (mkEdge a b) p) : a=p ∨ b=p := by
  rcases mk_cases a b with t|t <;> rw [t] at v <;> dsimp [touches] at v <;> tauto

theorem frameLocalPoint {s : Seed} {c : ℤ} {t : ℕ} {p u : Point}
    (live : (p,u)∈(run ((northFrame s).script (northChild s c)) t).live) : northInterior s c p := by
  let g:=northFrame s
  obtain ⟨a,pa⟩ : ∃a,northPlace s a=p := ⟨g.inverse p,g.point_inverse _⟩
  obtain ⟨b,ub⟩ : ∃b,northPlace s b=u := ⟨g.inverse u,g.point_inverse _⟩
  rw [←pa,←ub] at live
  obtain ⟨inn,mask⟩:=northLocalSource s c t live
  rw [←pa]; exact insideAt.mpr ⟨inn,of_decide_eq_true mask⟩

theorem northLocalize {s : Seed} {c : ℤ} {t : ℕ} {e : Edge}
    (raw : e∈offers ((northFrame s).script (northChild s c)) (t+1)
      (run ((northFrame s).script (northChild s c)) t)) :
    e∈((northFrame s).script (northChild s c)).jetsAt (t+1) ∨
    fromInside (northInterior s c) (run ((northFrame s).script (northChild s c)) t) e := by
  rcases Finset.mem_union.mp raw with br|jet
  · obtain ⟨⟨p,u⟩,hl,hb⟩:=Finset.mem_biUnion.mp br
    exact Or.inr ⟨p,u,frameLocalPoint hl,hl,hb⟩
  · exact Or.inl jet

theorem northLocalWatch {s : Seed} {c : ℤ} {t : ℕ} {e : Edge} {p : Point}
    (inside : northInterior s c p) (new : p∉vertices (run ((northFrame s).script (northChild s c)) t).edges)
    (add : e∈accepted ((northFrame s).script (northChild s c)) (t+1) (run ((northFrame s).script (northChild s c)) t))
    (whereAt : touches e p) : northWatched s c e := by
  let g:=northFrame s
  let sc:=northChild s c
  obtain ⟨a,b,repr,old,m⟩ : ∃a b,mkEdge a b=e ∧
      a∈vertices (run (g.script sc) t).edges ∧ admittedNorth c a := by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with raw|jet
    · obtain ⟨⟨a,u⟩,hot,hb⟩:=Finset.mem_biUnion.mp raw
      obtain ⟨dir,_,eq⟩:=Finset.mem_image.mp hb
      refine ⟨_,_,eq,liveOld (s:=g.script sc) ?_ hot,(frameLocalPoint hot).2⟩
      simp [g,sc,Frame.script,Frame.records,northChild,withCuts]
    · obtain ⟨f,pre,eq⟩:=Finset.mem_image.mp jet
      obtain ⟨⟨a,b⟩,both,fe⟩:=Finset.mem_image.mp pre
      obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
      have rim : sideVertex (2*s.H) a := by
        change (a,b)∈axialJets s.H (t+1) at jet
        unfold axialJets at jet
        split at jet
        · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
          rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideVertex] <;> omega
        · simp at jet
      change mkEdge a b=f at fe
      rw [←fe,Frame.edge_mk] at eq
      refine ⟨_,_,eq,?_,?_⟩
      swap
      · change northMask s c a=true at mask
        exact (of_decide_eq_true mask : 1<(northPlace s a).1 ∧ (northPlace s a).1+(northPlace s a).2<c)
      have wall := (g.vertex (axial s.H).walls a).mpr (sideStaticSite (by dsimp [Seed.H]; positivity) rim)
      obtain ⟨ed,atW,site⟩:=Finset.mem_biUnion.mp wall
      exact Finset.mem_biUnion.mpr ⟨ed,wallsRemain (g.script sc) t atW,site⟩
  rw [←repr] at whereAt
  have atP : b=p := by
    rcases mkTouches whereAt with hit|hit
    · exact False.elim (new (hit ▸ old))
    · exact hit
  have source : admittedNorth c a := m
  have dest : admittedNorth c b := atP ▸ inside.2
  rw [←repr]
  apply watchArrival inside whereAt (canon_mk _ _) (northOffWall inside whereAt)
  rcases mk_cases a b with v|v <;> rw [v]
  · exact ⟨source,dest⟩
  · exact ⟨dest,source⟩

theorem northParentWatch {s : Seed} {h t : ℕ} {c : ℤ} {e : Edge} {p : Point}
    (base : 5<c) (size : 2≤h) (stop : t≤2*h)
    (inside : northInterior s c p) (new : p∉vertices (run (oneSide h c) t).edges)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (whereAt : touches e p) : northWatched s c e := by
  have make (a b : Point) (repr : mkEdge a b=e) (src : admittedNorth c a) (target : b=p) :
      northWatched s c e := by
    apply watchArrival inside whereAt (repr ▸ canon_mk _ _) (northOffWall inside whereAt)
    have dst : admittedNorth c b := target ▸ inside.2
    rw [←repr];rcases mk_cases a b with v|v <;> rw [v]
    · exact ⟨src,dst⟩
    · exact ⟨dst,src⟩
  have touch (a b : Point) (repr : mkEdge a b=e) (old : a∈vertices (run (oneSide h c) t).edges) : b=p := by
    rcases mkTouches (repr.symm ▸ whereAt) with rfl|hit
    · exact False.elim (new old)
    · exact hit
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with branch|jet
  · obtain ⟨⟨a,u⟩,live,choice⟩:=Finset.mem_biUnion.mp branch
    obtain ⟨b,dir,repr⟩:=Finset.mem_image.mp choice
    change mkEdge a (a+b)=e at repr
    have target:=touch a (a+b) repr (liveOld rfl live)
    have next : 1<a.1+b.1 := by have x:=inside.2.1; rw [←target] at x; exact x
    have span : t<2*2^(t+1) := by have u:=Nat.lt_two_pow_self (n:=t+1); omega
    have status:=twoGasketCensusLoose h (t+1) c size base t span stop a u live
    apply make a (a+b) repr ⟨?_,liveInsideCap live⟩ target
    rcases status with ⟨i,_,pos,fromR⟩|west
    · obtain ⟨bx,by'⟩:=b
      rw [pos] at dir next
      have d:=List.mem_toFinset.mp dir
      change (bx,by')∈branchDirs (1-u.1,2*(i:ℤ)+1-u.2) at d
      rw [show 1-u.1= -1 by omega] at d
      by_cases yy : 2*(i:ℤ)+1-u.2=0 <;> simp [branchDirs,yy] at d <;> dsimp at next <;> omega
    · exact west.1
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet; split at jet
    · rename_i test
      have eq:=(Finset.mem_singleton.mp jet).symm
      have orig:=jetSource (c:=c) test.1 test.2.1
      obtain ⟨f,wall,inc⟩:=Finset.mem_biUnion.mp orig
      have old : ((↑(t+1:ℕ):ℤ)-1,(↑(t+1:ℕ):ℤ)/2-1)∈vertices (run (oneSide h c) t).edges := Finset.mem_biUnion.mpr ⟨f,wallsRemain (oneSide h c) t wall,inc⟩
      apply make _ _ eq ⟨by dsimp; omega,test.2.2.2⟩ (touch _ _ eq old)
    · simp at jet

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- A literal frozen child wall diagonal has its geometric orientation
from the smaller x-coordinate. The horizontal roof intervals disappear
under this premise. -/
theorem axialWallShape {h : ℕ} {e : Edge}
    (wall : e∈(axial h).walls) (dg : isDiag e=true) :
    ∃ a b, mkEdge a b=e ∧ sideDiagonal (2*h) a b := by
  rcases Finset.mem_union.mp wall with back|roof
  · obtain ⟨i,lo,side⟩:=Finset.mem_biUnion.mp back
    have bound:=Finset.mem_range.mp lo
    rcases Finset.mem_insert.mp side with f|f
    · refine ⟨_,_,f.symm,Or.inl ?_⟩;dsimp;omega
    · replace f:=Finset.mem_singleton.mp f
      refine ⟨_,_,f.symm,Or.inl ?_⟩;dsimp;omega
  · obtain ⟨i,lo,side⟩:=Finset.mem_biUnion.mp roof
    have bound:=Finset.mem_range.mp lo
    have on (upper : Bool) (id : e=mkEdge (sideLip h upper i) (sideLip h upper (i+1))) :
        ∃ a b, mkEdge a b=e ∧ sideDiagonal (2*h) a b := by
      refine ⟨_,_,id.symm,Or.inr ?_⟩
      rw [id,diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at dg
      cases upper <;> dsimp [sideLip] at dg ⊢ <;> omega
    rcases Finset.mem_insert.mp side with first|last
    · exact on false first
    · exact on true (Finset.mem_singleton.mp last)

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

theorem northNoWallCross (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (limit : t≤2*h)
    (watch : northWatched s c e)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) (dia : isDiag e=true) :
    oppDiag e∉((northFrame s).script (northChild s c)).walls := by
  intro hit
  obtain ⟨f,hf,img⟩:=Finset.mem_image.mp hit
  have dg : isDiag f=true := by
    rw [←(northFrame s).edge_diag f,img]; exact opposite_is_diagonal dia
  obtain ⟨a,b,loc,se⟩:=Oblique.axialWallShape hf dg
  rw [←loc,Frame.edge_mk,northAt,northAt] at img
  let P:=northPlace s a
  let Q:=northPlace s b
  have oriented : P.2<Q.2 := by dsimp [P,Q,northPlace]; unfold sideDiagonal at se; omega
  have corners : mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)=oppDiag e := rfl
  have near : Adjacent e.1 e.2 := by
    have u:=(currentEdges (allTips h c t) add).2.2
    unfold heading at u; unfold Adjacent; split at u <;> omega
  have box:=northWatchRange near (show northWatched s c (mkEdge e.1 e.2) from watch.1.symm ▸ watch)
  have h1:=(currentEdges (allTips h c t) add).1.2.1
  have h2:=(currentEdges (allTips h c t) add).2.1.2.1
  have whereAt : 1<P.1 ∧ P.1+P.2<c ∧ Q.2≤2*(h:ℤ)-1 := by
    rcases in_mk_edge (img.trans corners.symm) with ⟨u,v⟩|⟨u,v⟩
    all_goals change P=_ at u; change Q=_ at v; rw [u,v] at oriented ⊢; dsimp at oriented ⊢; omega
  obtain ⟨n,_,wall⟩:=northDiagonalBorn s base age se whereAt.1 whereAt.2.1 whereAt.2.2
  rw [img] at wall
  have good : mkEdge e.1 e.2∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by rwa [watch.1]
  exact Oblique.noFuture (k:=n) good (by rwa [watch.1]) (by rwa [watch.1])

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthEnterFacts
end NorthEnterFacts
open NorthEnterFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

private theorem NorthEnterFacts.toPlacedJet {s : Seed} {c : ℤ} {t : ℕ} {p q : Point}
    (sched : (p,q)∈axialJets s.H t) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt t := by
  have image0 : mkEdge p q∈(northChild s c).jetsAt t :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨sched,decide_eq_true ⟨right,cap⟩⟩,rfl⟩
  change _∈((northChild s c).jetsAt t).image (northFrame s).edge
  simpa only [Frame.edge_mk,northAt] using Finset.mem_image_of_mem (northFrame s).edge image0

private theorem NorthEnterFacts.turnEntry (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : t≤2*h)
    (w : northWatched s c (mkEdge (northPlace s p) (northPlace s q)))
    (hit : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (live : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (turn : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) (mkEdge (northPlace s p) (northPlace s q)) := by
  have hd:=nextDirection (allTips _ _ _ _ _ live).2 turn
  have close : Adjacent (northPlace s p) (northPlace s q) := by
    change heading (t+1) ((northPlace s q).1-(northPlace s p).1) ((northPlace s q).2-(northPlace s p).2) at hd
    unfold heading at hd; unfold Adjacent; split at hd <;> omega
  have lnear : Adjacent p q := by dsimp [Adjacent,northPlace] at close ⊢; omega
  obtain ⟨right,rightQ,pc,qc⟩:=northWatchRange close w
  have cap:=liveInsideCap live
  have ps:=(allTips _ _ _ _ _ live).1.2.1
  by_cases inn : sideInside (2*s.H) p
  · right
    refine ⟨northPlace s p,u,insideAt.mpr ⟨inn,right,cap⟩,live,?_⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,by
      change mkEdge _ (northPlace s p+(northPlace s q-northPlace s p))=_
      congr 1; abel⟩
  · have inner := (northWatchInside lnear w).resolve_left inn
    have qw : (northPlace s q).2≤2*(h:ℤ)-1 := by dsimp [Adjacent] at close; omega
    have rim:=(northEntryClosed s base age inner lnear right rightQ pc qc (by omega) qw hit).resolve_left inn
    exact Or.inl (toPlacedJet (northOnlyScripted s base age big rim inner right cap (by omega) live turn) right cap)

theorem northEnter (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : t≤2*h)
    (w : northWatched s c e)
    (hit : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    e∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) e := by
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).1
  let g:=northFrame s
  rcases Finset.mem_union.mp raw with branches|jet
  · obtain ⟨⟨a,u⟩,live,br⟩:=Finset.mem_biUnion.mp branches
    obtain ⟨d,turn,eq⟩:=Finset.mem_image.mp br
    change mkEdge a (a+d)=e at eq
    let p:=g.inverse a
    let q:=g.inverse (a+d)
    have pa : northPlace s p=a := g.point_inverse _
    have qb : northPlace s q=a+d := g.point_inverse _
    change mkEdge a (a+d)=e at eq
    have er : mkEdge (northPlace s p) (northPlace s q)=e := by rwa [pa,qb]
    rw [←er] at w hit ⊢
    apply turnEntry s base age big stop w hit (by rwa [pa])
    rw [pa,qb,show a+d-a=d by abel];exact List.mem_toFinset.mp turn
  · change e∈oneJet h (t+1) c at jet
    let p:=g.inverse e.1
    let q:=g.inverse e.2
    have pa : northPlace s p=e.1 := g.point_inverse _
    have qb : northPlace s q=e.2 := g.point_inverse _
    have eq : mkEdge (northPlace s p) (northPlace s q)=e := by rw [pa,qb,w.1]
    have near : Adjacent p q := by
      have hd:=(currentEdges (allTips h c t) hit).2.2
      rw [←pa,←qb] at hd
      dsimp [heading,Adjacent,northPlace] at hd ⊢; split at hd <;> omega
    have ins:=northWatchInside near (eq.symm ▸ w)
    have both:=bothVertices (eq.symm ▸ jet)
    rcases ins with ip|iq
    · exact False.elim (northJetMiss s age ip both.1)
    · exact False.elim (northJetMiss s age iq both.2)

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthEmitFacts
end NorthEmitFacts
open NorthEmitFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

private theorem NorthEmitFacts.centerZero (n : ℕ) : pascal (n+1) 0=0 := by
  have sym (r : ℕ) (z : ℤ) : pascal r (-z)=pascal r z := by
    induction r generalizing z with
    | zero => simp [pascal]
    | succ r ih =>
      change pascal r (-z-1)+pascal r (-z+1)=pascal r (z-1)+pascal r (z+1)
      rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]
  change pascal n (-1)+pascal n 1=0
  rw [sym,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem northRoomJetSharp (s : Primary.Seed) {h a : ℕ} {c : ℤ} (upper : Bool)
    (base : 5<c) (first : 1≤a) (range : a<s.H) (age : 3 ≤ s.r+a) (size : s.r+a-1≤h)
    (right : 1<(northPlace s (sideLip s.H upper (2*a))).1)
    (cap : (northPlace s (sideLip s.H upper (2*a))).1+
      (northPlace s (sideLip s.H upper (2*a))).2<c) :
    let p:=northPlace s (sideLip s.H upper (2*a))
    let dx : ℤ := if upper then -1 else 1
    mkEdge p (p+(dx,0))∈offers (oneSide h c) (2*(s.r+a)) (run (oneSide h c) (2*(s.r+a)-1)) := by
  dsimp only
  let r:=s.r+a
  let p:=northPlace s (sideLip s.H upper (2*a))
  let dx : ℤ := if upper then -1 else 1
  have dxunit : dx=1 ∨ dx= -1 := by cases upper <;> simp [dx]
  have py : p.2=2*(r:ℤ)-3 := by dsimp [r,p,northPlace,sideLip]; omega
  have lit:=Primary.lipRows s a range
  have earlier:=Primary.lipRows s (a-1) (by omega)
  have row : s.r+(a-1)=r-1 := by dsimp [r]; omega
  rw [row] at earlier
  have now : pascal r (p.1-1)≠0 := by
    cases upper
    · convert lit.1 using 2 <;> dsimp [r,p,northPlace,sideLip] <;> omega
    · convert lit.2 using 2 <;> dsimp [r,p,northPlace,sideLip] <;> omega
  have prior : pascal (r-1) (p.1-dx-1)≠0 := by
    cases upper
    · convert earlier.1 using 2 <;> dsimp [dx,p,northPlace,sideLip] <;> omega
    · convert earlier.2 using 2 <;> dsimp [dx,p,northPlace,sideLip] <;> omega
  have peq : (p.1,2*(r:ℤ)-3)=p := Prod.ext rfl py.symm
  have cut : p.1+2*(r:ℤ)-3<c := by change p.1+p.2<c at cap; omega
  have hright : 1<p.1 := right
  have notcenter : p.1-dx-1≠0 := by
    intro eq; rw [eq] at prior
    have z:=centerZero (r-2)
    rw [show r-2+1=r-1 by omega] at z
    exact prior z
  have raw:=northHorizontalOfferAt (h:=h) base age size dxunit (by omega : 1<p.1)
    (by omega) cut now prior
  have dest : (p.1+dx,2*(r:ℤ)-3)=p+(dx,0) := by apply Prod.ext <;> dsimp <;> omega
  rwa [peq,dest] at raw


theorem northEmit (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (stop : 2*s.r-2+t≤2*h)
    (input : e∈((northFrame s).script (northChild s c)).jetsAt (t+1)) :
    e∈offers (oneSide h c) (2*s.r-2+t+1) (run (oneSide h c) (2*s.r-2+t)) := by
  obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,hj,rfl⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,withinRegion⟩:=Finset.mem_filter.mp hj
  change northMask s c p=true at withinRegion
  have allowed:=of_decide_eq_true withinRegion
  change 1<(northPlace s p).1 ∧ (northPlace s p).1+(northPlace s p).2<c at allowed
  change (p,q)∈axialJets s.H (t+1) at jet
  rw [Frame.edge_mk,northAt,northAt]
  unfold axialJets at jet; split at jet
  · rename_i gate
    let a:=(t+1)/2-1
    have n : 2*a+2=t+1 := by dsimp [a]; omega
    have tc : 2*s.r-2+t+1=2*(s.r+a) := by omega
    have prev : 2*s.r-2+t=2*(s.r+a)-1 := by omega
    rw [tc,prev]
    have use (upper : Bool) (eq : p=sideLip s.H upper (2*a))
        (endpt : northPlace s q=northPlace s p+((if upper then -1 else 1 : ℤ),0)) :
        mkEdge (northPlace s p) (northPlace s q)∈offers (oneSide h c) (2*(s.r+a)) (run (oneSide h c) (2*(s.r+a)-1)) := by
      rw [endpt,eq]
      apply northRoomJetSharp s upper base (by omega) (by omega) (by omega) (by omega)
      · rw [←eq]; exact allowed.1
      · rw [←eq]; exact allowed.2
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply use false <;> apply Prod.ext <;> dsimp [sideLip,northPlace] <;> omega
    · apply use true <;> apply Prod.ext <;> dsimp [sideLip,northPlace] <;> omega
  · simp at jet

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

/-- A physically addressed northern pocket evolves as its actual clipped
axial child at each eligible original clock. Both directions preserve
the complete incoming arrow, including when the arrow crosses a crop. -/
theorem northCopiedFits (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (size : 2≤h)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) (stop : 2*s.r-2+t≤2*h) :
    Fits (northInterior s c) (northWatched s c)
      (run (oneSide h c) (2*s.r-2+t)) (run ((northFrame s).script (northChild s c)) t) := by
  apply runFitsUntil _ _ (2*s.r-2) t (northInitial s h c age) _ t (by omega)
  intro q before
  have bound : 2*s.r-2+q≤2*h := by omega
  constructor
  · intro p inside
    change insideCap c p=northMask s c ((northFrame s).inverse p)
    have pt : northPlace s ((northFrame s).inverse p)=p := (northFrame s).point_inverse p
    simp [insideCap,northMask,pt,inside.2.1]
  · intro e _; rfl
  · exact fun watch dg=>watchShadow watch dg
  · exact wallsRemain _ _
  · intro e w a dg; exact northNoWallCross s base age bound w a dg
  · intro e _ free; rwa [accepted_eq_free]
  · intro e _ jet; exact northEmit s base age bound jet
  · intro e w hit
    have d:=northEnter s base age big bound w hit
    rwa [show 2*s.r-2+q+1-(2*s.r-2)=q+1 by omega] at d
  · exact fun _ raw=>northLocalize raw
  · exact fun i empty a inc=>northParentWatch base size bound i empty a inc
  · exact fun i empty a inc=>northLocalWatch i empty a inc

theorem northCopiedTip (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (size : 2≤h)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) (stop : 2*s.r-2+t≤2*h) (p u : Point)
    (inside : sideInside (2*s.H) p) (mask : northMask s c p=true) :
    ((northPlace s p,northPlace s u)∈(run (oneSide h c) (2*s.r-2+t)).live) ↔
    (p,u)∈(run (northChild s c) t).live :=
  ((northCopiedFits s base size age big t stop).tips
    (insideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (northPlacedTips s c t p u)

/-- If an admissible pocket record exists at time T, its local age is
positive. This direction also handles T before the pocket is installed. -/
theorem northCopiedWitness (s : Seed) {h T : ℕ} {c : ℤ} (base : 5<c) (size : 2≤h)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : T≤2*h) {p U : Point}
    (inside : sideInside (2*s.H) p) (right : 1<(northPlace s p).1)
    (live : (northPlace s p,U)∈(run (oneSide h c) T).live) :
    2*s.r-2<T ∧ ∃u,northPlace s u=U ∧ (p,u)∈(run (northChild s c) (T-(2*s.r-2))).live := by
  have cut:=liveInsideCap live
  have w:=(allTips h c T _ _ live).1.2.1
  have low:=(northInteriorBounds (insideAt.mpr ⟨inside,right,cut⟩)).2
  have past : 2*s.r-2<T := by omega
  let u:=(northFrame s).inverse U
  have place : northPlace s u=U := (northFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (northCopiedTip s base size age big _ (by omega) p u inside (decide_eq_true ⟨right,cut⟩)).mp
  rwa [place,show 2*s.r-2+(T-(2*s.r-2))=T by omega]

end ToothpickGrowth.Room.Frozen.AxialChamber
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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantRankFacts
end SlantRankFacts
open SlantRankFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

def slantInterior (s : Seed) (c : ℤ) (p : Point) : Prop :=
  obInside s.H ((slantFrame s).inverse p) ∧ p.1+p.2<c
def slantWatched (s : Seed) (c : ℤ) : Edge→Prop :=
  Watch (slantInterior s c) (fun p=>p.1+p.2<c) ((slantFrame s).script (slantChild s c)).walls

theorem slantInsideAt {s : Seed} {c : ℤ} {p : Point} :
    slantInterior s c (slantPlace s p) ↔ obInside s.H p ∧ (slantPlace s p).1+(slantPlace s p).2<c := by
  unfold slantInterior; rw [←slantAt,Frame.inverse_point,slantAt]

private theorem SlantRankFacts.directMk {I M : Point→Prop} {p q : Point} :
    Direct I M (mkEdge p q) ↔ M p ∧ M q ∧ (I p ∨ I q) := by
  rcases mk_cases p q with o|o <;> rw [o] <;> dsimp [Direct] <;> tauto

theorem slantWatchRange {s : Seed} {c : ℤ} {p q : Point}
    (near : Adjacent p q) (w : slantWatched s c (mkEdge p q)) :
    p.1+p.2≤c ∧ q.1+q.2≤c := by
  rcases w.2.2 with z|⟨_,z⟩
  · obtain ⟨a,b,_⟩:=directMk.mp z; omega
  · rw [opp_mk] at z
    obtain ⟨a,b,_⟩:=directMk.mp z; dsimp [Adjacent] at near a b; omega

theorem slantSeenShape {s : Seed} {c : ℤ} {p q : Point} (big : 2 ≤ s.H) (near : Adjacent p q)
    (w : slantWatched s c (mkEdge (slantPlace s p) (slantPlace s q))) :
    obInside s.H p ∨ obInside s.H q ∨ obTangent s.H p q ∨ obTangent s.H q p := by
  rcases w.2.2 with m|⟨dg,z⟩
  · rcases (directMk.mp m).2.2 with a|b
    · exact Or.inl (slantInsideAt.mp a).1
    · exact Or.inr (Or.inl (slantInsideAt.mp b).1)
  · rw [opp_mk] at z
    have a : ((slantPlace s p).1,(slantPlace s q).2)=slantPlace s (p.1,q.2) := rfl
    have b : ((slantPlace s q).1,(slantPlace s p).2)=slantPlace s (q.1,p.2) := rfl
    rw [a,b] at z
    have diff : p.1≠q.1 ∧ p.2≠q.2 := by simp [diag_mk,slantPlace] at dg;omega
    have wall {a b : Point} (d : obDiagonal s.H a b) :
        mkEdge (slantPlace s a) (slantPlace s b)∈((slantFrame s).script (slantChild s c)).walls := by
      change _∈(slantFrame s).edges (oblique s.H).walls
      rw [←slantAt,←slantAt,←Frame.edge_mk]
      exact Finset.mem_image_of_mem _ (obWallDiag d)
    have exclude : ¬obDiagonal s.H p q ∧ ¬obDiagonal s.H q p :=
      ⟨fun x=>w.2.1 (wall x),fun x=>w.2.1 (mk_swap _ _ ▸ wall x)⟩
    rcases (directMk.mp z).2.2 with yes|yes
    · have data:=obOtherCorners (show (2:ℤ)≤(s.H:ℤ) by omega) (slantInsideAt.mp yes).1
        (show Adjacent (q.1,p.2) (p.1,q.2) by dsimp [Adjacent] at near ⊢;omega)
        (by dsimp; omega) (by dsimp; omega)
      change obInside s.H q ∨ obInside s.H p ∨ obDiagonal s.H q p ∨ obDiagonal s.H p q ∨
        obTangent s.H q p ∨ obTangent s.H p q at data
      tauto
    · have data:=obOtherCorners (show (2:ℤ)≤(s.H:ℤ) by omega) (slantInsideAt.mp yes).1
        (show Adjacent (p.1,q.2) (q.1,p.2) by dsimp [Adjacent] at near ⊢;omega)
        (by dsimp; omega) (by dsimp; omega)
      change obInside s.H p ∨ obInside s.H q ∨ obDiagonal s.H p q ∨ obDiagonal s.H q p ∨
        obTangent s.H p q ∨ obTangent s.H q p at data
      tauto

theorem slantEntryClosed (s : Seed) {h t : ℕ} {c : ℤ} {p q : Point}
    (range : c≤3*(h:ℤ)) (inside : obInside s.H q) (adj : Adjacent p q)
    (pc : (slantPlace s p).1+(slantPlace s p).2≤c) (qc : (slantPlace s q).1+(slantPlace s q).2≤c)
    (a : mkEdge (slantPlace s p) (slantPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    obInside s.H p ∨ obVertex s.H p := by
  by_cases yes : obInside s.H p
  · exact Or.inl yes
  right
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  rcases obBarrier (by omega) inside yes adj with rim|⟨xx,yy,w⟩
  · exact rim
  have dg : isDiag (mkEdge (slantPlace s p) (slantPlace s q))=true := by simp [diag_mk,slantPlace,xx,yy]
  have ord {a b : Point} (u : obDiagonal s.H a b) : a.1<b.1 ∧ a.2<b.2 := by
    rcases u with l|l <;> dsimp [roofDiagonal,Prod.swap] at l <;> omega
  rcases w with l|l
  · have o:=ord l
    obtain ⟨k,atW⟩:=slantDiagonalBorn s l range (by dsimp [slantPlace] at pc qc o ⊢;omega)
    apply False.elim;apply Oblique.noFuture (k:=k) a dg
    rw [opp_mk];exact atW
  · have o:=ord l
    obtain ⟨k,atW⟩:=slantDiagonalBorn s l range (by dsimp [slantPlace] at pc qc o ⊢;omega)
    apply False.elim;apply Oblique.noFuture (k:=k) a dg
    rw [opp_mk,mk_swap];exact atW

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantInitialFacts
end SlantInitialFacts
open SlantInitialFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

theorem slantInitiallyVacant (s : Seed) {h : ℕ} {c : ℤ} {p : Point} (inside : obInside s.H p) :
    slantPlace s p∉vertices (run (oneSide h c) (2*(s.r+1))).edges := by
  apply slantVacant <;> dsimp [obInside,slantPlace,level,Seed.r] at inside ⊢ <;> omega

theorem slantOffWall {s : Seed} {c : ℤ} {e : Edge} {p : Point} (big : 2 ≤ s.H)
    (inside : slantInterior s c p) (tip : touches e p) :
    e∉((slantFrame s).script (slantChild s c)).walls := by
  intro wall
  obtain ⟨f,w,eq⟩:=Finset.mem_image.mp wall
  obtain ⟨a,b,repr,ra,rb,_⟩:=obWallEvidence s big w
  rw [←repr,Frame.edge_mk,slantAt,slantAt] at eq
  rw [←eq] at tip
  rcases mk_cases (slantPlace s a) (slantPlace s b) with v|v <;> rw [v] at tip <;>
    rcases tip with z|z
  all_goals
    rw [←z] at inside
    have v:=(slantInsideAt.mp inside).1
    dsimp [obInside,obVertex,obRim,Prod.swap] at v ra rb; omega

private theorem SlantInitialFacts.localEmpty {s : Seed} {c : ℤ} {p : Point} (big : 2 ≤ s.H)
    (inside : slantInterior s c p) : p∉vertices ((slantFrame s).script (slantChild s c)).walls := by
  intro on
  obtain ⟨e,wall,ends⟩:=Finset.mem_biUnion.mp on
  simp only [Finset.mem_insert,Finset.mem_singleton] at ends
  exact slantOffWall big inside (ends.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)) wall

private theorem SlantInitialFacts.initialTangent (s : Seed) {h : ℕ} {c : ℤ} {p q : Point}
    (big : 2 ≤ s.H) (tg : obTangent s.H p q) :
    mkEdge (slantPlace s p) (slantPlace s q)∉(run (oneSide h c) (2*(s.r+1))).edges := by
  intro old
  have eq : 2*(s.r+1)=2*s.r+1+1 := by omega
  rw [eq] at old
  have alternatives:=lastEdgeBehind old
  dsimp [obTangent,slantPlace,level,onLip,Seed.r] at tg alternatives;omega

theorem slantInitial (s : Seed) (h : ℕ) (c : ℤ) (big : 2 ≤ s.H) :
    Fits (slantInterior s c) (slantWatched s c) (run (oneSide h c) (2*(s.r+1)))
      (initial ((slantFrame s).script (slantChild s c))) := by
  let g:=slantFrame s
  have clear {p : Point} (i : slantInterior s c p) :
      p∉vertices (run (oneSide h c) (2*(s.r+1))).edges := by
    let a:=g.inverse p
    have pa : slantPlace s a=p := g.point_inverse _
    rw [←pa] at i ⊢; exact slantInitiallyVacant s (slantInsideAt.mp i).1
  constructor
  · intro e w
    change _ ↔ e∈((slantFrame s).script (slantChild s c)).walls
    refine iff_of_false ?_ w.2.1
    intro old
    let p:=g.inverse e.1;let q:=g.inverse e.2
    have pa : slantPlace s p=e.1 := g.point_inverse _
    have qb : slantPlace s q=e.2 := g.point_inverse _
    have repr : mkEdge (slantPlace s p) (slantPlace s q)=e := by rw [pa,qb,w.1]
    have n:=historyUnit old
    rw [←pa,←qb] at n
    have near : Adjacent p q := by dsimp [slantPlace,Adjacent] at n ⊢; omega
    rw [←repr] at old w
    rcases slantSeenShape big near w with ip|iq|tg|tg
    · exact slantInitiallyVacant s ip (bothVertices old).1
    · exact slantInitiallyVacant s iq (bothVertices old).2
    · exact initialTangent s big tg old
    · exact initialTangent s big tg (mk_swap _ _ ▸ old)
  · intro p i;exact iff_of_false (clear i) (localEmpty big i)
  · intro p u i
    refine iff_of_false (fun x=>clear i (liveOld (s:=oneSide h c) rfl x)) ?_
    simp [initial,Frame.script,Frame.records,slantChild,withCuts]

end ToothpickGrowth.Room.Frozen.AxialChamber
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
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary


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
namespace SlantSourcesFacts
end SlantSourcesFacts
open SlantSourcesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

def slantCut (s : Seed) (c : ℤ) : ℤ := c-(3*(s.U:ℤ)+3*(s.V:ℤ)+2*(s.H:ℤ)+2)

theorem slantChildLimited (s : Seed) (c : ℤ) :
    slantChild s c = Oblique.limited s.H (obRear s.H) (fun n=>decide (n<slantCut s c)) := by
  unfold slantChild Oblique.limited
  congr 1
  funext p
  change decide ((slantPlace s p).1+(slantPlace s p).2<c)=decide (p.1+p.2<slantCut s c)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq];dsimp [slantPlace,slantCut];omega

theorem slantLocalPoint {s : Seed} {c : ℤ} {t : ℕ} {p u : Point}
    (live : (p,u)∈(run ((slantFrame s).script (slantChild s c)) t).live) : slantInterior s c p := by
  let g:=slantFrame s
  obtain ⟨a,pa⟩ : ∃a,slantPlace s a=p := ⟨g.inverse p,g.point_inverse _⟩
  obtain ⟨b,ub⟩ : ∃b,slantPlace s b=u := ⟨g.inverse u,g.point_inverse _⟩
  rw [←pa,←ub] at live
  have record:=(slantPlacedTips s c t a b).mp live
  have geom:=record
  rw [slantChildLimited] at geom
  have inn:=Oblique.nativeEnclosure (by dsimp [Seed.H];positivity) _ _ _ _ geom
  rw [←pa]
  apply slantInsideAt.mpr;refine ⟨inn,?_⟩
  cases t with
  | zero => simp [run,initial,slantChild,withCuts] at record
  | succ t => exact of_decide_eq_true (memArrivals.mp record).2.1

theorem slantLocalize {s : Seed} {c : ℤ} {t : ℕ} {e : Edge}
    (raw : e∈offers ((slantFrame s).script (slantChild s c)) (t+1)
      (run ((slantFrame s).script (slantChild s c)) t)) :
    e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1) ∨
    fromInside (slantInterior s c) (run ((slantFrame s).script (slantChild s c)) t) e := by
  rcases Finset.mem_union.mp raw with br|jet
  · obtain ⟨⟨p,u⟩,hl,hb⟩:=Finset.mem_biUnion.mp br
    exact Or.inr ⟨p,u,slantLocalPoint hl,hl,hb⟩
  · exact Or.inl jet

private theorem SlantSourcesFacts.originWatch {s : Seed} {c : ℤ} {e : Edge} {p : Point} {W : Finset Edge}
    (big : 2 ≤ s.H) (inside : slantInterior s c p) (empty : p∉vertices W) (whereAt : touches e p)
    {a b : Point} (eq : mkEdge a b=e) (old : a∈vertices W) (src : a.1+a.2<c) : slantWatched s c e := by
  have dw:=whereAt
  rw [←eq] at dw
  have endpt : b=p := by
    rcases mk_cases a b with ea|ea <;> rw [ea] at dw <;>
      rcases dw with j|j <;> first | exact j | exact False.elim (empty (j ▸ old))
  have dst : b.1+b.2<c := endpt ▸ inside.2
  apply watchArrival inside whereAt (eq ▸ canon_mk _ _) (slantOffWall big inside whereAt)
  rw [←eq];rcases mk_cases a b with ea|ea <;> rw [ea]
  · exact ⟨src,dst⟩
  · exact ⟨dst,src⟩

theorem slantLocalWatch {s : Seed} {c : ℤ} {t : ℕ} {e : Edge} {p : Point} (big : 2 ≤ s.H)
    (inside : slantInterior s c p) (new : p∉vertices (run ((slantFrame s).script (slantChild s c)) t).edges)
    (add : e∈accepted ((slantFrame s).script (slantChild s c)) (t+1) (run ((slantFrame s).script (slantChild s c)) t))
    (whereAt : touches e p) : slantWatched s c e := by
  let g:=slantFrame s; let sc:=slantChild s c
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with raw|jet
  · obtain ⟨⟨a,u⟩,hot,hb⟩:=Finset.mem_biUnion.mp raw
    obtain ⟨dir,_,eq⟩:=Finset.mem_image.mp hb
    apply originWatch big inside new whereAt eq (liveOld (s:=g.script sc) ?_ hot) (slantLocalPoint hot).2
    simp [g,sc,Frame.script,Frame.records,slantChild,withCuts]
  · obtain ⟨f,pre,eq⟩:=Finset.mem_image.mp jet
    obtain ⟨⟨a,b⟩,both,fe⟩:=Finset.mem_image.mp pre
    obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
    have rim : obVertex s.H a := by
      change (a,b)∈obJets s.H (t+1) at jet
      unfold obJets at jet
      split at jet
      · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
        rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,obVertex,obRim,Prod.swap] <;> omega
      · simp at jet
    change mkEdge a b=f at fe
    rw [←fe,Frame.edge_mk] at eq
    apply originWatch big inside new whereAt eq ?_ (of_decide_eq_true mask)
    have wall := (g.vertex (oblique s.H).walls a).mpr (obStaticSite (by omega) rim)
    obtain ⟨ed,atW,site⟩:=Finset.mem_biUnion.mp wall
    exact Finset.mem_biUnion.mpr ⟨ed,wallsRemain (g.script sc) t atW,site⟩

theorem slantParentWatch {s : Seed} {h t : ℕ} {c : ℤ} {e : Edge} {p : Point}
    (big : 2 ≤ s.H) (inside : slantInterior s c p) (new : p∉vertices (run (oneSide h c) t).edges)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (whereAt : touches e p) : slantWatched s c e := by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with branch|jet
  · obtain ⟨⟨a,u⟩,live,choice⟩:=Finset.mem_biUnion.mp branch
    obtain ⟨b,dir,repr⟩:=Finset.mem_image.mp choice
    exact originWatch big inside new whereAt repr (liveOld rfl live) (liveInsideCap live)
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet; split at jet
    · rename_i test
      have eq:=(Finset.mem_singleton.mp jet).symm
      have orig:=jetSource (c:=c) test.1 test.2.1
      obtain ⟨f,wall,inc⟩:=Finset.mem_biUnion.mp orig
      apply originWatch big inside new whereAt eq ?_ test.2.2.2
      exact Finset.mem_biUnion.mpr ⟨f,wallsRemain (oneSide h c) t wall,inc⟩
    · simp at jet

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem slantSideOffer {h i j : ℕ} {c : ℤ} (jp : 0<j)
    (size : nodeClock i j≤2*h) (cap : (pupil i j).1+(pupil i j).2<c)
    (on : Primary.cell i j≠0) (d b : Point)
    (choice : (d=(1,0) ∧ b=(1,-1) ∧ 0 < i ∧ Primary.cell (i-1) j≠0) ∨
      (d=(0,1) ∧ b=(-1,1) ∧ Primary.cell i (j-1)≠0)) :
    mkEdge (pupil i j) (pupil i j+b)∈
      offers (oneSide h c) (nodeClock i j+1) (run (oneSide h c) (nodeClock i j)) := by
  have hl:=slantEvenFrom (h:=h) jp size cap on d (by tauto)
  apply offeredTurn hl
  rcases choice with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [branchDirs]

/-- The actual off-leading departures at both lips of a slant hole are the
canonical inward scripted diagonals, with the source-only sum crop. -/
theorem slantRoomJet (s : Seed) {h d : ℕ} {c : ℤ} (low : Bool)
    (first : 1≤d) (range : d<s.H) (size : s.r+d+1≤h)
    (cap : let a:=obLip s.H (2*d); let p:=slantPlace s (if low then a.swap else a); p.1+p.2<c) :
    let a:=obLip s.H (2*d)
    let p:=slantPlace s (if low then a.swap else a)
    let b : Point:=if low then (-1,1) else (1,-1)
    mkEdge p (p+b)∈offers (oneSide h c) (2*(s.r+d+1)+1) (run (oneSide h c) (2*(s.r+d+1))) := by
  let I:=s.U+(if low then s.H else d)
  let J:=s.V+(if low then d else s.H)
  let a:=obLip s.H (2*d)
  let p:=slantPlace s (if low then a.swap else a)
  let dir : Point:=if low then (0,1) else (1,0)
  let b : Point:=if low then (-1,1) else (1,-1)
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have Jpos : 0<J := by cases low <;> dsimp [J] <;> omega
  have T : nodeClock I J=2*(s.r+d+1) := by cases low <;> dsimp [I,J,nodeClock,Seed.r] <;> omega
  have pe : pupil I J=p := by
    cases low <;> apply Prod.ext <;> dsimp [p,a,I,J,slantPlace,obLip,pupil,slantNode] <;> omega
  have now:=lipRows s d range
  have prior:=lipRows s (d-1) (by omega)
  have on : Primary.cell I J≠0 := by
    have row : I+J=s.r+d := by cases low <;> dsimp [I,J,Seed.r] <;> omega
    unfold Primary.cell
    rw [row]
    cases low
    · rw [show (I:ℤ)-J=s.y+d by dsimp [I,J,Seed.y]; omega]; exact now.1
    · rw [show (I:ℤ)-J=s.y+2*s.H-d by dsimp [I,J,Seed.y]; omega]; exact now.2
  have parents : (dir=(1,0) ∧ b=(1,-1) ∧ 0 < I ∧ Primary.cell (I-1) J≠0) ∨
      (dir=(0,1) ∧ b=(-1,1) ∧ Primary.cell I (J-1)≠0) := by
    cases low
    · left
      refine ⟨rfl,rfl,by dsimp [I]; omega,?_⟩
      unfold Primary.cell
      rw [show (I-1)+J=s.r+(d-1) by dsimp [I,J,Seed.r]; omega,
          show ((I-1:ℕ):ℤ)-J=s.y+(d-1:ℕ) by dsimp [I,J,Seed.y]; omega]
      exact prior.1
    · right
      refine ⟨rfl,rfl,?_⟩
      unfold Primary.cell
      rw [show I+(J-1)=s.r+(d-1) by dsimp [I,J,Seed.r]; omega,
          show (I:ℤ)-(J-1:ℕ)=s.y+2*s.H-(d-1:ℕ) by dsimp [I,J,Seed.y]; omega]
      exact prior.2
  have raw:=slantSideOffer (h:=h) Jpos (by omega) (by rw [pe]; exact cap) on dir b parents
  dsimp only
  rwa [pe,T] at raw

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem slantEmit (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge} (stop : 2*(s.r+1)+t≤2*h)
    (input : e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1)) :
    e∈offers (oneSide h c) (2*(s.r+1)+t+1) (run (oneSide h c) (2*(s.r+1)+t)) := by
  obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,hj,rfl⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,withinRegion⟩:=Finset.mem_filter.mp hj
  change slantMask s c p=true at withinRegion
  have ok : (slantPlace s p).1+(slantPlace s p).2<c := of_decide_eq_true withinRegion
  change (p,q)∈obJets s.H (t+1) at jet
  change mkEdge (slantPlace s (mkEdge p q).1) (slantPlace s (mkEdge p q).2)∈_
  rw [show mkEdge (slantPlace s (mkEdge p q).1) (slantPlace s (mkEdge p q).2)=mkEdge (slantPlace s p) (slantPlace s q) from (slantFrame s).edge_mk p q]
  unfold obJets at jet;split at jet
  · rename_i gate
    let d:=t/2
    have co : 2*d=t := by dsimp [d];omega
    have pre : 2*(s.r+1)+t=2*(s.r+d+1) := by omega
    rw [pre]
    have use (low : Bool) (eq : p=if low then (obLip s.H (2*d)).swap else obLip s.H (2*d))
        (endpt : slantPlace s q=slantPlace s p+(if low then (-1,1) else (1,-1))) :
        mkEdge (slantPlace s p) (slantPlace s q)∈offers (oneSide h c) (2*(s.r+d+1)+1)
          (run (oneSide h c) (2*(s.r+d+1))) := by
      rw [endpt,eq]
      apply slantRoomJet s low (by omega) (by omega) (by omega)
      dsimp only;rw [←eq];exact ok
    simp only [Nat.add_sub_cancel,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply use false
      · simp [co]
      · apply Prod.ext <;> dsimp [slantPlace,obLip] <;> omega
    · apply use true
      · simp [co]
      · apply Prod.ext <;> dsimp [slantPlace,obLip] <;> omega
  · simp at jet

theorem slantNoJet {s : Seed} {h t : ℕ} {c : ℤ} {p : Point} (inside : obInside s.H p) :
    slantPlace s p∉vertices (oneJet h t c) := by
  unfold oneJet
  split
  · intro seen
    obtain ⟨e,old,ends⟩:=Finset.mem_biUnion.mp seen
    obtain rfl:=Finset.mem_singleton.mp old
    simp only [Finset.mem_insert,Finset.mem_singleton] at ends
    rcases mk_cases ((t:ℤ)-1,(t:ℤ)/2-1) ((t:ℤ)-1,(t:ℤ)/2) with eq|eq <;>
      rw [eq] at ends <;> rcases ends with ep|ep
    all_goals
      obtain ⟨xx,yy⟩:=Prod.mk.inj (show (_,_)=_ from ep)
      dsimp [slantPlace,obInside] at xx yy inside
      omega
  · simp [vertices]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- An already installed edge ending at a fresh living vertex determines
its entire incoming arrow, even when first established by a wall lemma. -/
theorem incomingFixed {s : Script} {t : ℕ} {p u a : Point}
    (time : 0<t) (live : (p,u)∈(run s t).live)
    (link : mkEdge a p∈(run s t).edges) : u=a := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨fresh,_,one,m⟩:=memArrivals.mp live
    rcases Finset.mem_union.mp link with old|added
    · exact False.elim (fresh (bothVertices old).2)
    have nbr : a∈neighbors (accepted s (t+1) (run s t)) p := by
      apply (neighbor_iff _ _ _).mpr
      refine ⟨_,added,?_⟩
      rcases mk_cases a p with lt|lt <;> rw [lt] <;> simp
    obtain ⟨v,only⟩:=Finset.card_eq_one.mp one
    rw [only,Finset.mem_singleton] at nbr m
    exact m.trans nbr.symm

/-- Every positive rear coordinate has its corresponding west/south
incoming link in the parent. Both are present at a rear middle site. -/
theorem slantRearOrigin (s : Seed) {h : ℕ} {c x y : ℤ} {u : Point}
    (range : c≤3*(h:ℤ)) (rear : 0≤x ∧ 0≤y ∧ x+y=s.H)
    (live : (slantPlace s (x,y),u)∈(run (oneSide h c) (2*(s.r+1))).live) :
    (0<x → u=slantPlace s (x-1,y)) ∧ (0<y → u=slantPlace s (x,y-1)) := by
  have cap:=liveInsideCap live
  have stop : s.r+1≤h := by dsimp [slantPlace,Seed.r] at cap ⊢; omega
  have use (k : ℕ) (small : k<s.H) (b : Point) (one : b=(1,0) ∨ b=(0,1))
      (dest : slantPlace s (k,(s.H:ℤ)-1-k)+b=slantPlace s (x,y)) :
      u=slantPlace s (k,(s.H:ℤ)-1-k) := by
    have cut : (slantPlace s (k,(s.H:ℤ)-1-k)).1+(slantPlace s (k,(s.H:ℤ)-1-k)).2<c := by
      rw [←dest] at cap; rcases one with rfl|rfl <;> dsimp at cap ⊢ <;> omega
    have link:=slantRearEdge s small stop cut b one
    dsimp only at link
    rw [dest] at link
    exact incomingFixed (by omega) live link
  constructor
  · intro pos; let k:=(x-1).toNat
    have kk : (k:ℤ)=x-1 := Int.toNat_of_nonneg (by omega)
    have here:=use k (by omega) (1,0) (Or.inl rfl) (by apply Prod.ext <;> dsimp [slantPlace] <;> omega)
    rw [here];congr 1;apply Prod.ext <;> dsimp <;> omega
  · intro pos; let k:=x.toNat
    have kk : (k:ℤ)=x := Int.toNat_of_nonneg (by omega)
    have here:=use k (by omega) (0,1) (Or.inr rfl) (by apply Prod.ext <;> dsimp [slantPlace] <;> omega)
    rw [here];congr 1;apply Prod.ext <;> dsimp <;> omega

theorem slantRearOut (s : Seed) {h : ℕ} {c x y X Y : ℤ} {u : Point}
    (range : c≤3*(h:ℤ)) (rear : 0≤x ∧ 0≤y ∧ x+y=s.H) (parallel : X+Y=s.H)
    (live : (slantPlace s (x,y),u)∈(run (oneSide h c) (2*(s.r+1))).live)
    (dir : (X-x,Y-y)∈branchDirs ((slantPlace s (x,y)).1-u.1,(slantPlace s (x,y)).2-u.2)) :
    X<0 ∨ Y<0 := by
  have hb:=slantRearOrigin s range rear live
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  by_cases px : 0<x
  · have oo:=hb.1 px
    by_cases py : 0<y
    · exact False.elim (by have eq:=congrArg Prod.fst (oo.symm.trans (hb.2 py)); dsimp [slantPlace] at eq; omega)
    · rw [oo] at dir
      have dd : (slantPlace s (x,y)).1-(slantPlace s (x-1,y)).1=1 := by dsimp [slantPlace]; omega
      have dy : (slantPlace s (x,y)).2-(slantPlace s (x-1,y)).2=0 := by dsimp [slantPlace]; omega
      rw [dd,dy] at dir; simp [branchDirs] at dir; omega
  · have oo:=hb.2 (by omega)
    rw [oo] at dir
    have dd : (slantPlace s (x,y)).1-(slantPlace s (x,y-1)).1=0 := by dsimp [slantPlace]; omega
    have dy : (slantPlace s (x,y)).2-(slantPlace s (x,y-1)).2=1 := by dsimp [slantPlace]; omega
    rw [dd,dy] at dir; simp [branchDirs] at dir; omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantSocketsFacts
end SlantSocketsFacts
open SlantSocketsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

private theorem SlantSocketsFacts.choices {h t : ℕ} {c : ℤ} {p u d : Point}
    (live : (p,u)∈(run (oneSide h c) t).live) (high : p.1+p.2=level t)
    (turn : d∈branchDirs (p.1-u.1,p.2-u.2)) :
    if t%2=0 then (d=(1,1) ∨ d=(1,-1) ∨ d=(-1,1)) else d=(1,0) ∨ d=(0,1) := by
  cases t with
  | zero => simp [run,initial,oneSide] at live
  | succ t =>
    have inc:=(maximalHeading (allTips _ _ _ _ _ live).2 (oldEnd live).2 high).2
    by_cases ev : t%2=0
    · have od : (t+1)%2≠0 := by omega
      rw [if_neg od]
      simp only [slantSteps,if_pos ev,Finset.mem_singleton] at inc
      have x:=congrArg Prod.fst inc; have y:=congrArg Prod.snd inc
      change p.1-u.1=1 at x;change p.2-u.2=1 at y
      simpa [branchDirs,x,y] using turn
    · have od : (t+1)%2=0 := by omega
      rw [if_pos od]
      simp only [slantSteps,if_neg ev,Finset.mem_insert,Finset.mem_singleton] at inc
      rcases inc with e|e <;> obtain ⟨x,y⟩:=Prod.mk.inj (show (p.1-u.1,p.2-u.2)=_ from e)
      all_goals simp [branchDirs,x,y] at turn; tauto

private theorem SlantSocketsFacts.rimParam (s : Seed) {h t : ℕ} {c : ℤ} {p u : Point}
    (range : c≤3*(h:ℤ)) (wall : obVertex s.H p)
    (live : (slantPlace s p,u)∈(run (oneSide h c) (2*(s.r+1)+t)).live) :
    (slantPlace s p).1+(slantPlace s p).2=level (2*(s.r+1)+t) ∧
      p.1+p.2=s.H+(t:ℤ)+((t:ℤ)+1)/2 := by
  obtain ⟨n,L,occupied⟩:=slantVertexBorn s range (liveInsideCap live) wall
  have tm:=slantWallClock L occupied live
  rw [←tm] at L
  exact ⟨L,by dsimp [slantPlace,level,Seed.r] at L; omega⟩

set_option maxHeartbeats 900000 in
theorem slantSocket (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (range : c≤3*(h:ℤ)) (wide : 2 ≤ s.H) (wall : obVertex s.H p)
    (live : (slantPlace s p,u)∈(run (oneSide h c) (2*(s.r+1)+t)).live)
    (branch : (q.1-p.1,q.2-p.2)∈branchDirs ((slantPlace s p).1-u.1,(slantPlace s p).2-u.2))
    (atQ : obInside s.H q ∨ obTangent s.H p q ∨ obTangent s.H q p) :
    (p,q)∈obJets s.H (t+1) := by
  obtain ⟨x,y⟩:=p; obtain ⟨X,Y⟩:=q
  have ⟨high,param⟩:=rimParam s range wall live
  have form:=choices live high branch
  have parity : (2*(s.r+1)+t)%2=t%2 := by omega
  rw [parity] at form
  dsimp only [Prod.fst,Prod.snd] at form param branch
  by_cases rear : x+y=s.H
  · have tz : t=0 := by omega
    subst t; rw [Nat.add_zero] at live
    have base : 0≤x ∧ 0≤y ∧ x+y=s.H := by
      dsimp [obVertex,obRim,Prod.swap] at wall; omega
    have corner : x=0 ∨ y=0 := by
      by_contra! both
      have parents:=slantRearOrigin s range base live
      have impossible:=congrArg Prod.fst ((parents.1 (by omega)).symm.trans (parents.2 (by omega)))
      dsimp [slantPlace] at impossible;omega
    have arc : X+Y=s.H ∧ 0≤X ∧ 0≤Y := by
      dsimp [obInside,obTangent] at atQ; simp only [Nat.zero_mod,if_true,Prod.mk.injEq] at form; omega
    have nope:=slantRearOut s range base arc.1 live branch; omega
  · have rims : (0≤x ∧ x≤2*s.H ∧ y=s.H+(x+1)/2 ∧ x=t) ∨
        (0≤y ∧ y≤2*s.H ∧ x=s.H+(y+1)/2 ∧ y=t) := by
      dsimp [obVertex,obRim,Prod.swap] at wall;omega
    by_cases even : t%2=0
    · rw [if_pos even] at form
      simp only [Prod.mk.injEq] at form
      have sched : 3≤t+1 ∧ t+1≤2*s.H ∧ (t+1)%2=1 := by
        dsimp [obInside,obTangent] at atQ;omega
      simp only [obJets,if_pos sched,Nat.add_sub_cancel,obLip,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Prod.swap]
      dsimp [obInside,obTangent] at atQ;omega
    · rw [if_neg even] at form; simp only [Prod.mk.injEq] at form
      dsimp [obInside,obTangent] at atQ;omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantEnterFacts
end SlantEnterFacts
open SlantEnterFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

private theorem SlantEnterFacts.addJet {s : Seed} {c : ℤ} {t : ℕ} {p q : Point}
    (sched : (p,q)∈obJets s.H t) (cap : (slantPlace s p).1+(slantPlace s p).2<c) :
    mkEdge (slantPlace s p) (slantPlace s q)∈((slantFrame s).script (slantChild s c)).jetsAt t := by
  have im : mkEdge p q∈(slantChild s c).jetsAt t :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨sched,decide_eq_true cap⟩,rfl⟩
  change _∈((slantChild s c).jetsAt t).image (slantFrame s).edge
  simpa only [Frame.edge_mk,slantAt] using Finset.mem_image_of_mem (slantFrame s).edge im

private theorem SlantEnterFacts.turnEntry (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (range : c≤3*(h:ℤ)) (big : 2 ≤ s.H)
    (w : slantWatched s c (mkEdge (slantPlace s p) (slantPlace s q)))
    (hit : mkEdge (slantPlace s p) (slantPlace s q)∈accepted (oneSide h c) (2*(s.r+1)+t+1) (run (oneSide h c) (2*(s.r+1)+t)))
    (live : (slantPlace s p,u)∈(run (oneSide h c) (2*(s.r+1)+t)).live)
    (turn : slantPlace s q-slantPlace s p∈branchDirs ((slantPlace s p).1-u.1,(slantPlace s p).2-u.2)) :
    mkEdge (slantPlace s p) (slantPlace s q)∈((slantFrame s).script (slantChild s c)).jetsAt (t+1) ∨
    fromInside (slantInterior s c) (run (oneSide h c) (2*(s.r+1)+t)) (mkEdge (slantPlace s p) (slantPlace s q)) := by
  have hd:=nextDirection (allTips _ _ _ _ _ live).2 turn
  have near : Adjacent (slantPlace s p) (slantPlace s q) := by
    change heading _ ((slantPlace s q).1-(slantPlace s p).1) ((slantPlace s q).2-(slantPlace s p).2) at hd
    unfold heading at hd;unfold Adjacent;split at hd <;> omega
  have lnear : Adjacent p q := by dsimp [slantPlace,Adjacent] at near ⊢;omega
  have cap:=liveInsideCap live
  by_cases inn : obInside s.H p
  · right
    refine ⟨slantPlace s p,u,slantInsideAt.mpr ⟨inn,cap⟩,live,?_⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,by
      change mkEdge _ (slantPlace s p+(slantPlace s q-slantPlace s p))=_
      congr 1;abel⟩
  · left;apply addJet _ cap
    have rest:=(slantSeenShape big lnear w).resolve_left inn
    have wall : obVertex s.H p := by
      rcases rest with qi|tang|tang
      · have bd:=slantWatchRange near w
        exact (slantEntryClosed s range qi lnear bd.1 bd.2 hit).resolve_left inn
      all_goals dsimp [obTangent,obVertex,obRim,Prod.swap] at tang ⊢;omega
    apply slantSocket s range big wall live _ rest
    have diff : slantPlace s q-slantPlace s p=(q.1-p.1,q.2-p.2) := by
      apply Prod.ext <;> dsimp [slantPlace] <;> ring
    rwa [diff] at turn

theorem slantEnter (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (range : c≤3*(h:ℤ)) (big : 2 ≤ s.H) (w : slantWatched s c e)
    (hit : e∈accepted (oneSide h c) (2*(s.r+1)+t+1) (run (oneSide h c) (2*(s.r+1)+t))) :
    e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1) ∨
    fromInside (slantInterior s c) (run (oneSide h c) (2*(s.r+1)+t)) e := by
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).1
  let g:=slantFrame s
  rcases Finset.mem_union.mp raw with branches|jet
  · obtain ⟨⟨a,u⟩,live,br⟩:=Finset.mem_biUnion.mp branches
    obtain ⟨d,turn,eq⟩:=Finset.mem_image.mp br
    let p:=g.inverse a; let q:=g.inverse (a+d)
    have pa : slantPlace s p=a := g.point_inverse _
    have qb : slantPlace s q=a+d := g.point_inverse _
    have er : mkEdge (slantPlace s p) (slantPlace s q)=e := by rw [pa,qb];exact eq
    rw [←er] at w hit ⊢
    apply turnEntry s range big w hit (by rwa [pa])
    rw [pa,qb,show a+d-a=d by abel];exact List.mem_toFinset.mp turn
  · change e∈oneJet h (2*(s.r+1)+t+1) c at jet
    let p:=g.inverse e.1;let q:=g.inverse e.2
    have pa : slantPlace s p=e.1 := g.point_inverse _
    have qb : slantPlace s q=e.2 := g.point_inverse _
    have eq : mkEdge (slantPlace s p) (slantPlace s q)=e := by rw [pa,qb,w.1]
    have near : Adjacent p q := by
      have hd:=(currentEdges (allTips h c _) hit).2.2
      rw [←pa,←qb] at hd
      dsimp [heading,Adjacent,slantPlace] at hd ⊢;split at hd <;>omega
    have seen:=slantSeenShape big near (eq.symm ▸ w)
    have both:=bothVertices (eq.symm ▸ jet)
    rcases seen with ip|iq|tg|tg
    · exact False.elim (slantNoJet ip both.1)
    · exact False.elim (slantNoJet iq both.2)
    all_goals
      have vertical : e.1.1=e.2.1 := by
        unfold oneJet at jet;split at jet
        · have eqj:=Finset.mem_singleton.mp jet
          rw [eqj];generalize (↑(2*(s.r+1)+t+1):ℤ)=z
          rcases mk_cases (z-1,z/2-1) (z-1,z/2) with ord|ord <;> rw [ord]
        · simp at jet
      rw [←pa,←qb] at vertical
      dsimp [slantPlace,obTangent] at vertical tg;omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantCrossFacts
end SlantCrossFacts
open SlantCrossFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

private theorem SlantCrossFacts.obWallShape {h : ℕ} {e : Edge} (wall : e∈(oblique h).walls) (dg : isDiag e=true) :
    ∃a b,mkEdge a b=e ∧ obDiagonal h a b := by
  rcases Finset.mem_union.mp wall with back|roof
  · obtain ⟨i,_,w⟩:=Finset.mem_biUnion.mp back
    simp only [Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with rfl|rfl <;> simp [diag_mk] at dg
  · obtain ⟨i,ix,w⟩:=Finset.mem_biUnion.mp roof
    have bound:=Finset.mem_range.mp ix
    simp only [Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with rfl|rfl
    · refine ⟨_,_,rfl,Or.inl ?_⟩; simp [diag_mk,obLip] at dg
      dsimp [roofDiagonal,obLip];omega
    · refine ⟨_,_,rfl,Or.inr ?_⟩; simp [diag_mk,obLip] at dg
      dsimp [roofDiagonal,obLip,Prod.swap];omega

theorem slantNoWallCross (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (range : c≤3*(h:ℤ)) (watch : slantWatched s c e)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) (dia : isDiag e=true) :
    oppDiag e∉((slantFrame s).script (slantChild s c)).walls := by
  intro hit
  obtain ⟨f,hf,img⟩:=Finset.mem_image.mp hit
  have dg : isDiag f=true := by rw [←(slantFrame s).edge_diag f,img]; exact opposite_is_diagonal dia
  obtain ⟨a,b,loc,se⟩:=obWallShape hf dg
  rw [←loc,Frame.edge_mk,slantAt,slantAt] at img
  let P:=slantPlace s a;let Q:=slantPlace s b
  have oriented : P.1<Q.1 ∧ P.2<Q.2 := by
    dsimp [P,Q,slantPlace];rcases se with s0|s0 <;>dsimp [roofDiagonal,Prod.swap] at s0 <;> omega
  have corners : mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)=oppDiag e := rfl
  have near : Adjacent e.1 e.2 := by
    have u:=(currentEdges (allTips h c t) add).2.2
    unfold heading at u; unfold Adjacent; split at u <;> omega
  have box:=slantWatchRange near (show slantWatched s c (mkEdge e.1 e.2) from watch.1.symm ▸ watch)
  have cut : P.1+P.2<c := by
    rcases in_mk_edge (img.trans corners.symm) with ⟨u,v⟩|⟨u,v⟩
    all_goals change P=_ at u; change Q=_ at v; rw [u,v] at oriented;rw [u]; dsimp at oriented ⊢;omega
  obtain ⟨n,wall⟩:=slantDiagonalBorn s se range cut
  rw [img] at wall
  have good : mkEdge e.1 e.2∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by rwa [watch.1]
  exact Oblique.noFuture (k:=n) good (by rwa [watch.1]) (by rwa [watch.1])

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

theorem slantCopiedFits (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (t : ℕ) (stop : 2*(s.r+1)+t≤2*h) :
    Fits (slantInterior s c) (slantWatched s c)
      (run (oneSide h c) (2*(s.r+1)+t)) (run ((slantFrame s).script (slantChild s c)) t) := by
  apply runFitsUntil _ _ (2*(s.r+1)) t (slantInitial s h c big) _ t (by omega)
  intro q before
  have bound : 2*(s.r+1)+q≤2*h := by omega
  constructor
  · intro p _
    change insideCap c p=slantMask s c ((slantFrame s).inverse p)
    unfold slantMask;rw [show slantPlace s ((slantFrame s).inverse p)=p from (slantFrame s).point_inverse p]
  · intro e _;rfl
  · exact fun w dg=>watchShadow w dg
  · exact wallsRemain _ _
  · intro e w a dg;exact slantNoWallCross s range w a dg
  · intro e _ free;rwa [accepted_eq_free]
  · intro e _ jet;exact slantEmit s bound jet
  · intro e w hit;exact slantEnter s range big w hit
  · exact fun _ raw=>slantLocalize raw
  · exact fun i absent a inc=>slantParentWatch big i absent a inc
  · exact fun i absent a inc=>slantLocalWatch big i absent a inc

theorem slantCopiedTip (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (t : ℕ) (stop : 2*(s.r+1)+t≤2*h) (p u : Point)
    (inside : obInside s.H p) (mask : slantMask s c p=true) :
    ((slantPlace s p,slantPlace s u)∈(run (oneSide h c) (2*(s.r+1)+t)).live) ↔
    (p,u)∈(run (slantChild s c) t).live :=
  ((slantCopiedFits s range big t stop).tips
    (slantInsideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (slantPlacedTips s c t p u)

theorem slantCopiedWitness (s : Seed) {h T : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (stop : T≤2*h) {p U : Point} (inside : obInside s.H p)
    (live : (slantPlace s p,U)∈(run (oneSide h c) T).live) :
    2*(s.r+1)<T ∧ ∃u,slantPlace s u=U ∧ (p,u)∈(run (slantChild s c) (T-2*(s.r+1))).live := by
  have cut:=liveInsideCap live
  have bound:=(allTips h c T _ _ live).1.2.2
  have past : 2*(s.r+1)<T := by dsimp [slantPlace,obInside,Seed.r] at bound inside ⊢;omega
  let u:=(slantFrame s).inverse U
  have place : slantPlace s u=U := (slantFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (slantCopiedTip s range big _ (by omega) p u inside (decide_eq_true cut)).mp
  rwa [place,show 2*(s.r+1)+(T-2*(s.r+1))=T by omega]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- Two scripts can differ on the birth predicate away from a region
containing every living record at every clock of both executions. -/
theorem maskRunEq (a b : Script) (I : Point→Prop)
    (init : initial a=initial b) (jets : ∀ n,a.jetsAt n=b.jetsAt n)
    (edges : a.allowsEdge=b.allowsEdge) (allow : ∀p,I p → a.allowed p=b.allowed p)
    (ac : ∀t p u,(p,u)∈(run a t).live → I p) (bc : ∀t p u,(p,u)∈(run b t).live → I p)
    (t : ℕ) : run a t=run b t := by
  induction t with
  | zero=>exact init
  | succ t ih=>
    have batch : accepted a (t+1) (run a t)=accepted b (t+1) (run b t) := by
      rw [ih];unfold accepted free offers;rw [jets,edges]
    have hist : (run a (t+1)).edges=(run b (t+1)).edges := by
      change (run a t).edges∪_= (run b t).edges∪_; rw [batch,ih]
    have records : (run a (t+1)).live=(run b (t+1)).live := by
      ext e;obtain ⟨p,u⟩:=e
      by_cases inp : I p
      · change (p,u)∈arrivals a (run a t).edges _ ↔ (p,u)∈arrivals b (run b t).edges _
        rw [memArrivals,memArrivals,allow p inp,batch,ih]
      · exact iff_of_false (fun h=>inp (ac _ _ _ h)) (fun h=>inp (bc _ _ _ h))
    rcases ha : run a (t+1) with ⟨s,l⟩;rcases hb : run b (t+1) with ⟨v,w⟩
    rw [ha,hb] at hist records
    cases hist; cases records;rfl

theorem agreeingAxialMasks {h : ℕ} (hp : 0<h) (M N : Point→Bool)
    (site : ∀p,sideInside (2*h) p → M p=N p)
    (inlet : ∀ t r,r∈axialJets h t → M r.1=N r.1) (t : ℕ) :
    run (withCuts (axial h).walls (axialJets h) M) t =
      run (withCuts (axial h).walls (axialJets h) N) t := by
  apply maskRunEq (withCuts (axial h).walls (axialJets h) M) (withCuts (axial h).walls (axialJets h) N) (sideInside (2*h)) rfl _ rfl site _ _ t
  · intro n;unfold withCuts;dsimp only;congr 1
    ext r;simp only [Finset.mem_filter]
    by_cases yes : r∈axialJets h n
    · rw [inlet n r yes]
    · simp [yes]
  · exact fun t p u m=>(Oblique.capturedAxial h hp M t p u m).1
  · exact fun t p u m=>(Oblique.capturedAxial h hp N t p u m).1

theorem initialAxialJets {h t : ℕ} {r : Point×Point} (m : r∈axialJets h t) :
    0≤r.1.1 ∧ r.1.1≤2*h ∧ 0≤r.1.2 ∧ r.1.2≤2*h := by
  unfold axialJets at m;split at m
  · simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> dsimp <;>omega
  · simp at m

def northEarly (s : Seed) : Point→Bool := fun p=>decide (1<(northPlace s p).1)

theorem northUncutSum (s : Seed) {D : ℕ} (age : s.r≤D) (p : Point)
    (small : p.1≤2*s.H ∧ p.2≤2*s.H) :
    (northPlace s p).1+(northPlace s p).2<6*(D:ℤ) := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  dsimp [northPlace,Seed.r,Seed.y] at age ⊢; omega

theorem northLoose (s : Seed) {D : ℕ} (age : s.r≤D) (t : ℕ) :
    run (northChild s (6*(D:ℤ))) t =
      run (withCuts (axial s.H).walls (axialJets s.H) (northEarly s)) t := by
  apply agreeingAxialMasks (by dsimp [Seed.H];positivity)
  · intro p inner
    have bd : p.1≤2*s.H ∧ p.2≤2*s.H := by dsimp [sideInside] at inner;omega
    simp [northMask,northEarly,northUncutSum s age p bd]
  · intro n r nr
    have ⟨_,a,_,b⟩:=initialAxialJets nr
    simp [northMask,northEarly,northUncutSum s age _ ⟨a,b⟩]

end ToothpickGrowth.Room.Frozen.AxialChamber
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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def northCut (s : Seed) (c : ℤ) := c-3*(s.U:ℤ)-s.V-s.H+3

theorem northGate (s : Seed) (c : ℤ) (p : Point) :
    northMask s c p=true ↔ (s.H:ℤ)+s.V-s.U<p.2 ∧ p.1+p.2<northCut s c := by
  simp [northMask,northPlace,Seed.r,Seed.y,northCut];omega
theorem slantIsCut (s : Seed) (c : ℤ) :
    slantChild s c=obliqueCut s.H (obRear s.H) (slantCut s c) := slantChildLimited s c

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

def upperAxial (h : ℕ) :=
  withCuts (axial h).walls (axialJets h) (fun p=>decide ((h:ℤ)<p.2))

theorem upperToLower (h t : ℕ) :
    RelLive h (run (upperAxial h) t).live (run (half h (axial h)) t).live := by
  apply (crossRun h (upperAxial h) (half h (axial h)) (standardSym h (rearSym h)).walls _ (by intro p u;simp [upperAxial,half,axial,withCuts]) _ (by intro e;rfl) t).2
  · intro n e
    have lo:=halfJets h n (axialRear h)
    change (half h (axial h)).jetsAt n=lowJets h n at lo
    rw [lo]
    unfold lowJets
    change refl (h:ℤ) e∈unoriented ((axialJets h n).filter _) ↔ _
    unfold axialJets;split
    · rename_i gate
      let a : Point:=((n:ℤ)-1,(n:ℤ)/2-1)
      let b : Point:=((n:ℤ)-1,(n:ℤ)/2)
      let A : Point:=point h a
      let B : Point:=point h b
      have jet : ({((((n:ℤ)-1,(n:ℤ)/2-1),((n:ℤ)-1,(n:ℤ)/2-1+1))),
          ((((n:ℤ)-1,2*(h:ℤ)-((n:ℤ)/2-1)),((n:ℤ)-1,2*(h:ℤ)-((n:ℤ)/2-1)-1)))} : Finset (Point×Point)) =
          ({(a,b),(A,B)}:Finset (Point×Point)) := by
        have left : (n:ℤ)/2-1+1=(n:ℤ)/2 := by omega
        have right : 2*(h:ℤ)-((n:ℤ)/2-1)-1=2*(h:ℤ)-(n:ℤ)/2 := by omega
        simp only [a,b,A,B,point,left,right]
      have visA : h<A.2 := by dsimp [A,a,point];omega
      have visa : ¬((h:ℤ)<a.2) := by dsimp [a]; omega
      have ee : mkEdge A B=refl h (lowEdge n) := (reflMk h a b).symm
      rw [jet]
      have sel : ({(a,b),(A,B)} : Finset (Point×Point)).filter (fun r=>decide ((h:ℤ)<r.1.2))={(A,B)} := by
        ext r
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,decide_eq_true_eq]
        constructor
        · rintro ⟨rfl|rfl,ok⟩;exact False.elim (visa ok);rfl
        · rintro rfl;exact ⟨Or.inr rfl,visA⟩
      rw [sel]
      simp only [unoriented,Finset.image_singleton,Finset.mem_singleton,ee,reflInj]
    · simp [unoriented]
  · intro p;change decide ((h:ℤ)<(point h p).2)= (true && decide (p.2<(h:ℤ)))
    rw [Bool.true_and];apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];dsimp [point];omega

theorem upperLivesInFull {h t : ℕ} {p u : Point} (live : (p,u)∈(run (upperAxial h) t).live) :
    (p,u)∈(run (axial h) t).live := by
  have lower:=(upperToLower h t (point h p) (point h u)).mp (by simpa using live)
  have full:=((standardFits h t (rearSym h)).live _ _).mp lower
  exact ((runSym (standardSym h (rearSym h)) t).2 p u).mp full.2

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

/-- Exact equality can occur at the leading block of the maximal width
only. Every earlier ordinary hole may use the smaller-size hypothesis. -/
theorem centralOnly {j k U V : ℕ} (gridU : 2*2^j∣U) (gridV : 2*2^j∣V)
    (equality : U+V+2^j=2^k) : j=k ∧ U=0 ∧ V=0 := by
  have le : j≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show (2:ℕ)^j≤2^k by omega)
  by_cases strict : j<k
  · have d : 2*2^j∣2^k := by rw [←pow_succ']; exact pow_dvd_pow _ (by omega)
    have hpos : 0<(2:ℕ)^j := by positivity
    have split : 2*2^j∣2^j := (Nat.dvd_add_right (dvd_add gridU gridV)).mp (equality ▸ d)
    have bound := Nat.le_of_dvd hpos split; omega
  · have same : j=k := by omega
    subst k; exact ⟨rfl,by omega,by omega⟩

/-- All the northeast oblique holes, and all the V-room's north holes,
have origin tick 2(U+V+h)+2. Those born strictly before the full-room
midpoint check close by that check. -/
theorem ordinaryCloses {j k U V : ℕ} (g : 2*2^j∣U) (f : 2*2^j∣V)
    (openBefore : 2*(U+V+2^j)+2<2*2^k+2) :
    2*(U+V+2^j)+2+2*2^j≤2*2^k+2 ∧ j<k := by
  have before : U+V+2^j<2^k := by omega
  have cap := dyadicGap g f before
  exact ⟨by omega,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show (2:ℕ)^j<2^k by omega)⟩

/-- In the straight north gasket the origin is four ticks earlier.
If the first local jet would land at the midpoint check rather than
before it, the hole is unique and central, of half-width 2^k. -/
theorem straightNorth {j k U V : ℕ} (g : 2*2^j∣U) (f : 2*2^j∣V)
    (first : 2*(U+V+2^j)-2+4≤2*2^k+2) :
    (2*(U+V+2^j)-2+2*2^j≤2*2^k-2 ∧ j<k) ∨ (j=k ∧ U=0 ∧ V=0) := by
  have hpos : 0<(2:ℕ)^j := by positivity
  by_cases strict : U+V+2^j<2^k
  · have cap := dyadicGap g f strict
    exact Or.inl ⟨by omega,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show (2:ℕ)^j<2^k by omega)⟩
  · exact Or.inr (centralOnly g f (by omega))
end ToothpickGrowth.Room.Frozen.AxialMidpoint
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem emptyPriorFirst (H : ℕ) (M : Point→Bool) (t : ℕ) (early : t<4) :
    run (withCuts (axial H).walls (axialJets H) M) t=initial (withCuts (axial H).walls (axialJets H) M) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [run,ih (by omega)]
    have jet : axialJets H (t+1)=∅ := by simp [axialJets,show ¬4≤t+1 by omega]
    simp [advance,accepted,free,offers,arrivals,initial,withCuts,unoriented,jet,vertices]

theorem firstPositiveAge {H t : ℕ} {M : Point→Bool} {p u : Point}
    (live : (p,u)∈(run (withCuts (axial H).walls (axialJets H) M) t).live) : 4≤t := by
  by_contra! lt
  rw [emptyPriorFirst H M t lt] at live
  simp [initial,withCuts] at live

/-- At the first possible local installation time each admissible record
must have come directly from one of the canonical mouth inputs. -/
theorem firstPair {H : ℕ} {M : Point→Bool} {p u : Point} (wide : 2≤H)
    (live : (p,u)∈(run (withCuts (axial H).walls (axialJets H) M) 4).live) :
    (u=(3,1) ∧ p=(3,2)) ∨ (u=(3,2*(H:ℤ)-1) ∧ p=(3,2*(H:ℤ)-2)) := by
  let a:=withCuts (axial H).walls (axialJets H) M
  change (p,u)∈arrivals a (run a 3).edges (accepted a 4 (run a 3)) at live
  rw [emptyPriorFirst H M 3 (by decide)] at live
  obtain ⟨empty,_,_,nbr⟩:=memArrivals.mp live
  obtain ⟨ed,acc,ep⟩:=(neighbor_iff _ _ _).mp nbr
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp acc).1).1
  rcases Finset.mem_union.mp raw with fromTip|jet
  · simpa [a,initial,withCuts] using fromTip
  · obtain ⟨⟨b,v⟩,filtered,eq⟩:=Finset.mem_image.mp jet
    have body:=(Finset.mem_filter.mp filtered).1
    change (b,v)∈axialJets H 4 at body
    have gate : 4≤4 ∧ 4≤2*H ∧ 4%2=0 := by omega
    unfold axialJets at body;rw [if_pos gate] at body
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at body
    have old {b v : Point} (jet' : (b,v)∈axialJets H 4) : b∈vertices (initial a).edges := by
      apply sideStaticSite (by omega)
      unfold axialJets at jet';rw [if_pos gate] at jet'
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet'
      rcases jet' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [sideVertex] <;> omega
    have prev : b∈vertices (initial a).edges := old (Finset.mem_filter.mp filtered).1
    change mkEdge b v=ed at eq
    rw [←eq] at ep
    have ordered : u=b ∧ p=v := by
      rcases mk_cases b v with z|z <;> rw [z] at ep <;> dsimp at ep
      all_goals rcases ep with ⟨l,r⟩|⟨l,r⟩ <;> first | exact ⟨r.symm,l.symm⟩ | exact ⟨l.symm,r.symm⟩ | exact False.elim (empty (l ▸ prev)) | exact False.elim (empty (r ▸ prev))
    rcases ordered with ⟨rfl,rfl⟩
    rcases body with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left;norm_num
    · right;norm_num;omega

theorem seedGridU (s : Seed) : 2*s.H∣s.U := by
  refine ⟨s.u,?_⟩;dsimp [Seed.H,Seed.U];rw [pow_succ];ring
theorem seedGridV (s : Seed) : 2*s.H∣s.V := by
  refine ⟨s.v,?_⟩;dsimp [Seed.H,Seed.V];rw [pow_succ];ring

theorem northMidSplit (s : Seed) {k : ℕ} (old : 2*s.r-2+4≤2*2^k+2) :
    (2*s.r-2+2*s.H≤2*2^k-2 ∧ s.h<k ∧ s.r≤2^k) ∨
    (s.h=k ∧ s.U=0 ∧ s.V=0) := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  rcases AxialMidpoint.straightNorth (seedGridU s) (seedGridV s) old with l|r
  · exact Or.inl ⟨l.1,l.2,by omega⟩
  · exact Or.inr r

theorem centralMidPair (s : Seed) {k : ℕ} {c : ℤ} {v u : Point} (big : 4≤(2:ℕ)^k)
    (center : s.h=k ∧ s.U=0 ∧ s.V=0) (right : 1<(northPlace s v).1)
    (live : (v,u)∈(run (northChild s c) 4).live) :
    northPlace s v=((2:ℤ)^k-1,2*(2:ℤ)^k-1) ∧ northPlace s u=((2:ℤ)^k,2*(2:ℤ)^k-1) := by
  have width : s.H=2^k := by dsimp [Seed.H];rw [center.1]
  have widthi : (s.H:ℤ)=(2:ℤ)^k := by exact_mod_cast width
  have hp : (4:ℤ)≤(s.H:ℤ) := by exact_mod_cast (show 4 ≤ s.H by omega)
  have U:=center.2.1;have V:=center.2.2
  rcases firstPair (by omega) live with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · dsimp [northPlace,Seed.r,Seed.y] at right;omega
  · constructor <;> apply Prod.ext <;> dsimp [northPlace,Seed.r,Seed.y] <;> omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace MidpointMasksFacts
end MidpointMasksFacts
open MidpointMasksFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

private theorem MidpointMasksFacts.gridSteps {w U V : ℕ} (hp : 0<w) (gu : 2*w∣U) (gv : 2*w∣V) :
    V+2*w≤U ∨ U=V ∨ U+2*w≤V := by
  obtain ⟨a,rfl⟩:=gu;obtain ⟨b,rfl⟩:=gv
  rcases lt_trichotomy b a with l|l|l
  · left;have h:=Nat.mul_le_mul_left (2*w) (show b+1≤a by omega);rw [Nat.mul_add,Nat.mul_one] at h;exact h
  · subst a; exact Or.inr (Or.inl rfl)
  · right;right;have h:=Nat.mul_le_mul_left (2*w) (show a+1≤b by omega);rw [Nat.mul_add,Nat.mul_one] at h;exact h

private theorem MidpointMasksFacts.fullAxial (h : ℕ) : withCuts (axial h).walls (axialJets h) (fun _=>true)=axial h := by
  simp [withCuts,axial]

theorem northMidIntoFull (s : Seed) {D t : ℕ} (age : s.r≤D) {p u : Point}
    (live : (p,u)∈(run (northChild s (6*(D:ℤ))) t).live) :
    (p,u)∈(run (axial s.H) t).live := by
  rw [northLoose s age t] at live
  let A:=northEarly s
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have cap:=Oblique.capturedAxial s.H hp A t p u live
  rcases gridSteps hp (seedGridU s) (seedGridV s) with east|same|west
  · have test (q : Point) (pos : 0≤q.2) : A q=true := by
      change decide (1<(northPlace s q).1)=true
      apply decide_eq_true
      change 1<1+((s.U:ℤ)-s.V-s.H)+q.2
      omega
    have eq:=agreeingAxialMasks hp A (fun _=>true) (fun q qi=>test q (by dsimp [sideInside] at qi;omega))
      (fun n r src=>test r.1 (initialAxialJets src).2.2.1) t
    rw [fullAxial] at eq
    rwa [←eq]
  · have masks : A=(fun q=>decide ((s.H:ℤ)<q.2)) := by
      funext q;apply Bool.eq_iff_iff.mpr
      simp [A,northEarly,northPlace,Seed.y,same];omega
    change (p,u)∈(run (withCuts (axial s.H).walls (axialJets s.H) A) t).live at live
    rw [masks] at live
    exact Horizontal.upperLivesInFull live
  · have m:=cap.2.1;have v:=cap.1
    change decide (1<(northPlace s p).1)=true at m
    have inner:=of_decide_eq_true m
    dsimp [sideInside] at v;dsimp [northPlace,Seed.y] at inner;omega

theorem slantMidIntoFull (s : Seed) {D t : ℕ} (room : s.r+s.H≤D) {p u : Point}
    (live : (p,u)∈(run (slantChild s (6*(D:ℤ))) t).live) : (p,u)∈(run (oblique s.H) t).live := by
  let A:=slantChild s (6*(D:ℤ))
  let B:=oblique s.H
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have fits (q : Point) (xy : q.1≤2*s.H ∧ q.2≤2*s.H) : (slantPlace s q).1+(slantPlace s q).2<6*(D:ℤ) := by
    dsimp [slantPlace,Seed.r] at room ⊢;omega
  have eq : run A t=run B t := by
    apply maskRunEq A B (obInside s.H) rfl _ rfl _ _ _ t
    · intro n
      change unoriented ((obJets s.H n).filter _)=unoriented (obJets s.H n)
      congr 1
      apply Finset.filter_true_of_mem
      intro r yes
      change decide ((slantPlace s r.1).1+(slantPlace s r.1).2<6*(D:ℤ))=true
      apply decide_eq_true;apply fits
      unfold obJets at yes
      split at yes
      · simp only [Finset.mem_insert,Finset.mem_singleton] at yes
        rcases yes with rfl|rfl <;> dsimp [obLip] <;>omega
      · simp at yes
    · intro q i;change decide (_<_)=true
      apply decide_eq_true;apply fits;dsimp [obInside] at i;omega
    · intro n p u hot
      change (p,u)∈(run (slantChild s _) n).live at hot
      rw [slantChildLimited] at hot
      exact Oblique.nativeEnclosure hp _ n p u hot
    · intro n p u hot
      change (p,u)∈(run (oblique s.H) n).live at hot
      rw [←Oblique.noLimit] at hot
      exact Oblique.nativeEnclosure hp _ n p u hot
  rwa [←eq]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
/-- A loose northern cut no longer excludes any actual source or interior
point. The remaining strict half-mask, when present, embeds into the
ordinary symmetric axial room with the incoming direction preserved. -/
theorem fullNorth (s : Seed) {c : ℤ} (large : 3*(s.H:ℤ)<northCut s c) {t : ℕ} {p u : Point}
    (hot : (p,u)∈(run (northChild s c) t).live) : (p,u)∈(run (axial s.H) t).live := by
  have eq : run (northChild s c) t=run (withCuts (axial s.H).walls (axialJets s.H) (northEarly s)) t := by
    apply agreeingAxialMasks (by dsimp [Seed.H];positivity)
    · intro q inside
      apply Bool.eq_iff_iff.mpr;rw [northGate]
      simp only [northEarly,decide_eq_true_eq]; dsimp [northPlace,Seed.y,sideInside] at inside ⊢;omega
    · intro t r jet
      apply Bool.eq_iff_iff.mpr;rw [northGate]
      simp only [northEarly,decide_eq_true_eq];dsimp [northPlace,Seed.y]
      unfold axialJets at jet;split at jet
      · simp only [Finset.mem_insert,Finset.mem_singleton] at jet
        rcases jet with rfl|rfl <;> dsimp <;>omega
      · simp at jet
  apply northMidIntoFull s (D:=s.r) (by omega)
  rwa [northLoose s (D:=s.r) (Nat.le_refl _) t,←eq]
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem obJetBounds {h t : ℕ} {p q : Point} (yes : (p,q)∈obJets h t) :
    (h:ℤ)+3≤p.1+p.2 ∧ p.1+p.2<4*(h:ℤ) := by
  unfold obJets at yes; split at yes
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at yes
    rcases yes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip] <;>omega
  · simp at yes
set_option maxHeartbeats 900000 in
theorem fullSlantCut (h : ℕ) (hp : 0<h) {c : ℤ} (large : 4*(h:ℤ)≤c) (t : ℕ) :
    run (obliqueCut h (obRear h) c) t=run (oblique h) t := by
  apply maskRunEq (obliqueCut h (obRear h) c) (oblique h) (obInside h) rfl _ rfl _ _ _ t
  · intro n
    change unoriented ((obJets h n).filter _)=unoriented (obJets h n)
    congr 1;apply Finset.filter_true_of_mem
    rintro ⟨p,q⟩ j;change decide (p.1+p.2<c)=true;apply decide_eq_true;have l:=obJetBounds j;omega
  · intro p z;change decide (p.1+p.2<c)=true
    apply decide_eq_true;dsimp [obInside] at z;omega
  · intro n p u m;change (p,u)∈(run (Oblique.limited h (obRear h) (fun n=>decide (n<c))) n).live at m
    exact Oblique.nativeEnclosure hp _ n p u m
  · intro n p u m;rw [←Oblique.noLimit] at m;exact Oblique.nativeEnclosure hp _ n p u m
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- Only one directed occupant of the appropriate one-nozzle room is required for each
strictly delayed native tip. No seed selection or extraction of a native chamber is needed. -/
def NativeTransfer : Prop :=
  ∀ j : ℕ, 2≤j → ∀ p : Point, let H:=2^j; let n:=2^(j+1)-1
    Oct p → p∈tips n → p.1<(n:ℤ) → p.1+p.2<height n →
    if 2*p.2≤p.1 then
      ∃u,((p.2+1,p.1-3),u)∈(run (oneSide (8*H) (24*(H:ℤ))) (2*H-2)).live
    else
      ∃u,((p.1+3,p.2+1),u)∈(run (oneSide (8*H) (24*(H:ℤ))) (2*H+2)).live
end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem dyadicBit {k : ℕ} {x : ℤ} (on : pascal (2^k) x≠0) :
    x=(2:ℤ)^k ∨ x= -(2:ℤ)^k := by
  have eq:=power_step pascal (fun _ _=>rfl) k 0 x
  rw [Nat.zero_add] at eq
  change pascal (2^k) x=(if x-(2:ℤ)^k=0 then (1:ZMod 2) else 0)+
    (if x+(2:ℤ)^k=0 then 1 else 0) at eq
  by_contra! bad;rw [if_neg (by omega),if_neg (by omega),add_zero] at eq;exact on eq

theorem midSlantAbove (k : ℕ) {h : ℕ} {c : ℤ} {p u : Point} (sz : 2^k+1≤h)
    (live : (p,u)∈(run (oneSide h c) (2*2^k+2)).live)
    (front : p.1+p.2=level (2*2^k+2)) : 2*(2:ℤ)^k≤p.2 := by
  let R:ℕ:=2^k
  have re : (R:ℤ)=(2:ℤ)^k := by simp [R]
  have e : 2*2^k+2=2*(R+1) := by dsimp [R];omega
  rw [e] at live front
  obtain ⟨i,j,jp,T,atHe,on⟩:=slantAddress sz front live
  have sum : i+j=R := by dsimp [nodeClock] at T;omega
  change pascal (i+j) ((i:ℤ)-j)≠0 at on
  rw [sum] at on
  have lr:=dyadicBit on
  rw [←atHe];dsimp [pupil,slantNode];omega

theorem noNorthTipAtTwo (k : ℕ) {h : ℕ} {c : ℤ} {p u : Point} (sz : 2^k≤h)
    (large : 4≤(2:ℕ)^k) (base : 5<c)
    (x : p.1=2) (live : (p,u)∈(run (oneSide h c) (2*2^k+1)).live)
    (row : p.2=2*(2:ℤ)^k-1) : False := by
  let R:ℕ:=2^k;let n:=R-2
  have re : (R:ℤ)=(2:ℤ)^k := by simp [R]
  have age : n+2=R := by dsimp [n,R];omega
  have tm : 4+2*n+1=2*2^k+1 := by dsimp [n,R];omega
  have xc:=liveInsideCap live
  have cap : p.1+3+2*(n:ℤ)<c := by omega
  have value:=northOddSigned (h:=h) (by omega) base n (by omega) p.1 (by omega) cap
  rw [tm,show n+3=R+1 by omega] at value
  have whereAt : northSite (2*2^k+1) p.1=p := by apply Prod.ext <;> dsimp [northSite] <;> omega
  have present : northSite (2*2^k+1) p.1∈points (run (oneSide h c) (2*2^k+1)) :=
    whereAt.symm ▸ point_mem.mpr ⟨u,live⟩
  have first : pascal R 0=0 := by by_contra! on;have bad:=dyadicBit on;omega
  have second : pascal R 2=0 := by by_contra! on;have bad:=dyadicBit on;omega
  rw [northBit,if_pos present,x] at value
  change (1:ZMod 2)=pascal R 0+pascal R 2 at value
  rw [first,second,add_zero] at value;exact one_ne_zero value

theorem terminalParent {D h : ℕ} {c : ℤ} {p u : Point} (size : 4≤D) (below : p.2<2*(D:ℤ))
    (wall : Terminal h p u) (live : (p,u)∈(run (oneSide h c) (2*D+2)).live) :
    u.1=2 ∧ u.2=p.2 ∧ ∃v,(u,v)∈(run (oneSide h c) (2*D+1)).live := by
  obtain ⟨j,_,rfl,uX⟩:=wall
  have behind : (1:ℤ)+(2*(j:ℤ)+1)<level ((2*D+1)+1) := by dsimp [level] at *;omega
  obtain ⟨v,hot,_⟩:=parentOfDelayed (t:=2*D+1) live behind
  have dir:=(allTips h c (2*D+2) _ _ live).2
  rw [heading,if_pos (by omega)] at dir
  exact ⟨uX,by dsimp at dir ⊢;omega,v,hot⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Straight
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary
def westCensus (D : ℕ) : Prop :=
  ∀ p u, (p,u)∈(run (axial (2*D)) (2*D+2)).live → p.2<2*(D:ℤ) →
    p=((D:ℤ)-1,2*(D:ℤ)-1) ∧ u=((D:ℤ),2*(D:ℤ)-1)
end ToothpickGrowth.Room.Frozen.Horizontal.Straight
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace WestCensusFacts
end WestCensusFacts
open WestCensusFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

private theorem WestCensusFacts.noAxialLate {h t : ℕ} (done : (run (axial h) (2*h)).live=∅) (age : 2*h≤t) :
    (run (axial h) t).live=∅ := by
  apply noReturnOfNoJets done _ t age
  intro n late;simp [axial,axialJets,unoriented,show ¬n≤2*h by omega]

private theorem WestCensusFacts.noObliqueLate {h t : ℕ} (done : (run (oblique h) (2*h)).live=∅) (age : 2*h≤t) :
    (run (oblique h) t).live=∅ := by
  apply noReturnOfNoJets done _ t age
  intro n late;simp [oblique,obJets,unoriented,show ¬n≤2*h by omega]

private theorem WestCensusFacts.midNorthRecord (k K : ℕ) (big : 4≤(2:ℕ)^k) {T : ℕ} {p u : Point}
    (near : 2*2^k+1≤T ∧ T≤2*2^k+2) (right : 1<p.1)
    (smaller : ∀j<k, 2≤(2:ℕ)^j → (run (axial (2^j)) (2*2^j)).live=∅)
    (old : OldNorthPocket K p) (live : (p,u)∈(run (oneSide (2*2^k) (6*(2:ℤ)^k)) T).live) :
    T=2*2^k+2 ∧ p=((2:ℤ)^k-1,2*(2:ℤ)^k-1) ∧ u=((2:ℤ)^k,2*(2:ℤ)^k-1) := by
  let D:ℕ:=2^k
  have re : (D:ℤ)=(2:ℤ)^k := by simp [D]
  obtain ⟨s,age,large,_,v,vi,rfl⟩:=old
  have ⟨past,w,wh,record⟩:=northCopiedWitness s (by omega) (by omega) age large (by omega) vi right live
  have first:=firstPositiveAge record
  rcases northMidSplit s (k:=k) (by omega) with ⟨whenDone,short,early⟩|central
  · have full:=northMidIntoFull s early (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using record)
    have quiet:=noAxialLate (h:=s.H) (smaller s.h short large) (t:=T-(2*s.r-2)) (by omega)
    rw [quiet] at full;exact False.elim (Finset.notMem_empty _ full)
  · have birth : s.r=2^k := by simp [Seed.r,Seed.H,central.1,central.2.1,central.2.2]
    have tm : T=2*2^k+2 := by omega
    have localT : T-(2*s.r-2)=4 := by omega
    rw [localT] at record
    have pair:=centralMidPair s big central right record
    exact ⟨tm,pair.1,wh ▸ pair.2⟩

private theorem WestCensusFacts.noMidSlant (k K : ℕ) (big : 4≤(2:ℕ)^k) {p u : Point}
    (smaller : ∀j<k, 2≤(2:ℕ)^j → (run (oblique (2^j)) (2*2^j)).live=∅)
    (pocket : SlantPocket K p) (live : (p,u)∈(run (oneSide (2*2^k) (6*(2:ℤ)^k)) (2*2^k+2)).live) : False := by
  let D:ℕ:=2^k
  have re : (D:ℤ)=(2:ℤ)^k := by simp [D]
  obtain ⟨s,large,_,v,vi,rfl⟩:=pocket
  have range : 6*(2:ℤ)^k≤3*((2*2^k:ℕ):ℤ) := by push_cast;ring_nf;omega
  obtain ⟨past,w,_,record⟩:=slantCopiedWitness s range large (by omega) vi live
  obtain ⟨endT,short⟩:=AxialMidpoint.ordinaryCloses (seedGridU s) (seedGridV s) past
  have room : s.r+s.H≤2^k := by change 2*s.r+2+2*s.H≤2*2^k+2 at endT;omega
  have full:=slantMidIntoFull s room (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using record)
  have quiet:=noObliqueLate (h:=s.H) (smaller s.h short large) (t:=2*2^k+2-2*(s.r+1)) (by omega)
  rw [quiet] at full;exact Finset.notMem_empty _ full

/-- At the ordinary straight axial midpoint, exactly one directed record
can lie strictly below its horizontal mirror. Only smaller ordinary axial
and oblique retirement hypotheses enter the proof. -/
theorem westCensusOfSmaller (k : ℕ) (kp : 2≤k)
    (ax : ∀j<k, 2≤(2:ℕ)^j → (run (axial (2^j)) (2*2^j)).live=∅)
    (ob : ∀j<k, 2≤(2:ℕ)^j → (run (oblique (2^j)) (2*2^j)).live=∅) :
    Horizontal.Straight.westCensus (2^k) := by
  let D:ℕ:=2^k
  have re : (D:ℤ)=(2:ℤ)^k := by simp [D]
  have big : 4≤D := Nat.pow_le_pow_right (by decide : 0<2) kp
  intro p u alive below
  change p.2<2*(D:ℤ) at below
  change p=((D:ℤ)-1,2*(D:ℤ)-1) ∧ u=((D:ℤ),2*(D:ℤ)-1)
  have comp:=(Horizontal.ordinaryLower (Horizontal.rearSym (2*D)) (t:=2*D+2) (by omega) below).mp alive
  rw [Horizontal.lowerStraight] at comp
  have minEq : min (Horizontal.looseCap (2*D)) (3*((2*D:ℕ):ℤ))=6*(2:ℤ)^k := by
    simp only [Horizontal.looseCap];push_cast;omega
  rw [←capAtWidth (2*D) _ _ (by omega),minEq] at comp
  have range : 6*(2:ℤ)^k≤3*((2*D:ℕ):ℤ) := by push_cast;omega
  have base : 5<6*(2:ℤ)^k := by omega
  have census (t : ℕ) (now : t≤2*D+2) (p u : Point) (m : (p,u)∈(run (oneSide (2*D) (6*(2:ℤ)^k)) t).live) :=
    twoGasketCensus (2*D) (k+2) _ base range t (by dsimp [D] at now;rw [pow_succ,pow_succ];omega) (by omega) p u m
  rcases census _ (by omega) p u comp with term|⟨east,_,high|front|north|slant⟩
  · obtain ⟨xx,yy,v,old⟩:=terminalParent big below term comp
    rcases census (2*D+1) (by omega) u v old with endp|⟨east,_,top|upper|north|slant⟩
    · obtain ⟨_,_,eq,_⟩:=endp;rw [eq] at xx;norm_num at xx
    · exact False.elim (noNorthTipAtTwo k (by omega) big base xx old (by dsimp [D] at top;push_cast at top;omega))
    · dsimp [level] at upper;omega
    · have impossible:=midNorthRecord k (k+2) big (by omega) east ax north old
      omega
    · obtain ⟨s,wide,_,v,vi,eq⟩:=slant
      rw [←eq] at xx; dsimp [slantPlace,obInside] at vi xx;omega
  · push_cast at high;omega
  · have too:=midSlantAbove k (by omega) comp front;omega
  · simpa only [re] using (midNorthRecord k (k+2) big (by omega) east ax north comp).2
  · exact False.elim (noMidSlant k (k+2) big ob slant comp)

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem insideCropped {h t : ℕ} {c : ℤ} {p u : Point} (hp : 0<h) (trim : c≤2*(h:ℤ)-1)
    (live : (p,u)∈(run (oneSide h c) t).live) : sideInside (2*h) p := by
  have eq:=(oneSideWithRoof h c trim t).2
  have r : (p,u)∈(run (withCuts (axial h).walls (axialJets h) (insideCap c)) t).live := eq.symm ▸ live
  exact (Oblique.capturedAxial h hp (insideCap c) t p u r).1

/-- For a proper sum-cut the physical rear is one-way for the entire run.
It follows from the ordinary axial enclosure, since adjoining the dormant
upper lip preserves all surviving records under this cut. -/
theorem allAgeRear {h t : ℕ} {c : ℤ} {p u : Point} (hp : 0<h) (trim : c≤2*(h:ℤ)-1)
    (live : (p,u)∈(run (oneSide h c) t).live) : Terminal h p u ∨ 1<p.1 := by
  by_cases east : 1<p.1
  · exact Or.inr east
  left
  have cell:=insideCropped hp trim live
  have at1 : p.1=1 ∧ 0<p.2 ∧ p.2<2*h ∧ p.2%2=1 := by dsimp [sideInside] at cell;omega
  have ux : u.1=2 := by
    cases t with
    | zero=>simp [run,initial,oneSide] at live
    | succ t=>
      have lag : p.1+p.2<level (t+1) := by
        have lim:=(allTips _ _ _ _ _ live).1.2.1;unfold level;omega
      obtain ⟨v,source,_,_,near⟩:=parentOfDelayed live lag
      have prev:=insideCropped hp trim source
      have hd:=(allTips _ _ _ _ _ live).2
      dsimp [sideInside,Adjacent] at prev near
      unfold heading at hd;split at hd <;> omega
  let i:=((p.2-1)/2).toNat
  have ii : (i:ℤ)=(p.2-1)/2 := Int.toNat_of_nonneg (by omega)
  exact ⟨i,by omega,Prod.ext at1.1 (by dsimp;omega),ux⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthLateFacts
end NorthLateFacts
open NorthLateFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

private theorem NorthLateFacts.mkTouches {a b p : Point} (v : touches (mkEdge a b) p) : a=p ∨ b=p := by
  rcases mk_cases a b with t|t <;> rw [t] at v <;> dsimp [touches] at v <;> tauto

theorem northNoWallCrossLate (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (limit : c≤2*(h:ℤ)-1)
    (watch : northWatched s c e)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) (dia : isDiag e=true) :
    oppDiag e∉((northFrame s).script (northChild s c)).walls := by
  intro hit
  obtain ⟨f,hf,img⟩:=Finset.mem_image.mp hit
  have dg : isDiag f=true := by
    rw [←(northFrame s).edge_diag f,img]; exact opposite_is_diagonal dia
  obtain ⟨a,b,loc,se⟩:=Oblique.axialWallShape hf dg
  rw [←loc,Frame.edge_mk,northAt,northAt] at img
  let P:=northPlace s a
  let Q:=northPlace s b
  have oriented : P.2<Q.2 := by dsimp [P,Q,northPlace]; unfold sideDiagonal at se; omega
  have corners : mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)=oppDiag e := rfl
  have near : Adjacent e.1 e.2 := by
    have u:=(currentEdges (allTips h c t) add).2.2
    unfold heading at u; unfold Adjacent; split at u <;> omega
  have box:=northWatchRange near (show northWatched s c (mkEdge e.1 e.2) from watch.1.symm ▸ watch)
  have h1 : e.1.2≤2*(h:ℤ)-1 := by omega
  have h2 : e.2.2≤2*(h:ℤ)-1 := by omega
  have whereAt : 1<P.1 ∧ P.1+P.2<c ∧ Q.2≤2*(h:ℤ)-1 := by
    rcases in_mk_edge (img.trans corners.symm) with ⟨u,v⟩|⟨u,v⟩
    all_goals change P=_ at u; change Q=_ at v; rw [u,v] at oriented ⊢; dsimp at oriented ⊢; omega
  obtain ⟨n,_,wall⟩:=northDiagonalBorn s base age se whereAt.1 whereAt.2.1 whereAt.2.2
  rw [img] at wall
  have good : mkEdge e.1 e.2∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by rwa [watch.1]
  exact Oblique.noFuture (k:=n) good (by rwa [watch.1]) (by rwa [watch.1])

private theorem NorthLateFacts.toPlacedJet {s : Seed} {c : ℤ} {t : ℕ} {p q : Point}
    (sched : (p,q)∈axialJets s.H t) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt t := by
  have image0 : mkEdge p q∈(northChild s c).jetsAt t :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨sched,decide_eq_true ⟨right,cap⟩⟩,rfl⟩
  change _∈((northChild s c).jetsAt t).image (northFrame s).edge
  simpa only [Frame.edge_mk,northAt] using Finset.mem_image_of_mem (northFrame s).edge image0

private theorem NorthLateFacts.turnEntry (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : c≤2*(h:ℤ)-1)
    (w : northWatched s c (mkEdge (northPlace s p) (northPlace s q)))
    (hit : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (live : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (turn : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) (mkEdge (northPlace s p) (northPlace s q)) := by
  have hd:=nextDirection (allTips _ _ _ _ _ live).2 turn
  have close : Adjacent (northPlace s p) (northPlace s q) := by
    change heading (t+1) ((northPlace s q).1-(northPlace s p).1) ((northPlace s q).2-(northPlace s p).2) at hd
    unfold heading at hd; unfold Adjacent; split at hd <;> omega
  have lnear : Adjacent p q := by dsimp [Adjacent,northPlace] at close ⊢; omega
  obtain ⟨right,rightQ,pc,qc⟩:=northWatchRange close w
  have cap:=liveInsideCap live
  have ps : (northPlace s p).2≤2*(h:ℤ)-2 := by omega
  by_cases inn : sideInside (2*s.H) p
  · right
    refine ⟨northPlace s p,u,insideAt.mpr ⟨inn,right,cap⟩,live,?_⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,by
      change mkEdge _ (northPlace s p+(northPlace s q-northPlace s p))=_
      congr 1; abel⟩
  · have inner := (northWatchInside lnear w).resolve_left inn
    have qw : (northPlace s q).2≤2*(h:ℤ)-1 := by omega
    have rim:=(northEntryClosed s base age inner lnear right rightQ pc qc (by omega) qw hit).resolve_left inn
    exact Or.inl (toPlacedJet (northOnlyScripted s base age big rim inner right cap (by omega) live turn) right cap)

theorem northEnterLate (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : c≤2*(h:ℤ)-1)
    (w : northWatched s c e)
    (hit : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    e∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) e := by
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).1
  let g:=northFrame s
  rcases Finset.mem_union.mp raw with branches|jet
  · obtain ⟨⟨a,u⟩,live,br⟩:=Finset.mem_biUnion.mp branches
    obtain ⟨d,turn,eq⟩:=Finset.mem_image.mp br
    change mkEdge a (a+d)=e at eq
    let p:=g.inverse a
    let q:=g.inverse (a+d)
    have pa : northPlace s p=a := g.point_inverse _
    have qb : northPlace s q=a+d := g.point_inverse _
    change mkEdge a (a+d)=e at eq
    have er : mkEdge (northPlace s p) (northPlace s q)=e := by rwa [pa,qb]
    rw [←er] at w hit ⊢
    apply turnEntry s base age big stop w hit (by rwa [pa])
    rw [pa,qb,show a+d-a=d by abel];exact List.mem_toFinset.mp turn
  · change e∈oneJet h (t+1) c at jet
    let p:=g.inverse e.1
    let q:=g.inverse e.2
    have pa : northPlace s p=e.1 := g.point_inverse _
    have qb : northPlace s q=e.2 := g.point_inverse _
    have eq : mkEdge (northPlace s p) (northPlace s q)=e := by rw [pa,qb,w.1]
    have near : Adjacent p q := by
      have hd:=(currentEdges (allTips h c t) hit).2.2
      rw [←pa,←qb] at hd
      dsimp [heading,Adjacent,northPlace] at hd ⊢; split at hd <;> omega
    have ins:=northWatchInside near (eq.symm ▸ w)
    have both:=bothVertices (eq.symm ▸ jet)
    rcases ins with ip|iq
    · exact False.elim (northJetMiss s age ip both.1)
    · exact False.elim (northJetMiss s age iq both.2)

theorem northParentWatchLate {s : Seed} {h t : ℕ} {c : ℤ} {e : Edge} {p : Point}
    (size : 0<h) (stop : c≤2*(h:ℤ)-1)
    (inside : northInterior s c p) (new : p∉vertices (run (oneSide h c) t).edges)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (whereAt : touches e p) : northWatched s c e := by
  have make (a b : Point) (repr : mkEdge a b=e) (src : admittedNorth c a) (target : b=p) :
      northWatched s c e := by
    apply watchArrival inside whereAt (repr ▸ canon_mk _ _) (northOffWall inside whereAt)
    have dst : admittedNorth c b := target ▸ inside.2
    rw [←repr];rcases mk_cases a b with v|v <;> rw [v]
    · exact ⟨src,dst⟩
    · exact ⟨dst,src⟩
  have touch (a b : Point) (repr : mkEdge a b=e) (old : a∈vertices (run (oneSide h c) t).edges) : b=p := by
    rcases mkTouches (repr.symm ▸ whereAt) with rfl|hit
    · exact False.elim (new old)
    · exact hit
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with branch|jet
  · obtain ⟨⟨a,u⟩,live,choice⟩:=Finset.mem_biUnion.mp branch
    obtain ⟨b,dir,repr⟩:=Finset.mem_image.mp choice
    change mkEdge a (a+b)=e at repr
    have target:=touch a (a+b) repr (liveOld rfl live)
    have next : 1<a.1+b.1 := by have x:=inside.2.1; rw [←target] at x; exact x
    have status:=allAgeRear size stop live
    apply make a (a+b) repr ⟨?_,liveInsideCap live⟩ target
    rcases status with ⟨i,_,pos,fromR⟩|west
    · obtain ⟨bx,by'⟩:=b
      rw [pos] at dir next
      have d:=List.mem_toFinset.mp dir
      change (bx,by')∈branchDirs (1-u.1,2*(i:ℤ)+1-u.2) at d
      rw [show 1-u.1= -1 by omega] at d
      by_cases yy : 2*(i:ℤ)+1-u.2=0 <;> simp [branchDirs,yy] at d <;> dsimp at next <;> omega
    · exact west
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet; split at jet
    · rename_i test
      have eq:=(Finset.mem_singleton.mp jet).symm
      have orig:=jetSource (c:=c) test.1 test.2.1
      obtain ⟨f,wall,inc⟩:=Finset.mem_biUnion.mp orig
      have old : ((↑(t+1:ℕ):ℤ)-1,(↑(t+1:ℕ):ℤ)/2-1)∈vertices (run (oneSide h c) t).edges := Finset.mem_biUnion.mpr ⟨f,wallsRemain (oneSide h c) t wall,inc⟩
      apply make _ _ eq ⟨by dsimp; omega,test.2.2.2⟩ (touch _ _ eq old)
    · simp at jet


theorem northInputTime (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge} (cut : c≤2*(h:ℤ)-1)
    (input : e∈((northFrame s).script (northChild s c)).jetsAt (t+1)) : 2*s.r-2+t≤2*h := by
  obtain ⟨f,hf,_⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,both,_⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
  have withinRegion : 1<(northPlace s p).1 ∧ (northPlace s p).1+(northPlace s p).2<c := of_decide_eq_true mask
  change (p,q)∈axialJets s.H (t+1) at jet
  unfold axialJets at jet;split at jet
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [northPlace] at withinRegion <;> omega
  · simp at jet

theorem northForever (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (cut : c≤2*(h:ℤ)-1)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) :
    Fits (northInterior s c) (northWatched s c)
      (run (oneSide h c) (2*s.r-2+t)) (run ((northFrame s).script (northChild s c)) t) := by
  apply runFits _ _ (2*s.r-2) (northInitial s h c age) _ t
  intro q
  constructor
  · intro p inside
    change insideCap c p=northMask s c ((northFrame s).inverse p)
    have pt : northPlace s ((northFrame s).inverse p)=p := (northFrame s).point_inverse p
    simp [insideCap,northMask,pt,inside.2.1]
  · intro e _; rfl
  · exact fun watch dg=>watchShadow watch dg
  · exact wallsRemain _ _
  · intro e w a dg;exact northNoWallCrossLate s base age cut w a dg
  · intro e _ free;rwa [accepted_eq_free]
  · intro e _ jet;exact northEmit s base age (northInputTime s cut jet) jet
  · intro e w hit
    have d:=northEnterLate s base age big cut w hit
    rwa [show 2*s.r-2+q+1-(2*s.r-2)=q+1 by omega] at d
  · exact fun _ raw=>northLocalize raw
  · exact fun i empty a inc=>northParentWatchLate (by omega) cut i empty a inc
  · exact fun i empty a inc=>northLocalWatch i empty a inc

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AcceptedReplay

theorem slantInputTime (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge} (range : c≤3*(h:ℤ))
    (input : e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1)) :
    2*(s.r+1)+t≤2*h := by
  obtain ⟨f,hf,_⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,both,_⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
  have cap : (slantPlace s p).1+(slantPlace s p).2<c := of_decide_eq_true mask
  change (p,q)∈obJets s.H (t+1) at jet
  unfold obJets at jet;split at jet
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Nat.add_sub_cancel] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [slantPlace,obLip,Seed.r,Prod.swap] at cap ⊢ <;> omega
  · simp at jet

/-- At any finite clock, the local jet's source sum already enforces
the exterior size restriction. No global stopping time is required. -/
theorem slantForever (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ)) (big : 2 ≤ s.H) (t : ℕ) :
    Fits (slantInterior s c) (slantWatched s c)
      (run (oneSide h c) (2*(s.r+1)+t)) (run ((slantFrame s).script (slantChild s c)) t) := by
  apply runFits _ _ (2*(s.r+1)) (slantInitial s h c big) _ t
  intro q
  constructor
  · intro p _
    change insideCap c p=slantMask s c ((slantFrame s).inverse p)
    unfold slantMask;rw [show slantPlace s ((slantFrame s).inverse p)=p from (slantFrame s).point_inverse p]
  · intro e _;rfl
  · exact fun w dg=>watchShadow w dg
  · exact wallsRemain _ _
  · intro e w a dg;exact slantNoWallCross s range w a dg
  · intro e _ free;rwa [accepted_eq_free]
  · intro e _ jet;exact slantEmit s (slantInputTime s range jet) jet
  · intro e w hit;exact slantEnter s range big w hit
  · exact fun _ raw=>slantLocalize raw
  · exact fun i absent a inc=>slantParentWatch big i absent a inc
  · exact fun i absent a inc=>slantLocalWatch big i absent a inc

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- Once the cut has extinguished both leading graphs, delayed records
can only remain in the same original pocket or terminate on the rear.
The address bound is independent of the inspection clock. -/
theorem boundedAddresses {h k : ℕ} {c : ℤ} (base : 5<c)
    (cut : c≤2*(h:ℤ)-1) (extent : h<2^k) (t : ℕ) (p u : Point)
    (live : (p,u)∈(run (oneSide h c) t).live) : GasketCensus h k t p u := by
  induction t generalizing p u with
  | zero=>simp [run,initial,oneSide] at live
  | succ t ih=>
    by_cases early : t+1≤2*h
    · exact twoGasketCensus h k c base (by omega) _ (by omega) early p u live
    have late : 2*h≤t := by omega
    rcases allAgeRear (by omega) cut live with term|inner
    · exact Or.inl term
    right
    have cap:=liveInsideCap live
    have lag : p.1+p.2<level (t+1) := by unfold level;omega
    have buried : p.2<((t+1:ℕ):ℤ)-2 := by omega
    obtain ⟨v,parent,br,edge,adj⟩:=parentOfDelayed live lag
    have ap:=liveInsideCap parent
    rcases ih u v parent with terminal|⟨east,_,top|slant|northOld|slantOld⟩
    · obtain ⟨i,_,eq,fromR⟩:=terminal
      have xx : u.1=1 := congrArg Prod.fst eq
      have dir:=br; change (p.1-u.1,p.2-u.2)∈branchDirs (u.1-v.1,u.2-v.2) at dir
      rw [show u.1-v.1= -1 by omega] at dir
      by_cases y : u.2-v.2=0 <;> simp [branchDirs,y] at dir <;> omega
    · omega
    · dsimp [level] at slant;omega
    · obtain ⟨s,age,big,done,w,inw,wp⟩:=northOld
      let q:Point:=(p.2-(2*(s.r:ℤ)-4),p.1-(1+s.y))
      have pq : northPlace s q=p := by apply Prod.ext <;> dsimp [q,northPlace] <;> omega
      have ad : Adjacent q w := by
        rw [←wp,←pq] at adj; dsimp [Adjacent,northPlace] at adj ⊢; omega
      have g:=northKeepsDelayed (h:=h) (t:=t) (u:=u) s base age big inw ad (wp ▸ east) (pq ▸ inner)
          (wp ▸ ap) (pq ▸ cap) (by rw [wp]; omega) (by rw [pq]; omega)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
      refine ⟨inner,?_,Or.inr (Or.inr (Or.inl ⟨s,age,big,done,q,g,pq⟩))⟩
      rw [←pq];dsimp [sideInside,northPlace] at g ⊢;omega
    · obtain ⟨s,big,done,w,inw,wp⟩:=slantOld
      let q : Point := (p.1-(2*(s.U:ℤ)+s.V+s.H+2),p.2-((s.U:ℤ)+2*s.V+s.H))
      have pq : slantPlace s q=p := by apply Prod.ext <;> dsimp [q,slantPlace] <;> omega
      have ad : Adjacent q w := by
        rw [←wp,←pq] at adj; dsimp [Adjacent,slantPlace] at adj ⊢; omega
      have g:=slantKeepsDelayed (h:=h) (t:=t) (u:=u) s (by omega) inw ad (wp ▸ ap) (pq ▸ cap)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
      refine ⟨inner,?_,Or.inr (Or.inr (Or.inr ⟨s,big,done,q,g,pq⟩))⟩
      rw [←pq];dsimp [obInside,slantPlace] at g ⊢;omega

theorem northEverTip (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (proper : c≤2*(h:ℤ)-1)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) (p u : Point)
    (inside : sideInside (2*s.H) p) (mask : northMask s c p=true) :
    ((northPlace s p,northPlace s u)∈(run (oneSide h c) (2*s.r-2+t)).live) ↔
    (p,u)∈(run (northChild s c) t).live :=
  ((northForever s base proper age big t).tips
    (insideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (northPlacedTips s c t p u)

/-- If an admissible pocket record exists at time T, its local age is
positive. This direction also handles T before the pocket is installed. -/
theorem northEverWitness (s : Seed) {h T : ℕ} {c : ℤ} (base : 5<c) (proper : c≤2*(h:ℤ)-1)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) {p U : Point}
    (inside : sideInside (2*s.H) p) (right : 1<(northPlace s p).1)
    (live : (northPlace s p,U)∈(run (oneSide h c) T).live) :
    2*s.r-2<T ∧ ∃u,northPlace s u=U ∧ (p,u)∈(run (northChild s c) (T-(2*s.r-2))).live := by
  have cut:=liveInsideCap live
  have w:=(allTips h c T _ _ live).1.2.1
  have low:=(northInteriorBounds (insideAt.mpr ⟨inside,right,cut⟩)).2
  have past : 2*s.r-2<T := by omega
  let u:=(northFrame s).inverse U
  have place : northPlace s u=U := (northFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (northEverTip s base proper age big _ p u inside (decide_eq_true ⟨right,cut⟩)).mp
  rwa [place,show 2*s.r-2+(T-(2*s.r-2))=T by omega]

theorem slantEverTip (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (t : ℕ) (p u : Point)
    (inside : obInside s.H p) (mask : slantMask s c p=true) :
    ((slantPlace s p,slantPlace s u)∈(run (oneSide h c) (2*(s.r+1)+t)).live) ↔
    (p,u)∈(run (slantChild s c) t).live :=
  ((slantForever s range big t).tips
    (slantInsideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (slantPlacedTips s c t p u)

theorem slantEverWitness (s : Seed) {h T : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) {p U : Point} (inside : obInside s.H p)
    (live : (slantPlace s p,U)∈(run (oneSide h c) T).live) :
    2*(s.r+1)<T ∧ ∃u,slantPlace s u=U ∧ (p,u)∈(run (slantChild s c) (T-2*(s.r+1))).live := by
  have cut:=liveInsideCap live
  have bound:=(allTips h c T _ _ live).1.2.2
  have past : 2*(s.r+1)<T := by dsimp [slantPlace,obInside,Seed.r] at bound inside ⊢;omega
  let u:=(slantFrame s).inverse U
  have place : slantPlace s u=U := (slantFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (slantEverTip s range big _ p u inside (decide_eq_true cut)).mp
  rwa [place,show 2*(s.r+1)+(T-2*(s.r+1))=T by omega]

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

/-- After both leading fronts have passed the crop, one needs only the
current and previous local snapshots: any remaining rear record comes
from a genuine strict-interior record at the previous clock. -/
theorem lateOfChildren {h k T : ℕ} {c : ℤ} (base : 5<c)
    (cut : c≤2*(h:ℤ)-1) (extent : h<2^k) (time : c+2≤(T:ℤ))
    (north : ∀ n, T-1≤n → n≤T → ∀s : Seed, 3 ≤ s.r → 2 ≤ s.H → s.r+s.H≤2^k → 2*s.r-2<n →
      (run (northChild s c) (n-(2*s.r-2))).live=∅)
    (slant : ∀ n, T-1≤n → n≤T → ∀s : Seed, 2 ≤ s.H → s.r+s.H≤2^k → 2*(s.r+1)<n →
      (run (slantChild s c) (n-2*(s.r+1))).live=∅) :
    (run (oneSide h c) T).live=∅ := by
  have noEast {n : ℕ} (near : T-1≤n) (last : n≤T) {p u : Point}
      (right : 1<p.1) (live : (p,u)∈(run (oneSide h c) n).live) : False := by
    have cap:=liveInsideCap live
    rcases boundedAddresses base cut extent n p u live with ⟨i,_,rfl,_⟩|⟨_,_,top|face|nr|sr⟩
    · norm_num at right
    · omega
    · dsimp [level] at face;omega
    · obtain ⟨s,age,big,fin,v,inn,rfl⟩:=nr
      obtain ⟨before,u,_,record⟩:=northEverWitness s base cut age big inn right live
      rw [north n near last s age big fin before] at record;exact Finset.notMem_empty _ record
    · obtain ⟨s,big,fin,v,inn,rfl⟩:=sr
      obtain ⟨before,u,_,record⟩:=slantEverWitness s (by omega) big inn live
      rw [slant n near last s big fin before] at record;exact Finset.notMem_empty _ record
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ hot
  rcases allAgeRear (by omega) cut hot with term|right
  · obtain ⟨i,_,pos,fromR⟩:=term
    have cap:=liveInsideCap hot
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show T≠0 by omega)
    have lag : p.1+p.2<level (n+1) := by unfold level;omega
    obtain ⟨v,old,_⟩:=parentOfDelayed hot lag
    exact noEast (by omega) (by omega) (by omega) old
  · exact noEast (by omega) (by omega) right hot

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

theorem replayOfTick (s : Side) (H : ℕ) (initialMatch : fits s H 2) (step : Tick s H)
    (n : ℕ) (pos : 2≤n) (stop : n≤2*H-1) : fits s H n := by
  induction n,pos using Nat.le_induction with
  | base=>exact initialMatch
  | succ n pos ih=>
    have prior:=ih (by omega)
    have next:=AcceptedReplay.coupledStep prior (step n pos (by omega) prior)
    rw [nativeAdvance _ _ _ pos] at next
    have same : advance ((frame s).script (program H)) (clock s n+1) (physical s H n)=physical s H (n+1) := by
      unfold physical
      simp only [clock_succ s (by omega : 1≤n),←Frame.run_image (frame s) (program H) (spoutScriptOK ..)]
      rfl
    rw [same] at next
    exact next

theorem readPhysical {s : Side} {H n : ℕ} (match' : fits s H n) {p : Point}
    (source : p∈tips n) (region : inside s H p) :
    ∃v,((frame s).inverse p,v)∈(run (program H) (clock s n)).live := by
  obtain ⟨u,adj⟩:=(vertex_iff _ p).mp (mem_freshLeaves.mp source).1
  have hot:=(match'.tips region).mp (nativeLive.mpr ⟨source,adj⟩)
  refine ⟨(frame s).inverse u,?_⟩
  apply (Frame.mem_records (frame s) _ _ _).mp
  simpa only [Frame.point_inverse,physical,Frame.state] using hot

theorem transferOfWedgeClocks
    (full : ∀s : Side,∀j : ℕ,2≤j → fits s (2^j) (2*2^j-1)) : NativeTransfer := by
  intro j big p
  let H : ℕ:=2^j
  let n:=2^(j+1)-1
  have scale : 2^(j+1)=2*H := pow_succ' ..
  have pos : 4≤H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) big
  change Oct p → p∈tips n → p.1<(n:ℤ) → p.1+p.2<height n → _
  intro oct hot gap _
  have nn : n=2*H-1 := by dsimp [n];rw [scale]
  have x : (n:ℤ)=2*(H:ℤ)-1 := by omega
  have bounds : box H p := by rcases oct with ⟨yp,xy⟩;dsimp [box];omega
  by_cases axial : 2*p.2≤p.1
  · rw [if_pos axial]
    have north : northInside p := by
      refine ⟨oct.1,?_⟩
      by_contra! no
      have wrong:=seamDeadline hot oct (by omega)
      omega
    have equal : fits .north H n := nn ▸ full .north j big
    obtain ⟨v,yes⟩:=readPhysical equal hot (show inside .north H p from ⟨north,bounds⟩)
    refine ⟨v,?_⟩
    simpa only [northInverse,clock,program,show n-1=2*H-2 by omega] using yes
  · rw [if_neg axial]
    have mid : middleInside p := by rcases oct with ⟨a,b⟩;dsimp [middleInside];omega
    have equal : fits .middle H n := nn ▸ full .middle j big
    obtain ⟨v,yes⟩:=readPhysical equal hot (show inside .middle H p from ⟨mid,bounds⟩)
    refine ⟨v,?_⟩
    simpa only [middleInverse,clock,program,show n+3=2*H+2 by omega] using yes
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- All physical branches of a fresh emitter on the dividing ray, including the
sibling that leaves the ray on its upper or lower side. -/
theorem beamFan {n : ℕ} (pos : 1≤n) (q : Point) :
    launches n (beam n) q ↔
    if n%2=0 then q=((n:ℤ)+1,(n:ℤ)/2) ∨ q=((n:ℤ),(n:ℤ)/2+1)
    else q=((n:ℤ)+1,(n:ℤ)/2+1) ∨ q=((n:ℤ)+1,(n:ℤ)/2-1) := by
  have list : neighbors (structureAt n) (beam n)={((n:ℤ)-1,((n:ℤ)-1)/2)} :=
    tip_neighbors (peak_link n pos)
  rw [launches,list]
  simp only [Finset.card_singleton,Finset.mem_singleton,true_and]
  by_cases even : n%2=0
  · have dy : (n:ℤ)/2-((n:ℤ)-1)/2=1 := by omega
    simp [beam,branchDirs,dy,even,eq_comm]
  · have dy : (n:ℤ)/2-((n:ℤ)-1)/2=0 := by omega
    simp [beam,branchDirs,dy,even,eq_comm]
    simp [sub_eq_add_neg]

/-- Precisely the upward branch of an even native beam tick enters the central sector. -/
theorem beamEnters {n : ℕ} (pos : 1≤n) {q : Point} (above : q.1/2<q.2) :
    launches n (beam n) q ↔ n%2=0 ∧ q=((n:ℤ),(n:ℤ)/2+1) := by
  rw [beamFan pos]
  by_cases even : n%2=0
  · rw [if_pos even]
    simp only [even,true_and]
    constructor
    · rintro (rfl|same)
      · dsimp at above;omega
      · exact same
    · exact Or.inr
  · rw [if_neg even]
    simp only [even,false_and,iff_false]
    rintro (rfl|rfl) <;> dsimp at above <;> omega
end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace NorthWireFacts
end NorthWireFacts
open NorthWireFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

private theorem NorthWireFacts.spineFour {H : ℕ} (size : 4≤H) (t : ℕ) (u : Point) :
    (spine 4,u)∈(run (program H) t).live ↔ t=4 ∧ u=spine 3 := by
  have four : (run (program H) 4).live={((3,2),(3,1))} :=
    firstLive _ _ (by omega) (by omega)
  have seed : (spine 4,spine 3)∈(run (program H) 4).live := by rw [four];decide
  constructor
  · intro hit
    have time:=@northWallClock (8*H) 4 t (24*(H:ℤ)) (spine 4) u (by decide)
      (liveOld (by rfl) seed) hit
    subst t
    exact ⟨rfl,(Prod.mk.inj (Finset.mem_singleton.mp (four ▸ hit))).2⟩
  · rintro ⟨rfl,rfl⟩;exact seed

private theorem NorthWireFacts.nativeWireClock {n a : ℕ} (start : 2≤a) {u : Point} :
    (beam a,u)∈(nativeState n).live ↔ n=a ∧ u=beam (a-1) := by
  have recover : a-1+1=a := by omega
  have oct : Oct (beam a) := by dsimp [Oct,beam];omega
  constructor
  · intro hit
    obtain ⟨tip,link⟩:=nativeLive.mp hit
    have nx:=seamDeadline tip oct (by dsimp [beam];omega)
    change (a:ℤ)=n at nx
    have nt : n=a := by omega
    subst n
    have list : neighbors (structureAt a) (beam a)={beam (a-1)} := by
      simpa [beam,show ((a-1:ℕ):ℤ)=(a:ℤ)-1 by omega] using tip_neighbors (peak_link a (by omega))
    exact ⟨rfl,by simpa only [list,Finset.mem_singleton] using link⟩
  · rintro ⟨time,rfl⟩
    subst n
    have both:=beamArrival (a-1) (by omega)
    rw [recover] at both
    exact nativeLive.mpr both

/-- At every relevant noninitial wire vertex the full predecessor record agrees,
including the first spout launch (a=5). -/
theorem northWire {H n a : ℕ} (size : 4≤H) (age : 2≤n)
    (start : 5≤a) (reach : a≤4*H) (u : Point) :
    ((beam a,u)∈(nativeState n).live ↔ (beam a,u)∈(physical .north H n).live) := by
  let t:=a-1
  have tpos : 4≤t := by dsimp [t];omega
  have nt : t+1=a := by dsimp [t];omega
  have map (j : ℕ) : (frame .north).point (spine j)=beam (j+1) := by
    rw [northPoint];exact mapsSpine j
  obtain ⟨v,rfl⟩ : ∃ v,(frame .north).point v=u := ⟨_,(frame .north).point_inverse u⟩
  rw [nativeWireClock (by omega)]
  have pmap : (frame .north).point (spine t)=beam a := by rw [map,nt]
  have umap : (frame .north).point (spine (t-1))=beam (a-1) := by
    rw [map];congr 1;omega
  change _ ↔ (beam a,(frame .north).point v)∈(frame .north).records (run (program H) (n-1)).live
  rw [←pmap,(frame .north).mem_records,←umap]
  have rule : (spine t,v)∈(run (program H) (n-1)).live ↔ n-1=t ∧ v=spine (t-1) := by
    by_cases first : t=4
    · rw [first];exact spineFour size _ _
    · let j:=t-1
      have jt : j+1=t := by dsimp [j];omega
      have large : 4≤j := by dsimp [j];omega
      have rule:=@spoutSeamRecord (8*H) j (24*(H:ℤ)) (by omega) large (by omega)
        (by dsimp [spine,j,t];omega) (n-1) v
      rw [jt] at rule
      exact rule
  rw [rule]
  constructor
  · rintro ⟨eq,link⟩;exact ⟨by omega,(frame .north).point_injective link⟩
  · rintro ⟨eq,link⟩;exact ⟨by omega,congrArg _ link⟩

private theorem NorthWireFacts.rearHeading {H n : ℕ} (size : 4≤H) (stop : n<2*H-1)
    {p u : Point} (rec : (p,u)∈(physical .north H n).live) (axis : p.2=0) :
    u.2=1 := by
  obtain ⟨v,rfl⟩ : ∃ v,(frame .north).point v=p := ⟨_,(frame .north).point_inverse p⟩
  obtain ⟨w,rfl⟩ : ∃ w,(frame .north).point w=u := ⟨_,(frame .north).point_inverse u⟩
  have hit:=((frame .north).mem_records _ v w).mp rec
  change (v,w)∈(run (oneSide (8*H) (24*(H:ℤ))) (n-1)).live at hit
  have early : n-1<2*2^n := by have:=Nat.lt_two_pow_self (n:=n);omega
  have census:=twoGasketCensusLoose _ n _ (by omega) (by omega) _ early (by omega) v w hit
  rw [northPoint] at axis ⊢
  rcases census with ⟨i,ih,whereAt,prior⟩|hi <;> dsimp at axis ⊢ <;> omega

/-- On the fixed northern axis no tracked branch can start from a genuine
spout record. At that rear every physical predecessor points out of the mask. -/
theorem northRear {H n : ℕ} (size : 4≤H) (stop : n<2*H-1)
    {p u : Point} (rec : (p,u)∈(physical .north H n).live) (axis : p.2=0)
    {e : Edge} (br : e∈branches p u) (watch : tracked .north H e) : False := by
  have prior:=rearHeading size stop rec axis
  rcases watch with w|⟨no,_⟩
  · obtain ⟨d,dir,rfl⟩:=Finset.mem_image.mp br
    have dy : d.2≤0 := by
      have dir' :=List.mem_toFinset.mp dir
      simp only [branchDirs,axis,prior] at dir'
      split at dir' <;> simp [Prod.ext_iff] at dir' <;> omega
    have strict:=w.2.2.2.2.2
    rcases mk_cases p (p.1+d.1,p.2+d.2) with eq|eq <;> rw [eq] at strict <;>
      rcases strict with inner|inner <;> have pos:=inner.1.1 <;>
      dsimp at pos <;> omega
  · cases no

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace NorthEntriesFacts
end NorthEntriesFacts
open NorthEntriesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber
open AcceptedReplay

private theorem NorthEntriesFacts.watchEnds {H : ℕ} {p q : Point} (w : tracked .north H (mkEdge p q)) :
    closed .north H p ∧ closed .north H q ∧ (inside .north H p ∨ inside .north H q) := by
  rcases w with b|⟨no,_⟩
  · have endp:=b.2.2.2
    rcases mk_cases p q with eq|eq <;> rw [eq] at endp
    · exact endp
    · exact ⟨endp.2.1,endp.1,endp.2.2.symm⟩
  · cases no

private theorem NorthEntriesFacts.branchSite {H : ℕ} {p u : Point} {e : Edge} (b : e∈branches p u)
    (w : tracked .north H e) : closed .north H p := by
  obtain ⟨d,_,rfl⟩:=Finset.mem_image.mp b
  exact (watchEnds w).1

private theorem NorthEntriesFacts.exterior {H : ℕ} {p : Point} (c : closed .north H p)
    (out : ¬inside .north H p) : p.2=0 ∨
    ∃ a : ℕ, 2≤a ∧ a≤4*H ∧ p=beam a := by
  by_cases axis : p.2=0
  · exact Or.inl axis
  right
  have shelf : p.2=p.1/2 := by
    have imp : ¬northInside p := fun ip=>out ⟨ip,c.2⟩
    have side:=c.1
    change northClosed p at side
    unfold northInside at imp
    unfold northClosed at side
    omega
  have pos:=c.1.1;have xlo:=c.2.1;have xhi:=c.2.2.1
  exact ⟨p.1.toNat,by omega,by omega,by apply Prod.ext <;> dsimp [beam] <;> omega⟩

private theorem NorthEntriesFacts.smallNative {H n a : ℕ} (age : 2≤n) (lo : 2≤a) (hi : a<5) {u : Point}
    (live : (beam a,u)∈(nativeState n).live) {e : Edge} (br : e∈branches (beam a) u)
    (watched : tracked .north H e) : False := by
  have tip:=(nativeLive.mp live).1
  have eq:=seamDeadline tip (by dsimp [Oct,beam];omega) (by dsimp [beam];omega)
  change (a:ℤ)=n at eq
  have check : ∀ t∈([2,3,4]:List ℕ), ∀ r∈(nativeState t).live,
      r.1.2=r.1.1/2 → ∀ z∈branches r.1 r.2, ¬northInside z.1 ∧ ¬northInside z.2 := by
    unfold northInside;decide +kernel
  have off:=check n (by simp; omega) (beam a,u) live rfl e br
  rcases watched with w|⟨no,_⟩
  · rcases w.2.2.2.2.2 with left|right
    · exact off.1 left.1
    · exact off.2 right.1
  · cases no

private theorem NorthEntriesFacts.nativeOffAxis {n : ℕ} (age : 2≤n) {p u : Point}
    (live : (p,u)∈(nativeState n).live) : p.2≠0 := by
  intro axis
  obtain ⟨_,fresh,one⟩:=mem_freshLeaves.mp (nativeLive.mp live).1
  have time : n-1+1=n := by omega
  exact symmetry_not_fresh (by omega : 1≤n-1) false
    (by ext <;> simp [sectorReflection,axis]) fresh (by simpa only [time] using one)

/-- Every accepted tracked native edge is from the common interior or from
a synchronised physical wire emitter. This field in fact holds for raw offers. -/
theorem northEntryA {H n : ℕ} (size : 4≤H) (age : 2≤n)
    {e : Edge} (watch : tracked .north H e)
    (event : e∈accepted (unforced 2) (n+1) (nativeState n)) :
    e∈offers ((frame .north).script (program H)) (clock .north n+1) (physical .north H n) ∨
      fromInside (inside .north H) (nativeState n) e := by
  have raw : e∈offers (unforced 2) (n+1) (nativeState n) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp event).1).1
  rcases Finset.mem_union.mp raw with fan|jet
  · obtain ⟨⟨p,u⟩,live,branch⟩:=Finset.mem_biUnion.mp fan
    by_cases interior : inside .north H p
    · exact Or.inr ⟨p,u,interior,live,branch⟩
    have bound:=branchSite branch watch
    rcases exterior bound interior with axis|⟨a,lo,reach,rfl⟩
    · exact (nativeOffAxis age live axis).elim
    by_cases start : 5≤a
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(beam a,u),(northWire size age start reach u).mp live,branch⟩))
    · exact (smallNative age lo (by omega) live branch watch).elim
  · exact (Finset.notMem_empty _ jet).elim

private theorem NorthEntriesFacts.smallPhysical {H n a : ℕ} (size : 4≤H) (stop : n<2*H-1)
    (lo : 2≤a) (hi : a<5) {u : Point} : (beam a,u)∉(physical .north H n).live := by
  obtain ⟨v,rfl⟩ : ∃ v,(frame .north).point v=u := ⟨_,(frame .north).point_inverse u⟩
  let p := (frame .north).inverse (beam a)
  have atSite : (frame .north).point p=beam a := (frame .north).point_inverse _
  intro rec
  rw [←atSite] at rec
  have hit:=((frame .north).mem_records _ p v).mp rec
  change (p,v)∈(run (oneSide (8*H) (24*(H:ℤ))) (n-1)).live at hit
  have early : n-1<2*2^n := by have:=Nat.lt_two_pow_self (n:=n);omega
  have census:=twoGasketCensusLoose _ n _ (by omega) (by omega) _ early (by omega) p v hit
  have pp : p=(((a:ℤ)/2+1),(a:ℤ)-3) := by dsimp [p];rw [northInverse];rfl
  rcases census with ⟨i,_,loc,_⟩|rest
  · rw [pp] at loc
    have x:=congrArg Prod.fst loc
    dsimp at x;omega
  · have y:=rest.2.1
    rw [pp] at y;dsimp at y;omega

/-- The transformed scheduled jets never touch the northern strict cone. -/
theorem northNoJet {H t : ℕ} {e : Edge} (watch : tracked .north H e) :
    e∉((frame .north).script (program H)).jetsAt t := by
  intro installed
  obtain ⟨orig,member,rfl⟩:=Finset.mem_image.mp installed
  change orig∈oneJet (8*H) t (24*(H:ℤ)) at member
  unfold oneJet at member
  split at member
  next gate =>
    obtain rfl:=Finset.mem_singleton.mp member
    rw [Frame.edge_mk,northPoint,northPoint] at watch
    rcases (watchEnds watch).2.2 with i|i <;>
      obtain ⟨pos,low⟩:=i.1 <;> dsimp at pos low <;> omega
  next => exact Finset.notMem_empty _ member

/-- Conversely, an incoming physical offer from the exterior has a matched
native emitter. Fixed-rear turns and scheduled jets cannot enter. -/
theorem northEntryB {H n : ℕ} (size : 4≤H) (age : 2≤n) (stop : n<2*H-1)
    {e : Edge} (watch : tracked .north H e)
    (event : e∈accepted ((frame .north).script (program H)) (clock .north n+1) (physical .north H n)) :
    e∈offers (unforced 2) (n+1) (nativeState n) ∨
      fromInside (inside .north H) (physical .north H n) e := by
  have raw : e∈offers ((frame .north).script (program H)) (clock .north n+1) (physical .north H n) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp event).1).1
  rcases Finset.mem_union.mp raw with fan|jet
  · obtain ⟨⟨p,u⟩,live,branch⟩:=Finset.mem_biUnion.mp fan
    by_cases interior : inside .north H p
    · exact Or.inr ⟨p,u,interior,live,branch⟩
    rcases exterior (branchSite branch watch) interior with axis|⟨a,lo,reach,rfl⟩
    · exact (northRear size stop live axis branch watch).elim
    by_cases start : 5≤a
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(beam a,u),(northWire size age start reach u).mpr live,branch⟩))
    · exact (smallPhysical size stop lo (by omega) live).elim
  · exact (northNoJet watch jet).elim

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber AcceptedReplay

theorem coupledOfEntries {s : Side} {H n : ℕ} (size : 4≤H) (age : 2≤n) (limit : n<2*H-1)
    (fit : fits s H n)
    (outward : ∀{e},tracked s H e → e∈accepted (unforced 2) (n+1) (nativeState n) →
      e∈offers ((frame s).script (program H)) (clock s n+1) (physical s H n) ∨
      fromInside (inside s H) (nativeState n) e)
    (inward : ∀{e},tracked s H e → e∈accepted ((frame s).script (program H)) (clock s n+1) (physical s H n) →
      e∈offers (unforced 2) (n+1) (nativeState n) ∨ fromInside (inside s H) (physical s H n) e) :
    coupled s H n := by
  constructor
  · exact masksAgree size
  · intro f _;rfl
  · intro f _ rf;rwa [actualFree _ _ age]
  · intro f _ rf
    change f∈accepted ((frame s).script (oneSide _ _)) (clock s n+1)
      ((frame s).state (run (oneSide (8*H) (24*(H:ℤ))) (clock s n)))
    rwa [physicalFree (frame s) (8*H) (clock s n) (24*(H:ℤ))]
  · exact outward
  · exact inward
  · intro e w new diag
    left
    apply shadowFromOffer size limit w diag
    rcases outward w new with same|⟨p,u,inner,hot,fan⟩
    · exact same
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),(fit.tips inner).mp hot,fan⟩)
  · intro e w new diag
    exact Or.inl (shadowFromOffer size limit w diag (Finset.mem_filter.mp (Finset.mem_filter.mp new).1).1)
  · intro p e inner _ new touches;exact nativeArrives age limit inner new touches
  · intro p e inner _ new touches;exact physicalArrives size age limit inner new touches

theorem northTick (H : ℕ) (size : 4≤H) : Tick .north H := by
  intro n age limit fit
  exact coupledOfEntries size age limit fit (northEntryA size age) (northEntryB size age limit)
end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeMiddleRaysFacts
end WedgeMiddleRaysFacts
open WedgeMiddleRaysFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

theorem beamRecordAt {a n : ℕ} {u : Point} (late : 2≤n) :
    (beam a,u)∈(nativeState n).live ↔ a=n ∧ u=beam (n-1) := by
  have clock {j : ℕ} (start : 2≤j) (hot : beam j∈tips n) : j=n := by
    have seam:=seamDeadline hot (by dsimp [Oct,beam];omega) (by dsimp [beam];omega)
    dsimp [beam] at seam;omega
  have before {j : ℕ} (start : 2≤j) : j-1+1=j := by omega
  have nbr : neighbors (structureAt n) (beam n)={beam (n-1)} := by
    simpa [beam,show 1≤n by omega] using tip_neighbors (peak_link n (by omega))
  rw [nativeLive]
  constructor
  · rintro ⟨hot,near⟩
    have start : 2≤a := by
      by_contra! early
      have old : beam a∈vertices (structureAt 1) := by
        interval_cases a <;> decide +kernel
      exact (mem_freshLeaves.mp hot).2.1 (occupiedMono (by omega : 1≤n-1) old)
    obtain rfl:=clock start hot
    exact ⟨rfl,Finset.mem_singleton.mp (nbr ▸ near)⟩
  · rintro ⟨rfl,rfl⟩
    have hit:=beamArrival (a-1) (by omega)
    rw [before late] at hit
    exact hit

private theorem WedgeMiddleRaysFacts.nativeSwap {p u : Point} {n : ℕ} :
    (p.swap,u.swap)∈(nativeState n).live ↔ (p,u)∈(nativeState n).live := by
  have reflect : GridSym (fun z : Point => z.swap) := by
    convert (GridSym.identity.flip.turn) using 1 <;> funext z <;> cases z <;> simp [quarter,flipY]
  rw [nativeLive,nativeLive,reflect.active,reflect.neighbor]

private theorem WedgeMiddleRaysFacts.inverseRecords (n H : ℕ) (p u : Point) :
    (p,u)∈(physical .middle H n).live ↔
      ((frame .middle).inverse p,(frame .middle).inverse u)∈(run (program H) (n+3)).live := by
  simpa only [physical,Frame.state,clock,Frame.point_inverse] using
    (frame .middle).mem_records (run (program H) (n+3)).live
      ((frame .middle).inverse p) ((frame .middle).inverse u)

private theorem WedgeMiddleRaysFacts.inverseUpper (a : ℕ) :
    (frame .middle).inverse (beam a).swap=spine (a+3) := by
  rw [middleInverse]
  apply Prod.ext <;> dsimp [spine,beam] <;> omega

theorem lowerRoofQuiet {H n : ℕ} {p u : Point} (size : 4≤H) (bound : box H p)
    (wire : p.2=p.1/2) : (p,u)∉(physical .middle H n).live := by
  intro hot
  have birth:=(inverseRecords _ _ _ _).mp hot
  let i:=p.1.toNat+2
  have ix : i<2*(8*H) := by dsimp [i,box] at *;omega
  have pp : (frame .middle).inverse p=sideLip (8*H) false i := by
    rw [middleInverse]
    obtain ⟨xlo,xhi,ylo,yhi⟩:=bound
    apply Prod.ext <;> dsimp [sideLip,i] <;> omega
  have wall : mkEdge (sideLip (8*H) false i) (sideLip (8*H) false (i+1))∈
      (run (program H) 0).edges := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ix))
  have seen:=bothVertices wall
  rw [pp] at birth
  have time:=atMostBirth seen.1 birth
  omega

/-- A directed upper-seam record occurs on both boards at exactly its own clock. -/
theorem middleUpperRecord {H n : ℕ} {p u : Point} (size : 4≤H) (late : 2≤n)
    (bound : box H p) (wire : p.1=p.2/2) :
    (p,u)∈(nativeState n).live ↔ (p,u)∈(physical .middle H n).live := by
  obtain ⟨xlo,xhi,ylo,yhi⟩:=bound
  let a:=p.2.toNat
  have ya : (a:ℤ)=p.2 := by dsimp [a];omega
  have eqP : p=(beam a).swap := by apply Prod.ext <;> dsimp [beam] <;> omega
  have nat : (p,u)∈(nativeState n).live ↔ a=n ∧ u=(beam (n-1)).swap := by
    rw [eqP,←show u.swap.swap=u from rfl,nativeSwap,beamRecordAt late]
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,by simpa using congrArg Prod.swap h⟩
  rw [nat, inverseRecords,eqP,inverseUpper]
  by_cases verySmall : a<2
  · apply iff_of_false (by omega)
    intro hot
    have seen : spine (a+3)∈vertices (run (program H) 4).edges := by
      rcases (show a=0 ∨ a=1 by omega) with hz|ho
      · rw [hz]
        apply sitePersists _ (by decide : 0≤4)
        have wall : mkEdge (sideLip (8*H) false 2) (sideLip (8*H) false 3)∈
            (run (program H) 0).edges := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
        exact (bothVertices wall).1
      · rw [ho]
        apply liveOld (s:=program H) (by rfl) (u:=(3,1))
        change ((3,2),(3,1))∈(run (oneSide (8*H) (24*(H:ℤ))) 4).live
        rw [firstLive _ _ (by omega) (by omega)];simp
    have early:=atMostBirth seen hot
    omega
  · have fan:=spoutSeamRecord (h:=8*H) (a:=a+2) (c:=24*(H:ℤ))
        (by omega) (by omega) (by omega) (by dsimp [spine];omega) (n+3) ((frame .middle).inverse u)
    change _ ↔ (spine (a+2+1),_)∈(run (oneSide (8*H) (24*(H:ℤ))) (n+3)).live
    rw [fan]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,by rw [inverseUpper];congr 1;omega⟩
    · rintro ⟨time,pos⟩
      have same : a=n := by omega
      refine ⟨same,?_⟩
      have prev : (n-1)+3=a+2 := by omega
      rw [←prev,←inverseUpper] at pos
      simpa only [Frame.point_inverse] using congrArg (frame .middle).point pos

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- The scripted input is the upward branch from the lower native beam at an even clock. -/
theorem middleJet {H n : ℕ} (size : 4≤H) (within : n<2*H-1) (e : Edge) :
    e∈((frame .middle).script (program H)).jetsAt (clock .middle n+1) ↔
      n%2=0 ∧ e=mkEdge (beam n) ((n:ℤ),(n:ℤ)/2+1) := by
  let low : Point:=((n:ℤ)+3,(n:ℤ)/2+1)
  let high : Point:=((n:ℤ)+3,(n:ℤ)/2+2)
  have jet : oneJet (8*H) (n+4) (24*(H:ℤ)) =
      if n%2=0 then {mkEdge low high} else ∅ := by
    have stop : n+4≤2*(8*H) := by omega
    have xv : ((n+4:ℕ):ℤ)-1=(n:ℤ)+3 := by omega
    have yv : ((n+4:ℕ):ℤ)/2=(n:ℤ)/2+2 := by omega
    by_cases even : n%2=0
    · rw [if_pos even,oneJet,if_pos (by omega),xv,yv]
      rw [show (n:ℤ)/2+2-1=(n:ℤ)/2+1 by omega]
    · rw [if_neg even,oneJet,if_neg (by omega)]
  change e∈(frame .middle).edges (oneJet (8*H) (n+4) (24*(H:ℤ))) ↔ _
  rw [jet]
  by_cases even : n%2=0
  · have el : (frame .middle).edge (mkEdge low high)=mkEdge (beam n) ((n:ℤ),(n:ℤ)/2+1) := by
      rw [Frame.edge_mk,middlePoint,middlePoint]
      congr 1 <;> apply Prod.ext <;> dsimp [low,high,beam] <;> omega
    simp [even,Frame.edges,el]
  · simp [even,Frame.edges]

/-- Every watched edge has closed endpoints. When its source is on the lower
ray, its other endpoint is strictly above that ray, even in the two apex cells. -/
theorem middleTrackedEnds {H : ℕ} (size : 4≤H) {p q : Point}
    (watch : tracked .middle H (mkEdge p q)) :
    closed .middle H p ∧ (p.2=p.1/2 → q.1/2<q.2) := by
  rcases watch with basic|⟨_,ex⟩
  · obtain ⟨_,_,_,a,b,inter⟩:=basic
    rcases mk_cases p q with eq|eq <;> rw [eq] at a b inter <;>
      simp only [Prod.fst,Prod.snd] at a b inter
    · refine ⟨a,?_⟩;intro low
      rcases inter with inner|inner
      · have i:=inner.1.1;omega
      · exact inner.1.1
    · refine ⟨b,?_⟩;intro low
      rcases inter with inner|inner
      · exact inner.1.1
      · have i:=inner.1.1;omega
  · rcases ex with eq|eq <;> rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      dsimp [closed,middleClosed,box] <;> omega

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
namespace WedgeMiddleEntryFacts
end WedgeMiddleEntryFacts
open WedgeMiddleEntryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber AcceptedReplay

private theorem WedgeMiddleEntryFacts.branchOffer {s : Script} {tick : ℕ} {z : State} {p u : Point} {e : Edge}
    (hot : (p,u)∈z.live) (fan : e∈branches p u) : e∈offers s tick z :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p,u),hot,fan⟩)

private theorem WedgeMiddleEntryFacts.exteriorRays {H : ℕ} {p : Point} (rim : closed .middle H p)
    (outside : ¬inside .middle H p) : p.2=p.1/2 ∨ p.1=p.2/2 := by
  obtain ⟨⟨a,b⟩,bb⟩:=rim
  by_contra! miss
  exact outside ⟨⟨by omega,by omega⟩,bb⟩

/-- On the central wedge, an exterior native emitter either supplies the even
lower nozzle or has the same directed record on the physical upper rim. -/
theorem middleEntryA {H n : ℕ} (size : 4≤H) (late : 2≤n) (within : n<2*H-1)
    {e : Edge} (watch : tracked .middle H e)
    (add : e∈accepted (unforced 2) (n+1) (nativeState n)) :
    e∈offers ((frame .middle).script (program H)) (clock .middle n+1) (physical .middle H n) ∨
    fromInside (inside .middle H) (nativeState n) e := by
  have raw : e∈offers (unforced 2) (n+1) (nativeState n) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
  rw [offers,show (unforced 2).jetsAt (n+1)=∅ from rfl,Finset.union_empty] at raw
  obtain ⟨⟨p,u⟩,hot,fan⟩:=Finset.mem_biUnion.mp raw
  by_cases core : inside .middle H p
  · exact Or.inr ⟨p,u,core,hot,fan⟩
  left
  obtain ⟨b,dir,eq⟩:=Finset.mem_image.mp fan
  let q : Point:=(p.1+b.1,p.2+b.2)
  have edge : mkEdge p q=e := eq
  have ends:=middleTrackedEnds size (edge ▸ watch)
  rcases exteriorRays ends.1 core with low|upper
  · let a:=p.1.toNat
    have bx:=ends.1.2.1
    have onRay : p=beam a := by apply Prod.ext <;> dsimp [a,beam] <;> omega
    have entry:=ends.2 low
    have launch : launches n p q := ⟨(mem_freshLeaves.mp (nativeLive.mp hot).1).2.2,
      u,(nativeLive.mp hot).2,b,List.mem_toFinset.mp dir,rfl⟩
    rw [onRay] at hot
    obtain ⟨eqTime,_⟩:=(beamRecordAt late).mp hot
    rw [eqTime] at onRay
    rw [onRay] at launch
    obtain ⟨even,target⟩:=(beamEnters (by omega) entry).mp launch
    apply Finset.mem_union_right
    exact (middleJet size within e).mpr ⟨even,by rw [←edge,onRay,target]⟩
  · exact branchOffer ((middleUpperRecord size late ends.1.2 upper).mp hot) fan

/-- The preinstalled roof cannot emit. Each scripted input has its matching
native lower-beam offer, and the physical upper rim has the native record. -/
theorem middleEntryB {H n : ℕ} (size : 4≤H) (late : 2≤n) (within : n<2*H-1)
    {e : Edge} (watch : tracked .middle H e)
    (add : e∈accepted ((frame .middle).script (program H)) (clock .middle n+1) (physical .middle H n)) :
    e∈offers (unforced 2) (n+1) (nativeState n) ∨
    fromInside (inside .middle H) (physical .middle H n) e := by
  have raw : e∈offers _ _ _ := (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1
  rcases Finset.mem_union.mp raw with localFan|scripted
  · obtain ⟨⟨p,u⟩,hot,fan⟩:=Finset.mem_biUnion.mp localFan
    by_cases core : inside .middle H p
    · exact Or.inr ⟨p,u,core,hot,fan⟩
    obtain ⟨b,_,eq⟩:=Finset.mem_image.mp fan
    have rim:=(middleTrackedEnds size (p:=p) (q:=(p.1+b.1,p.2+b.2)) (eq ▸ watch)).1
    rcases exteriorRays rim core with low|upper
    · exact (lowerRoofQuiet size rim.2 low hot).elim
    · exact Or.inl (branchOffer ((middleUpperRecord size late rim.2 upper).mpr hot) fan)
  · obtain ⟨even,rfl⟩:=(middleJet size within _).mp scripted
    let q : Point:=((n:ℤ),(n:ℤ)/2+1)
    have above : q.1/2<q.2 := by dsimp [q];omega
    obtain ⟨_,u,near,b,dir,eq⟩:=(beamEnters (n:=n) (by omega) above).mpr ⟨even,rfl⟩
    have live:=(beamRecordAt (u:=beam (n-1)) late).mpr ⟨rfl,rfl⟩
    refine Or.inl (branchOffer (nativeLive.mpr ⟨(nativeLive.mp live).1,near⟩)
      (Finset.mem_image.mpr ⟨b,List.mem_toFinset.mpr dir,?_⟩))
    exact congrArg (mkEdge (beam n)) eq

end ToothpickGrowth.Room.Frozen.Sector.Wedge
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
namespace SectorWidthsFacts
end SectorWidthsFacts
open SectorWidthsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- A dyadic pocket that has started before a dyadic boundary fits completely before it. -/
private theorem SectorWidthsFacts.seedBelowFits (s : Seed) (j : ℕ) (past : s.r<2^j) : s.r+s.H≤2^j := by
  have small : s.H<2^j := by dsimp [Seed.r] at past;omega
  have hj : s.h<j := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp small
  have hd : s.H ∣ 2^j := pow_dvd_pow 2 hj.le
  have rd : s.H ∣ s.r := by
    refine ⟨2*s.u+2*s.v+1,?_⟩
    dsimp [Seed.r,Seed.H,Seed.U,Seed.V];rw [pow_succ];ring
  obtain ⟨k,hk⟩:=hd
  obtain ⟨l,hl⟩:=rd
  rw [hl,hk] at past ⊢
  have lt : l<k := by
    by_contra! opp
    exact (not_le_of_gt past) (Nat.mul_le_mul_left _ opp)
  calc
    _ = s.H*(l+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lt

def Below (k : ℕ) (room : ℕ → Script) : Prop :=
  ∀ j : ℕ, j<k → 2≤2^j → ∀ t, 2*2^j≤t → (run (room (2^j)) t).live=∅

/-- The closed axial half of the pre-dyadic octant, in one-nozzle coordinates. -/
theorem axialBelow (j : ℕ) (wide : 2≤(2:ℕ)^j) (dead : Below j Frozen.axial)
    (p u : Point) (rear : 1<p.1) (half : 2*p.1-p.2≤5)
    (a : p.2≠((2*2^j-2:ℕ):ℤ)-2) (b : p.1+p.2≠level (2*2^j-2)) :
    (p,u)∉(run (oneSide (8*2^j) (24*((2^j:ℕ):ℤ))) (2*2^j-2)).live := by
  intro live
  have bridge : (2:ℤ)^j=((2^j:ℕ):ℤ) := by push_cast;rfl
  obtain term|⟨_,_,aa|bb|north|slant⟩ := twoGasketCensusLoose _ j _ (by omega)
    (by push_cast;omega) _ (by omega) (by omega) _ _ live
  · obtain ⟨i,_,eq,_⟩:=term;rw [eq] at rear;omega
  · exact a aa
  · exact b bb
  · obtain ⟨s,age,big,fin,v,inside,rfl⟩:=north
    obtain ⟨_,q,_,hit⟩:=northCopiedWitness s (by push_cast;omega) (by omega) age big
      (by omega) inside rear live
    have g := fullNorth s (c:=24*((2^j:ℕ):ℤ)) (by
      dsimp [northCut,Seed.r] at fin ⊢;push_cast;omega) hit
    have less : s.h<j := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (by
      change s.H<2^j;dsimp [Seed.r] at fin;omega)
    have z := dead s.h less big (2*2^j-2-(2*s.r-2)) (by change 2*s.H≤_;omega)
    change (run (Frozen.axial s.H) _).live=∅ at z
    rw [z] at g;exact Finset.notMem_empty _ g
  · obtain ⟨s,big,_,v,inside,rfl⟩:=slant
    dsimp [slantPlace,obInside] at half inside;omega

/-- The open oblique half sees only its own dyadically aligned pockets at the later clock. -/
theorem obliqueBelow (j : ℕ) (wide : 2≤(2:ℕ)^j) (dead : Below j oblique)
    (p u : Point) (rear : 1<p.1) (diagonal : p.2<p.1-2)
    (a : p.2≠((2*2^j+2:ℕ):ℤ)-2) (b : p.1+p.2≠level (2*2^j+2)) :
    (p,u)∉(run (oneSide (8*2^j) (24*((2^j:ℕ):ℤ))) (2*2^j+2)).live := by
  intro live
  have bridge : (2:ℤ)^j=((2^j:ℕ):ℤ) := by push_cast;rfl
  obtain term|⟨_,_,aa|bb|north|slant⟩ := twoGasketCensusLoose _ (j+2) _ (by omega)
    (by push_cast;omega) _ (by rw [pow_add];omega) (by omega) _ _ live
  · obtain ⟨i,_,eq,_⟩:=term;rw [eq] at rear;omega
  · exact a aa
  · exact b bb
  · obtain ⟨s,age,big,_,v,inside,rfl⟩:=north
    dsimp [northPlace,Seed.y,Seed.r,sideInside] at diagonal inside;push_cast at diagonal;omega
  · obtain ⟨s,big,_,v,inside,rfl⟩:=slant
    obtain ⟨time,q,_,hit⟩:=slantCopiedWitness s (by push_cast;omega) big (by omega) inside live
    have fin:=seedBelowFits s j (by omega)
    rw [slantIsCut,fullSlantCut _ (by omega) (by
      dsimp [slantCut,Seed.r] at fin ⊢;push_cast;omega)] at hit
    have less : s.h<j := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (by
      change s.H<2^j;dsimp [Seed.r] at fin;omega)
    have z := dead s.h less big (2*2^j+2-2*(s.r+1)) (by change 2*s.H≤_;omega)
    change (run (oblique s.H) _).live=∅ at z
    rw [z] at hit;exact Finset.notMem_empty _ hit

end ToothpickGrowth.Room.Frozen.Sector
end

section

namespace ToothpickGrowth.Room.Frozen.Sector
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- The sector replay suffices even inside the width induction: both closing pockets are
strictly smaller than the scale of the asserted native shell. -/
theorem smallerShell (transfer : NativeTransfer) (j : ℕ)
    (ax : Below j Frozen.axial) (ob : Below j oblique) : ShellAt (2*2^j-1) := by
  let n:=2^(j+1)-1
  have same : 2*2^j-1=n := by dsimp [n];rw [pow_succ];omega
  rw [same]
  change ShellAt n
  by_cases tiny : j<2
  · have finite : ∀ w∈tips n, |w.1|=(n:ℤ) ∨ |w.2|=(n:ℤ) := by
      dsimp [n]
      interval_cases j <;> decide +kernel
    intro w absent leaf
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp leaf
    exact finite w (mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨u,by simp [hu]⟩,absent,leaf⟩)
  have two : 2≤(2:ℕ)^j := Nat.le_pow (by omega)
  have power : n+1=2*2^j := by dsimp [n];rw [pow_succ];omega
  have bridge : (2:ℤ)^j=((2^j:ℕ):ℤ) := by push_cast;rfl
  have nn : (n:ℤ)=2*((2^j:ℕ):ℤ)-1 := by omega
  apply shellFromOctant (by omega)
  intro p oct hot
  obtain ⟨seen,_,one⟩:=mem_freshLeaves.mp hot
  have xmax:=(vertex_bound seen).1
  have smax : p.1+p.2≤height n:=slant_vertex_bound seen
  by_cases axis : p.1=(n:ℤ)
  · exact Or.inl (by rw [axis,abs_of_nonneg (by positivity)])
  by_cases top : p.1+p.2=height n
  · exact preSlantSquare j one top
  have axoff : p.1<(n:ℤ) := by omega
  have sOff : p.1+p.2<height n := by omega
  have tr:=transfer j (by omega) p oct hot axoff sOff
  obtain ⟨py,xy⟩:=oct
  change p.1+p.2≠(n:ℤ)+(n:ℤ)/2 at top
  change p.1+p.2<(n:ℤ)+(n:ℤ)/2 at sOff
  by_cases half : 2*p.2≤p.1
  · rw [if_pos half] at tr
    obtain ⟨u,live⟩:=tr
    exact False.elim (axialBelow j two ax _ u (by dsimp;omega) (by dsimp;omega)
      (by dsimp;push_cast;omega) (by dsimp [level];push_cast;omega) live)
  · rw [if_neg half] at tr
    obtain ⟨u,live⟩:=tr
    exact False.elim (obliqueBelow j two ob _ u (by dsimp;omega) (by dsimp;omega)
      (by dsimp;push_cast;omega) (by dsimp [level];push_cast;omega) live)

end ToothpickGrowth.Room.Frozen.Sector
end

section
namespace ToothpickGrowth.Room.Frozen.Sector.Wedge
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

theorem completeTick (s : Side) (H : ℕ) (size : 4≤H) : Tick s H := by
  cases s with
  | north=>exact northTick H size
  | middle=>
    intro n age limit fit
    exact coupledOfEntries size age limit fit (middleEntryA size age limit) (middleEntryB size age limit)

/-- Every delayed native pre-dyadic record has a physical preimage in the
appropriate one-sided room, with its real history and directed predecessor. -/
theorem bothTransfers : NativeTransfer := by
  apply transferOfWedgeClocks
  intro s j big
  have size : 4≤(2:ℕ)^j:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) big
  exact replayOfTick s (2^j) (base s _ size) (completeTick s _ size) _ (by omega) le_rfl

theorem smallerByReplay (j : ℕ) (ax : Below j Frozen.axial) (ob : Below j oblique) :
    ShellAt (2*2^j-1) := smallerShell bothTransfers j ax ob
end ToothpickGrowth.Room.Frozen.Sector.Wedge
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
open ToothpickGrowth.Room.Frozen.AxialChamber.WestCensusFacts (noAxialLate noObliqueLate)
end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end

section

namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
open ToothpickGrowth.Room.Frozen.ChamberSnapshots.ChamberSnapshotsFacts (nozzlesAx nozzlesOb rearAx rearOb)

def masked (o : Bool) (h : ℕ) (P : Point → Bool) (t : ℕ) :=
  (evolve (rear o h ∪ crown o h) ∅
    (fun n=>((nozzles o h n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P t).2

theorem maskedAx (h : ℕ) (P : Point → Bool) (t : ℕ) :
    masked false h P t = (run (withCuts (axial h).walls (axialJets h) P) t).live := by
  let s := withCuts (rear false h ∪ crown false h) (nozzles false h) P
  have same : masked false h P t = (run s t).live :=
    congrArg Prod.snd (scriptState s rfl t)
  have source : s = withCuts (axial h).walls (axialJets h) P := by
    dsimp only [s]
    rw [rearAx, show nozzles false h = axialJets h from funext (nozzlesAx h)]
    rfl
  rwa [source] at same

theorem maskedOb (h : ℕ) (P : Point → Bool) (t : ℕ) :
    masked true h P t = (run (withCuts (oblique h).walls (obJets h) P) t).live := by
  let s := withCuts (rear true h ∪ crown true h) (nozzles true h) P
  have same : masked true h P t = (run s t).live :=
    congrArg Prod.snd (scriptState s rfl t)
  have source : s = withCuts (oblique h).walls (obJets h) P := by
    dsimp only [s]
    rw [rearOb, show nozzles true h = obJets h from funext (nozzlesOb h)]
    rfl
  rwa [source] at same

theorem maskedAll (o : Bool) (h t : ℕ) :
    masked o h (fun _=>true) t=(run (if o then oblique h else axial h) t).live := by
  cases o
  · rw [maskedAx]; simp [withCuts,axial,unoriented]
  · rw [maskedOb]; simp [withCuts,oblique,unoriented]

end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end

section

namespace ToothpickGrowth.Room.Primary

/-- A Pascal cell is lit precisely when the two coordinates have no common set bit. -/
theorem cellBitAddress (i j : ℕ) : cell i j ≠ 0 ↔ i &&& j = 0 := by
  generalize hs : i+j = n
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases origin : n=0
    · obtain rfl : i=0 := by omega
      obtain rfl : j=0 := by omega
      change (1 : ZMod 2) ≠ 0 ↔ 0=0
      decide
    cases i using Nat.bitCasesOn with
    | bit a i =>
      cases j using Nat.bitCasesOn with
      | bit b j =>
        have smaller : i+j<n := by
          rw [Nat.bit_val,Nat.bit_val] at hs
          omega
        have lower := ih (i+j) smaller i j rfl
        rw [Nat.land_bit]
        cases a <;> cases b <;>
          simp [Nat.bit_val,evenEven,oddEven,evenOdd,oddOdd,lower]

end ToothpickGrowth.Room.Primary

end

section

namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber
open ToothpickGrowth.Room.Frozen.AxialChamber.WestCensusFacts (noAxialLate noObliqueLate)

def jointShellLate : Prop :=
let R (o:Bool) (h:ℕ) (P:Point→Bool) t :=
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
  (Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
   let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
   let clear (g:Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
   let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
   let a := f.filter (clear f)
   let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
   (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t).2
let all (_:Point):=true
let cap (c:ℤ) (p:Point):=decide (p.1+p.2<c)
∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
  ((∀ j<k, let h:=2^j; 2≤h → ∀ o, R o h all (2*h)=∅) →
    (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
    (2≤k → ∀ p u, (p,u)∈R false (2*d) all (2*d+2) → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1)))) ∧
  ∀ (T:ℕ) (c:ℤ), 8≤d → 5<c → c<2*b → c+2≤T →
    (∀ n, T-1≤n → n≤T → ∀ a i j:ℕ, i&&&j=0 →
      let h:=2^a; let U:=2*h*i; let V:=2*h*j; let r:=U+V+h
      2≤h → r+h≤2*d →
      (3≤ r → 2*r-2<n → R false h (fun p=>decide (V+(h:ℤ)<U+p.2 ∧ p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))=∅) ∧
      ((2*r+2)<n → R true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))=∅)) →
    R false d (cap c) T=∅

theorem jointShellLateProof : jointShellLate := by
  change
    let all (_:Point):=true
    let cap (c:ℤ) (p:Point):=decide (p.1+p.2<c)
    ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
      ((∀ j<k, let h:=2^j; 2≤h → ∀ o, masked o h all (2*h)=∅) →
        (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
        (2≤k → ∀ p u, (p,u)∈masked false (2*d) all (2*d+2) → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1)))) ∧
      ∀ (T:ℕ) (c:ℤ), 8≤d → 5<c → c<2*b → c+2≤T →
        (∀ n, T-1≤n → n≤T → ∀ a i j:ℕ, i&&&j=0 →
          let h:=2^a; let U:=2*h*i; let V:=2*h*j; let r:=U+V+h
          2≤h → r+h≤2*d →
          (3≤ r → 2*r-2<n → masked false h (fun p=>decide (V+(h:ℤ)<U+p.2 ∧ p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))=∅) ∧
          ((2*r+2)<n → masked true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))=∅)) →
        masked false d (cap c) T=∅
  dsimp only
  intro k
  let d : ℕ := 2^k
  constructor
  · intro early
    have older (o : Bool) (j : ℕ) (small : j<k) (span : 2≤(2:ℕ)^j) :
        (run (if o then oblique (2^j) else axial (2^j)) (2*2^j)).live=∅ := by
      rw [←maskedAll]
      exact early j small span o
    refine ⟨Sector.Wedge.smallerByReplay k
      (fun j hj span _ age => noAxialLate (older false j hj span) age)
      (fun j hj span _ age => noObliqueLate (older true j hj span) age),?_⟩
    intro rank p u active low
    rw [maskedAll] at active
    obtain ⟨hp,hu⟩ := westCensusOfSmaller k rank (older false) (older true) p u active low
    exact Prod.ext hp hu
  · intro T c span base cut time daughters
    change 8≤d at span
    change c<2*(d:ℤ) at cut
    have cap : c≤2*(d:ℤ)-1 := by omega
    have next : 2^(k+1)=2*d := pow_succ' ..
    change masked false d (insideCap c) T=∅
    rw [maskedAx,(oneSideWithRoof d c cap T).2]
    have placed (s : Seed) (n : ℕ) (near : T-1≤n) (last : n≤T)
        (big : 2≤ s.H) (fits : s.r+s.H≤2^(k+1)) :
        (3≤ s.r → 2*s.r-2<n → masked false s.H (fun p=>decide
          ((s.V:ℤ)+s.H< s.U+p.2 ∧ p.1+p.2<c-3*s.U-s.V-s.H+3)) (n-(2*s.r-2))=∅) ∧
        (2*s.r+2<n → masked true s.H (fun p=>decide
          (p.1+p.2<c-3*(s.U:ℤ)-3*s.V-2*s.H-2)) (n-(2*s.r+2))=∅) := by
      have observe := daughters n near last s.h s.u s.v ((cellBitAddress s.u s.v).mp s.alive)
      have ux : 2*2^s.h*s.u=s.U := by unfold Seed.U; rw [pow_succ']; ac_rfl
      have vy : 2*2^s.h*s.v=s.V := by unfold Seed.V; rw [pow_succ']; ac_rfl
      rw [ux,vy] at observe
      exact observe big (by simpa only [next,d,Seed.r,Seed.H] using fits)
    apply lateOfChildren (k:=k+1) base cap (by rw [next]; omega) time
    · intro n near last s age big fits started
      have pair := (placed s n near last big fits).1 age started
      have north : (fun p : Point=>decide ((s.V:ℤ)+s.H< s.U+p.2 ∧
          p.1+p.2<c-3*s.U-s.V-s.H+3))=northMask s c := by
        funext p
        apply Bool.eq_iff_iff.mpr
        simp only [northMask,northPlace,Seed.y,Seed.r,Nat.cast_add,decide_eq_true_eq]
        omega
      change masked false s.H _ (n-(2*s.r-2))=∅ at pair
      rw [north,maskedAx] at pair
      exact pair
    · intro n near last s big fits started
      obtain ⟨_,q⟩ := placed s n near last big fits
      have clock : 2*(s.r+1)=2*s.r+2 := by omega
      have quiet := q (by omega)
      have slant : (fun p : Point=>decide (p.1+p.2<c-3*(s.U:ℤ)-3*s.V-2*s.H-2))=slantMask s c := by
        funext p
        apply Bool.eq_iff_iff.mpr
        change decide (p.1+p.2<c-3*(s.U:ℤ)-3*s.V-2*s.H-2)=true ↔
          decide ((2*(s.U:ℤ)+s.V+s.H+2+p.1)+((s.U:ℤ)+2*s.V+s.H+p.2)<c)=true
        simp only [decide_eq_true_eq]
        omega
      change masked true s.H _ (n-(2*s.r+2))=∅ at quiet
      rw [slant,maskedOb,←clock] at quiet
      exact quiet

end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end

section
namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
namespace CageMaskedProgramFacts
end CageMaskedProgramFacts
open CageMaskedProgramFacts
open OMA.S_oeis_a194433

/-- Occupied canonical edges and directed live tips in the masked chamber. -/
def compactState : Bool → ℕ → (Point → Bool) → ℕ → Finset Edge×Finset Edge :=
let E:=mkEdge
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 let B:=(Finset.range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=lip (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=neighbors a
  let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
R

private def CageMaskedProgramFacts.rail (o : Bool) (h : ℕ) :=
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 lip
private def CageMaskedProgramFacts.reflect (o : Bool) (h : ℕ) :=
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 m
private def CageMaskedProgramFacts.backEdges (o : Bool) (h : ℕ) :=
 let E:=mkEdge
 let b:ℤ:=o.toNat
 let B:=(Finset.range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 B
private def CageMaskedProgramFacts.roofEdges (o : Bool) (h : ℕ) :=
 let E:=mkEdge
 let m:=reflect o h
 let lip:=rail o h
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 U
private def CageMaskedProgramFacts.inlet (o : Bool) (h j : ℕ) :=
 let b:ℤ:=o.toNat
 let m:=reflect o h
 let lip:=rail o h
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let p:=lip (j+o.toNat-2)
 let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
 J

private theorem CageMaskedProgramFacts.railEq (o : Bool) (h : ℕ) : rail o h=lip o h := by
  funext i
  cases o <;> simp [rail,lip]

private theorem CageMaskedProgramFacts.reflectEq (o : Bool) (h : ℕ) : reflect o h=mirror o h := by
  funext p
  cases o <;> simp [reflect,mirror]

private theorem CageMaskedProgramFacts.backEq (o : Bool) (h : ℕ) : backEdges o h=rear o h := by
  cases o <;> simp [backEdges,rear]

private theorem CageMaskedProgramFacts.roofEq (o : Bool) (h : ℕ) : roofEdges o h=crown o h := by
  simp [roofEdges,railEq,reflectEq,crown]

private theorem CageMaskedProgramFacts.inletEq (o : Bool) (h j : ℕ) : inlet o h j=nozzles o h j := by
  cases o with
  | false => simp [inlet,railEq,reflectEq,nozzles]
  | true =>
    have idx : j+1-2=j-1 := by omega
    simp [inlet,railEq,reflectEq,nozzles,idx]

theorem compactStateEq (o : Bool) (h : ℕ) (P : Point → Bool) (t : ℕ) :
    compactState o h P t = evolve (rear o h ∪ crown o h) ∅
      (fun n=>((nozzles o h n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P t := by
  change evolve (backEdges o h ∪ roofEdges o h) ∅
    (fun n=>((inlet o h n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P t=_
  rw [backEq,roofEq,funext (inletEq o h)]

end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end

section

namespace ToothpickGrowth.Room.Frozen.ChamberSnapshots
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Shell and west-edge observations, together with the final two clocks
of the masked straight chamber and its strictly earlier Pascal daughters. -/
def compactJoint : Prop :=
let E:=mkEdge
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 let B:=(Finset.range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=lip (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=neighbors a
  let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
let all (_:Point):=true
(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1
 (∀j<k,let h:=2^j;2≤h→∀o,(R o h all (2*h)).2=∅)→
 (∀p,p∉vertices (structureAt (n-1))→(neighbors (structureAt n) p).card=1→|p.1|=n∨|p.2|=n)∧
 (2≤k→∀p u,(p,u)∈(R false (2*d) all (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))∧
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (cap c) T).2=∅)

theorem compactJointProof : compactJoint := by
  let live (o : Bool) (h : ℕ) (P : Point → Bool) (t : ℕ) := (compactState o h P t).2
  have same : live=masked := by
    funext o h P t
    exact congrArg Prod.snd (compactStateEq o h P t)
  change
    let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
    let all (_:Point):=true
    (∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1
     (∀j<k,let h:=2^j;2≤h→∀o,live o h all (2*h)=∅)→
     (∀p,p∉vertices (structureAt (n-1))→(neighbors (structureAt n) p).card=1→|p.1|=n∨|p.2|=n)∧
     (2≤k→∀p u,(p,u)∈live false (2*d) all (2*d+2)→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))∧
    (∀k T:ℕ,∀c,let d:ℕ:=2^k
     8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
     (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
      2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→live false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))=∅)∧
      (2*r+2<n→live true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))=∅))→live false d (cap c) T=∅)
  rw [same]
  constructor
  · intro k
    exact (jointShellLateProof k).1
  · intro k T c
    dsimp only
    intro size base cut time daughters
    apply (jointShellLateProof k).2 T c size base cut time
    intro n near last
    apply daughters n
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

end ToothpickGrowth.Room.Frozen.ChamberSnapshots
end

theorem leafSol : OMA.R_oeis_a194433_R1_H2_R1.H1 := by
  exact ToothpickGrowth.Room.Frozen.ChamberSnapshots.compactJointProof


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

private abbrev p7_M_src (n : ℕ) : Finset OMA.S_oeis_a194433.Edge :=
  Nat.rec ∅ (fun m s => match m with
    | 0 => ({(1,0),(-1,0),(0,1),(0,-1)} : Finset OMA.S_oeis_a194433.Point).image (OMA.S_oeis_a194433.mkEdge (0,0))
    | _+1 => s ∪ p7_U s ((OMA.S_oeis_a194433.vertices s).biUnion fun v => let n := OMA.S_oeis_a194433.neighbors s v;
        if n.card = 1 then n.biUnion fun u => (OMA.S_oeis_a194433.branchDirs (v - u)).toFinset.image fun d => OMA.S_oeis_a194433.mkEdge v (v + d) else ∅)) n

private lemma p7_hM : p7_M_src = OMA.S_oeis_a194433.structureAt := by
  funext n; induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => dsimp [p7_M_src, OMA.S_oeis_a194433.structureAt, OMA.S_oeis_a194433.initialCross]; ext e; simp
    | succ r =>
      show p7_M_src (r + 1) ∪ p7_U (p7_M_src (r + 1)) (OMA.S_oeis_a194433.rawCandidates (p7_M_src (r + 1))) = OMA.S_oeis_a194433.step (OMA.S_oeis_a194433.structureAt (r + 1))
      rw [ih, p7_hU_neg]; rfl

private abbrev p7_R_src (o : Bool) (h : ℕ) (Q : OMA.S_oeis_a194433.Point → Bool) (t : ℕ) : Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge :=
  let b : ℤ := o.toNat; let m (p : OMA.S_oeis_a194433.Point) := if o then p.swap else (p.1, 2 * h - p.2)
  let q (i : ℤ) : OMA.S_oeis_a194433.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2)
  Nat.rec ((Finset.range h).biUnion (fun i => let p : OMA.S_oeis_a194433.Point := if o then ((i : ℤ), h - 1 - i) else (0, 2 * i + 1); {OMA.S_oeis_a194433.mkEdge p (p + (1, b - 1)), OMA.S_oeis_a194433.mkEdge p (p + (1 - b, 1))}) ∪
           (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {OMA.S_oeis_a194433.mkEdge p w, OMA.S_oeis_a194433.mkEdge (m p) (m w)}, ∅)
    (fun n z =>
      let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b)
      let c u v := if Q u then {OMA.S_oeis_a194433.mkEdge u v} else ∅
      let a := p7_U z.1 (z.2.biUnion (fun e => (OMA.S_oeis_a194433.branchDirs (e.1 - e.2)).toFinset.image fun v => OMA.S_oeis_a194433.mkEdge e.1 (e.1 + v)) ∪
               if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then c p g ∪ c (m p) (m g) else ∅)
      let v := (OMA.S_oeis_a194433.vertices a \ OMA.S_oeis_a194433.vertices z.1).filter fun p => Q p ∧ (OMA.S_oeis_a194433.neighbors a p).card = 1
      (z.1 ∪ a, v.biUnion fun p => (OMA.S_oeis_a194433.neighbors a p).image (p, ·))) t

private abbrev p7_R_tgt (o : Bool) (h : ℕ) (Q : OMA.S_oeis_a194433.Point → Bool) (t : ℕ) : Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge :=
  let b : ℤ := o.toNat; let m (p : OMA.S_oeis_a194433.Point) := if o then p.swap else (p.1, 2 * h - p.2)
  let lip (i : ℕ) : OMA.S_oeis_a194433.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else (i + 1, (i : ℤ) / 2)
  let pair (p q : OMA.S_oeis_a194433.Point) : Finset OMA.S_oeis_a194433.Edge := {(p, q), (m p, m q)}
  let und (s : Finset OMA.S_oeis_a194433.Edge) := s.image fun z => OMA.S_oeis_a194433.mkEdge z.1 z.2
  let U0 := (Finset.range (2 * h)).biUnion fun i => und (pair (lip i) (lip (i + 1)))
  let B0 := (Finset.range h).biUnion fun i => let p : OMA.S_oeis_a194433.Point := if o then (i, (h : ℤ) - 1 - i) else (0, 2 * i + 1); {OMA.S_oeis_a194433.mkEdge p (p + (1, b - 1)), OMA.S_oeis_a194433.mkEdge p (p + (1 - b, 1))}
  Nat.rec (motive := fun _ => Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge) (B0 ∪ U0, ∅) (fun n z =>
    let j := n + 1; let p := lip (j + o.toNat - 2)
    let J := if 3 ≤ j ∧ j ≤ 2 * h ∧ j % 2 = o.toNat then pair p (p + (b, 1 - 2 * b)) else ∅
    let a := p7_U_tgt z.1 (z.2.biUnion (fun e => (OMA.S_oeis_a194433.branchDirs (e.1 - e.2)).toFinset.image fun v => OMA.S_oeis_a194433.mkEdge e.1 (e.1 + v)) ∪ und (J.filter fun e => Q e.1))
    let N0 := OMA.S_oeis_a194433.neighbors a
    let v := (OMA.S_oeis_a194433.vertices a \ OMA.S_oeis_a194433.vertices z.1).filter fun p => Q p ∧ (N0 p).card = 1
    (z.1 ∪ a, v.biUnion fun p => (N0 p).image fun u => (p, u))) t

private lemma p7_hR : p7_R_src = p7_R_tgt := by
  funext o h Q t
  dsimp only [p7_R_src, p7_R_tgt]
  rw [p7_hU]
  let b : ℤ := o.toNat; let m (p : OMA.S_oeis_a194433.Point) := if o then p.swap else (p.1, 2 * h - p.2)
  let q (i : ℤ) : OMA.S_oeis_a194433.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2)
  let lip (i : ℕ) : OMA.S_oeis_a194433.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else (i + 1, (i : ℤ) / 2)
  have hw : (Finset.range (2 * h)).biUnion (fun i => let p := q i; let w := q (i + 1); ({OMA.S_oeis_a194433.mkEdge p w, OMA.S_oeis_a194433.mkEdge (m p) (m w)} : Finset OMA.S_oeis_a194433.Edge)) =
            (Finset.range (2 * h)).biUnion (fun i => ({(lip i, lip (i + 1)), (m (lip i), m (lip (i + 1)))} : Finset OMA.S_oeis_a194433.Edge).image fun z => OMA.S_oeis_a194433.mkEdge z.1 z.2) := by
    apply Finset.biUnion_congr rfl; intro i _
    have h1 : q i = lip i := rfl
    have h2 : q ((i : ℤ) + 1) = lip (i + 1) := by dsimp [q, lip]
    simp [h1, h2]
  have hj : ∀ n : ℕ,
      (if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then
        let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b)
        (if Q p then {OMA.S_oeis_a194433.mkEdge p g} else (∅ : Finset OMA.S_oeis_a194433.Edge)) ∪ (if Q (m p) then {OMA.S_oeis_a194433.mkEdge (m p) (m g)} else ∅)
       else ∅) =
      (((if 3 ≤ n + 1 ∧ n + 1 ≤ 2 * h ∧ (n + 1) % 2 = o.toNat then
        let p := lip (n + 1 + o.toNat - 2)
        ({(p, p + (b, 1 - 2 * b)), (m p, m (p + (b, 1 - 2 * b)))} : Finset OMA.S_oeis_a194433.Edge) else ∅).filter fun e => Q e.1).image fun z => OMA.S_oeis_a194433.mkEdge z.1 z.2) := by
    intro n
    have hc : (2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat) ↔ (3 ≤ n + 1 ∧ n + 1 ≤ 2 * h ∧ (n + 1) % 2 = o.toNat) := by omega
    by_cases hcond : 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat
    · have hp : q ((n : ℤ) + o.toNat - 1) = lip (n + 1 + o.toNat - 2) := by
        dsimp [q, lip]; have hi : ((n + 1 + o.toNat - 2 : ℕ) : ℤ) = (n : ℤ) + (o.toNat : ℤ) - 1 := by omega
        rw [hi]
      simp only [hcond, hc.mp hcond, hp]
      by_cases h1 : Q (lip (n + 1 + o.toNat - 2)) = true <;>
      by_cases h2 : Q (m (lip (n + 1 + o.toNat - 2))) = true <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
    · simp only [hcond, mt hc.mpr hcond, ↓reduceIte, Finset.filter_empty, Finset.image_empty]
  induction t with
  | zero => simp only [Nat.rec_zero, Prod.mk.injEq, and_true]; exact congrArg (_ ∪ ·) hw
  | succ n ih =>
    change _ = _
    dsimp only at ih ⊢
    rw [ih, hj n]

private def p7_P1 (E : OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Edge) (D : OMA.S_oeis_a194433.Edge → Bool) (O : OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Edge) (B : OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (V : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Point) (N : Finset OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (U : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge) (M : ℕ → Finset OMA.S_oeis_a194433.Edge) (R : Bool → ℕ → (OMA.S_oeis_a194433.Point → Bool) → ℕ → Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge) : Prop :=
  let P := OMA.S_oeis_a194433.Point; let G := OMA.S_oeis_a194433.Edge; let F : Type → Type := Finset; let W(c:ℤ)(p:P):=decide (p.1+p.2<c);(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1;(∀ j<k,let h:=2^j;2≤h→∀ o,(R o h (fun _=>true) (2*h)).2=∅)→(∀ p,p∉V (M (n-1))→(N (M n) p).card=1→|p.1|=n∨|p.2|=n)∧(2≤k→∀ p u,(p,u)∈(R false (2*d) (fun _=>true) (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))∧(∀(k T:ℕ)(c:ℤ),let d:ℕ:=2^k;8≤d→5<c→c<2*d→c+2≤T→(∀ n∈[T-1,T],∀ a i j,i&&&j=0→let h:ℕ:=2^a;let u:=2*h*i;let x:=2*h*j;let r:=u+x+h;2≤h→ r+h≤2*d→(3≤r→2*r-2<n→(R false h (fun p=>decide (x+h<u+p.2∧p.1+p.2<c-3*u-x-h+3)) (n-(2*r-2))).2=∅)∧(2*r+2<n→(R true h (W (c-3*u-3*x-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (W c) T).2=∅)

private lemma p7_h1_iff :
    p7_P1 p7_E p7_D p7_O p7_B p7_V p7_N (fun s A => let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ s ∧ k s e; f.filter (k f))
      (Nat.rec ∅ fun m s => match m with | 0 => ({(1,0),(-1,0),(0,1),(0,-1)} : Finset OMA.S_oeis_a194433.Point).image (p7_E (0,0)) | _+1 => s ∪ (let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := ((p7_V s).biUnion fun v => let n := p7_N s v; if n.card = 1 then n.biUnion fun u => (p7_B (v - u)).image fun d => p7_E v (v + d) else ∅).filter fun e => e ∉ s ∧ k s e; f.filter (k f)))
      (fun o h Q t => let b : ℤ := o.toNat; let m (p : OMA.S_oeis_a194433.Point) := if o then p.swap else (p.1, 2 * h - p.2); let q (i : ℤ) : OMA.S_oeis_a194433.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2); Nat.rec ((Finset.range h).biUnion (fun i => let p : OMA.S_oeis_a194433.Point := if o then ((i : ℤ), h - 1 - i) else (0, 2 * i + 1); {p7_E p (p + (1, b - 1)), p7_E p (p + (1 - b, 1))}) ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {p7_E p w, p7_E (m p) (m w)}, ∅) (fun n z => let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b); let c u v := if Q u then {p7_E u v} else ∅; let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun v => p7_E e.1 (e.1 + v)) ∪ if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then c p g ∪ c (m p) (m g) else ∅; let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t) ↔
    p7_P1 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_U_tgt OMA.S_oeis_a194433.structureAt p7_R_tgt := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P1 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_U p7_M_src p7_R_src ↔ _
  rw [p7_hU, p7_hM, p7_hR]
theorem OMA.solution : OMA.R_oeis_a194696_R1_H2_R1.H1 := by
  have h : OMA.R_oeis_a194433_R1_H2_R1.H1 := leafSol
  exact p7_h1_iff.mpr h
end P7Bridge
