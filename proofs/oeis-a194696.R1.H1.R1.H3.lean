import OMAReductions.R_oeis_a194696_R1_H1_R1
import Mathlib
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
Unconditional proof of `OMA.R_oeis_a194696_R1.H1.R1.H3` (ported from `oeis-a194433.R1.H1.R1.H3`).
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
theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  exact fun {n : ℕ} (hn : 1 ≤ n) => by
    cases n <;> first | omega | rfl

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

end OMA.R_oeis_a194433_R1


namespace OMA.R_oeis_a194433_R1_H1_R1
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def H3 : Prop :=
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  let room (h:ℕ) (v:Bool) :=
    let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
    let links n (f:ℕ→Point) := (Finset.range n).biUnion fun i=>pair (f i) (f (i+1))
    let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
    let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
    run (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
      if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)
  let pulse (d:ℤ) := run (({-1,1}:Finset ℤ).biUnion fun i=>
    {mkEdge (-3,i) (-2,2*i),mkEdge (-3,i) (-2,0),mkEdge (-2,2*i) (-1,i)})
    {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
    (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
  ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
    (∀ j<k, let w:=2^j; 2≤w → ∀ p q, (p,q)∈(room w true 0).1 →
      let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(room d false (2*(d-w)+2)).1) ∧
    ((8≤d → (∀ p u, (p,u)∈(room (2*d) false (2*d+2)).2 → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1))) ∧
      (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
      (∀ p u, (p,u)∈(pulse (16*b+20) (2*d-2)).2 → p.1=2*b-2 ∨ p.1+p.2=3*b-2 ∨ p.1-p.2=3*b-2) ∧
      (pulse b (2*d-4)).2=∅ ∧ (room d true (2*d)).2=∅) → ∀ v, (room (2*d) v (4*d)).2=∅)

end OMA.R_oeis_a194433_R1_H1_R1

open Bool renaming and_eq_true → 𝒶,eq_iff_iff → 𝓀,or_eq_true → 𝓌,true_eq → 𝓸,not_eq_true' → 𝓹,not_eq_true → 𝓺,and_eq_true_iff → 𝓻
open Finset renaming mem_biUnion → 𝒜,mem_filter → 𝒞,mem_singleton → 𝒢,mem_image → 𝒥,mem_union → 𝒦,mem_insert → 𝒩,mem_union_right → 𝒪,mem_range → 𝒯,mem_union_left → 𝒱,mem_image_of_mem → 𝒲,notMem_empty → 𝒴,range → 𝒷,subset_union_left → 𝒸,card_image_of_injective → 𝒹,card_eq_one → 𝒻,mem_insert_self → 𝒽,union_biUnion → 𝒾,filter_true_of_mem → 𝒿,eq_empty_iff_forall_notMem → 𝓁,empty_union → 𝓃,subset_union_right → 𝓅,ext → 𝓇,card_pos → 𝓈,biUnion_empty → 𝓉,image_union → 𝓊,mem_sdiff → 𝓋,mem_singleton_self → 𝓍,mem_insert_of_mem → 𝓏,filter_singleton → 𝓐,biUnion_congr → 𝓑,mem_Icc → 𝓖,union_empty → 𝓩,pair_comm → 𝓪,image_singleton → 𝓫,image_insert → 𝓬,filter_insert → 𝓭,ext_iff → 𝓮,empty_subset → 𝓯,Icc → 𝓰
open Int renaming toNat_of_nonneg → 𝒳
open List renaming mem_toFinset → 𝒬,range → 𝓎,not_mem_nil → 𝓓,mem_flatMap → 𝓔,mem_cons → 𝓚,toFinset_cons → 𝓱,toFinset_append → 𝓲,mem_range → 𝓳,mem_filter → 𝓴,isEmpty_iff → 𝓵,all_eq_true → 𝓶,all_cons → 𝓷
open Nat renaming pow_le_pow_right → 𝒰,exists_eq_succ_of_ne_zero → 𝒵,exists_eq_add_of_le → 𝓂,add_assoc → 𝓆,mul_comm → 𝓒,succ_ne_zero → 𝓗,le_induction → 𝓘,testBit_or → 𝓙,zero_mul → 𝓛,zero_add → 𝓜,succ_mul → 𝓠,le_of_lt → 𝓢,cast_sub → 𝓣,cast_pow → 𝓥,cast_one → 𝓦,cast_add → 𝓧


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

noncomputable section
namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def Blocked (S : Finset Edge) (e : Edge) : Prop := isDiag e=true ∧ oppDiag e∈S
end ToothpickGrowth.Room
end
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
    · simp only [𝓧           ,𝓦           ,if_pos cap]
      have inside (q : ℤ) (dist : -1 ≤ q-y ∧ q-y ≤ 1) : (t:ℤ)+|q|<R := by
        rw [abs_eq_max_neg] at cap ⊢; omega
      by_cases even : t%2=0
      · rw [if_pos even,ih,ih,if_pos (inside _ (by omega)),if_pos (inside _ (by omega))]
        have clock : (t+1+1)/2+1=((t+1)/2+1)+1 := by omega
        rw [clock]; rfl
      · rw [if_neg even,ih,if_pos (inside _ (by omega))]
        have clock : (t+1+1)/2+1=(t+1)/2+1 := by omega
        rw [clock]
    · simp only [𝓧           ,𝓦           ,if_neg cap]

private theorem DiamondFrontFacts.pascalStep (t : ℕ) (y : ℤ) : pascal (t+1) y=pascal t (y-1)+pascal t (y+1) := rfl

/-- Frobenius dilation of the binary Pascal profile at each supported site. -/
theorem scaledAt (b m : ℕ) (z : ℤ) :
    pascal (m*2^b) ((2:ℤ)^b*z)=pascal m z := by
  induction m generalizing z with
  | zero =>
    simp only [𝓛           ]
    change (if (2:ℤ)^b*z=0 then 1 else 0)=(if z=0 then 1 else 0)
    have nz : (2:ℤ)^b≠0 := by positivity
    simp [nz]
  | succ m ih =>
    rw [𝓠           ,OMA.R_oeis_a194433_R1.power_step pascal pascalStep]
    rw [show (2:ℤ)^b*z-2^b=(2:ℤ)^b*(z-1) by ring,show (2:ℤ)^b*z+2^b=(2:ℤ)^b*(z+1) by ring,ih,ih]
    rfl

theorem scaledSupport (b m : ℕ) (y : ℤ) (nonzero : pascal (m*2^b) y≠0) :
    (2:ℤ)^b ∣ y := by
  induction m generalizing y with
  | zero =>
    rw [𝓛           ] at nonzero
    change (if y=0 then (1:ZMod 2) else 0)≠0 at nonzero
    by_cases zero : y=0
    · rw [zero]; exact dvd_zero _
    · simp [zero] at nonzero
  | succ m ih =>
    rw [𝓠           ,OMA.R_oeis_a194433_R1.power_step pascal pascalStep] at nonzero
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

def cell (p q : ℕ) : ZMod 2 := pascal (p+q) ((p:ℤ)-q)
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room
namespace FencesFacts
end FencesFacts
open FencesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem FencesFacts.nextContains (t : ℕ) : structureAt t ⊆ structureAt (t+1) := by
  cases t with
  | zero => exact 𝓯                   _
  | succ t => rw [structure_next (by omega : 1 ≤ t+1)]; exact 𝒸                       

theorem histories {i j : ℕ} (time : i≤j) : structureAt i ⊆ structureAt j := by
  induction j, time using 𝓘                with
  | base => exact fun _ h => h
  | succ j _ ih => exact ih.trans (nextContains j)
def Adjacent (p w : Point) : Prop := -1≤p.1-w.1 ∧ p.1-w.1≤1 ∧ -1≤p.2-w.2 ∧ p.2-w.2≤1
end ToothpickGrowth.Room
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
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def tips (n : ℕ) : Finset Point :=
  ((vertices (structureAt n)) \ (vertices (structureAt (n-1)))).filter fun p => (neighbors (structureAt n) p).card=1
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
theorem occupiedMono {s t : ℕ} (le : s ≤ t) : vertices (structureAt s) ⊆ vertices (structureAt t) := by
  intro p hp
  obtain ⟨e,edge,h⟩ := 𝒜.mp                  hp
  exact 𝒜.mpr                  ⟨e,histories le edge,h⟩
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
  (𝒷            H).biUnion fun i =>
    let y : ℤ := 2*(i:ℤ)+1
    {mkEdge (0,y) (1,y-1),mkEdge (0,y) (1,y+1)}

def sideLip (H : ℕ) (upper : Bool) (i : ℕ) : Point :=
  ((i:ℤ)+1,if upper then 2*(H:ℤ)-(i:ℤ)/2 else (i:ℤ)/2)

def axialRoofs (H : ℕ) : Finset Edge :=
  (𝒷            (2*H)).biUnion fun i =>
    {mkEdge (sideLip H false i) (sideLip H false (i+1)),
     mkEdge (sideLip H true i) (sideLip H true (i+1))}

def axialJets (H t : ℕ) : Finset (Point × Point) :=
  if 4≤t ∧ t≤2*H ∧ t%2=0 then
    let d : ℤ := (t:ℤ)/2-1
    let x : ℤ := (t:ℤ)-1
    {((x,d),(x,d+1)),((x,2*(H:ℤ)-d),(x,2*(H:ℤ)-d-1))}
  else ∅

def obRear (H : ℕ) : Finset Edge :=
  (𝒷            H).biUnion fun i =>
    let q : Point := ((i:ℤ),(H:ℤ)-1-i)
    {mkEdge q (q.1+1,q.2),mkEdge q (q.1,q.2+1)}

def obLip (H i : ℕ) : Point := (i,(H:ℤ)+((i:ℤ)+1)/2)

def obRoofs (H : ℕ) : Finset Edge :=
  (𝒷            (2*H)).biUnion fun i =>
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
  simp only [arrivals,𝒜                 ,𝒞                ,𝓋               ,𝒥               ,
    Prod.mk.injEq]
  constructor
  · rintro ⟨v,⟨⟨_,old⟩,ok,one⟩,w,mem,rfl,rfl⟩
    exact ⟨old,ok,one,mem⟩
  · rintro ⟨old,ok,one,mem⟩
    exact ⟨p,⟨⟨(OMA.R_oeis_a194433_R1.vertex_iff _ _).mpr ⟨u,mem⟩,old⟩,ok,one⟩,u,mem,rfl,rfl⟩

end ToothpickGrowth.Room.Frozen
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
  by_cases h : x=X <;> apply 𝓀.mpr               <;> simp [isDiag,refl,point,h]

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
    simp [star es,𝒥               ]
  rw [image,𝒹                             ]; exact fun _ _ h => pointInj.mp h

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
  obtain ⟨b,turn,rfl⟩ := 𝒥.mp                h
  rw [reflMk]
  apply 𝒥.mpr               
  refine ⟨(b.1,-b.2),𝒬.mpr                 ?_,?_⟩
  · have dy : (point H p).2-(point H u).2= -(p.2-u.2) := by dsimp [point]; omega
    rw [dy]; exact direction (𝒬.mp                 turn)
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
    rcases 𝒦.mp                h with dyn|jet
    · obtain ⟨⟨p,u⟩,pair,branch⟩ := 𝒜.mp                  dyn
      exact 𝒱                     _ (𝒜.mpr                 
        ⟨(point H p,point H u),(live p u).mpr pair,branchForward H branch⟩)
    · exact 𝒪                      _ ((g.jets t e).mpr jet)
  exact fun e => ⟨fun h => by simpa using keep h,keep⟩

theorem addSym {H : ℤ} {s : Script} (g : Symmetric H s) (t : ℕ) {z : State}
    (history : Edges H z.edges) (live : Records H z.live) : Edges H (accepted s t z) := by
  have raw := rawSym g t live
  have same : Edges H (free s t z) := by
    intro e; unfold free
    rw [𝒞                ,𝒞                ,raw,g.allowsEdge,history,reflDiag,←reflOpp,history]
  intro e; unfold accepted; rw [𝒞                ,𝒞                ,same,reflDiag,←reflOpp,same]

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
      rw [𝒦               ,𝒦               ,ih.1,added]
    · intro p u
      change (point H p,point H u)∈arrivals s z.edges a ↔ (p,u)∈arrivals s z.edges a
      rw [memArrivals,memArrivals,vertex ih.1,g.allowed,degree added,star added]

end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.Mirror
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
theorem acceptedOffer {s : Script} {t : ℕ} {z : State} {e : Edge} (m : e∈accepted s t z) :
    e∈offers s t z := (𝒞.mp                 (𝒞.mp                 m).1).1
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
  obtain ⟨b,mem,eq⟩:=𝒥.mp                m
  have walk:=𝒬.mp                 mem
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
      rcases 𝒦.mp                (acceptedOffer hit) with raw|jet
      · obtain ⟨⟨p,u⟩,tip,br⟩:=𝒜.mp                  raw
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
    obtain ⟨v,only⟩ := 𝒻.mp                  one
    have same : point H u=u := by
      rw [only,𝒢                   ] at pair mirror; exact mirror.trans pair.symm
    have uy : u.2=H := by have h:=congrArg Prod.snd same; dsimp [point] at h; omega
    obtain ⟨e,hit,ends⟩ := (neighbor_iff _ _ _).mp pair
    have line : e.1.2=H ∧ e.2.2=H := by
      rcases ends with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> omega
    have free := (𝒞.mp                 hit).1
    have offer := (𝒞.mp                 free).1
    rcases 𝒦.mp                offer with dyn|jet
    · obtain ⟨⟨w,r⟩,prev,branch⟩ := 𝒜.mp                  dyn
      obtain ⟨b,_,rfl⟩ := 𝒥.mp                branch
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
  obtain ⟨b,mem,rfl⟩ := 𝒥.mp                m
  rw [visibleMk] at look
  have bd := direction_bounds shape (𝒬.mp                 mem)
  dsimp at look; omega

private theorem HorizontalHalfFacts.offersFit {H : ℤ} {s : Script} {g l : State} (f : Fits H g l)
    (off : NoAxis H g.live) (short : Mirror.ShortLive g.live) (t : ℕ) {e} (vis : visible H e) :
    e∈offers (half H s) t l ↔ e∈offers s t g := by
  simp only [offers,𝒦               ,𝒜                 ,half,𝒞                ,vis,and_true]
  apply or_congr_left
  constructor
  · rintro ⟨⟨p,u⟩,tip,branch⟩; exact ⟨(p,u),((f.live p u).mp tip).2,branch⟩
  · rintro ⟨⟨p,u⟩,tip,branch⟩
    exact ⟨(p,u),(f.live p u).mpr ⟨branchDrop branch vis (short p u tip) (off p u tip),tip⟩,branch⟩

private theorem HorizontalHalfFacts.acceptFit {H : ℤ} {s : Script} {g l : State} (f : Fits H g l)
    (off : NoAxis H g.live) (short : Mirror.ShortLive g.live) (t : ℕ) {e} (vis : visible H e) :
    e∈accepted (half H s) t l ↔ e∈accepted s t g := by
  have free' {q : Edge} (look : visible H q) : q∈free (half H s) t l ↔ q∈free s t g := by
    unfold free; rw [𝒞                ,𝒞                ,offersFit f off short t look,f.edges _ look,
      f.edges _ ((visibleOpp H q).mpr look)]; rfl
  unfold accepted; rw [𝒞                ,𝒞                ,free' vis,free' ((visibleOpp H e).mpr vis)]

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
    exact ⟨fun _ _ => Iff.rfl,fun p u => by change _∈s.seeds.filter _ ↔ _; rw [𝒞                ]; exact and_comm⟩
  | succ t ih =>
    let g := run s t
    let l := run (half H s) t
    have A (e : Edge) (look : visible H e) := acceptFit (s:=s) ih (noAxis symm seed jets t)
      (Mirror.shortRun unitSeed unitJet t) (t+1) look
    constructor
    · intro e look
      change e∈l.edges∪accepted _ _ _ ↔ e∈g.edges∪accepted _ _ _
      rw [𝒦               ,𝒦               ,ih.edges _ look,A _ look]
    · intro p u
      change (p,u)∈arrivals (half H s) l.edges _ ↔ _ ∧ (p,u)∈arrivals s g.edges _
      rw [memArrivals,memArrivals]; by_cases pos : p.2<H
      · have old := stars ih.edges pos; have new' := stars A pos
        rw [vertex_iff,vertex_iff,old,new']; simp [half,pos,g]
      · simp [half,pos]
end ToothpickGrowth.Room.Frozen.Horizontal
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

/-- At the half-size reset the near mirror cancels all but three contiguous
sites of the alternating oblique wall. B is the quarter-width. -/
theorem resetTriple (k : ℕ) (kp : 2 ≤ k) (z : ℤ) :
    let B : ℕ := 2^k
    slantFront (4*(B:ℤ)-2) (2*B-2) z≠0 ↔
      z=(B:ℤ)-6 ∨ z=(B:ℤ)-4 ∨ z=(B:ℤ)-2 := by
  let B : ℕ := 2^k
  have big : 4 ≤ B := by
    change (2:ℕ)^2 ≤ 2^k
    exact 𝒰                    (by decide) kp
  obtain ⟨l,kl⟩ := 𝒵                             (by omega : k≠0)
  have even : (B:ℤ)%2=0 := by dsimp [B]; rw [kl,pow_succ]; omega
  have cast : (B:ℤ)=(2:ℤ)^k := by simp [B]
  change slantFront (4*(B:ℤ)-2) (2*B-2) z≠0 ↔ _
  rw [slantClosed,if_pos (by unfold supportSum; omega),show (2*B-2)/2=B-1 by omega,halfLineReflection]
  change (if -4<z then pascal (2^k-1) (z+1)+pascal (2^k-1) (z+7) else 0)≠0 ↔ _
  rw [fullPascal,fullPascal]
  unfold supported
  rw [←cast]
  have cancel : (1:ZMod 2)+1=0 := by decide
  change (if -4<z then
    (if -(B:ℤ)<z+1 ∧ z+1<(B:ℤ) ∧ (z+1+(B:ℤ)-1)%2=0 then 1 else 0)+
    (if -(B:ℤ)<z+7 ∧ z+7<(B:ℤ) ∧ (z+7+(B:ℤ)-1)%2=0 then 1 else 0) else (0:ZMod 2))≠0 ↔
    z=(B:ℤ)-6 ∨ z=(B:ℤ)-4 ∨ z=(B:ℤ)-2
  have indicators (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P then (1:ZMod 2) else 0)+(if Q then 1 else 0)≠0 ↔
        (P ∧ ¬Q) ∨ (¬P ∧ Q) := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq] <;> decide
  by_cases h : -4<z
  · rw [if_pos h,indicators]
    omega
  · rw [if_neg h]
    constructor
    · intro impossible; exact (impossible rfl).elim
    · intro valid; omega
end ToothpickGrowth.Room.Diamond
end

section

namespace ToothpickGrowth.Room.VBack
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Diamond

/-- One step earlier than the full alternating Pascal interval, the nonzero
entries form one residue class modulo four. Here H=2*2^k. -/
theorem penultimate (k : ℕ) (kp : 1≤k) (w : ℤ) :
    pascal (2*2^k-2) w =
      if -(2*(2:ℤ)^k)<w ∧ w<2*(2:ℤ)^k ∧ w%4=2 then 1 else 0 := by
  have big : 0<(2:ℕ)^k := by positivity
  obtain ⟨j,jk⟩ := 𝒵                             (by omega : k≠0)
  have parity : (2:ℤ)^k%2=0 := by rw [jk,pow_succ]; omega
  have norm : 2*2^k-2=(2^k-1)*2^1 := by omega
  rw [norm]
  by_cases even : 2∣w
  · obtain ⟨v,rfl⟩ := even
    rw [show (2:ℤ)*v=(2:ℤ)^1*v by simp,scaledAt,fullPascal]
    simp only [pow_one]
    have cond : supported ((2:ℤ)^k) v ↔
        -(2*(2:ℤ)^k)<2*v ∧ 2*v<2*(2:ℤ)^k ∧ (2*v)%4=2 := by unfold supported; omega
    simp only [cond]
  · have zero : pascal ((2^k-1)*2^1) w=0 := by
      by_contra nz
      exact even (by simpa using scaledSupport 1 (2^k-1) w nz)
    rw [zero,if_neg (by omega)]

/-- Last diagonal tick of the large V-room slant front. Apart from the
mirror elbow z=H-1, the only missing elbow on the separating staircase
is z=H-5. The next two live cardinal arrivals straddle it. -/
theorem elbowProfile (k : ℕ) (kp : 2≤k) (z : ℤ) :
    halfLine (2*2^k-2) z≠0 ↔
      (-3≤z ∧ z≤2*(2:ℤ)^k-7 ∧ z%2=1) ∨ z=2*(2:ℤ)^k-3 := by
  let P : ℤ := (2:ℤ)^k
  have big : 4 ≤ P := by dsimp [P]; exact_mod_cast (𝒰                    (by decide : 0<2) kp)
  obtain ⟨j,jk⟩ := 𝓂                       kp
  have four : P%4=0 := by dsimp [P]; rw [jk,pow_add]; change (4*(2:ℤ)^j)%4=0; omega
  change halfLine (2*2^k-2) z≠0 ↔ _
  rw [halfLineReflection]
  unfold reflected
  rw [penultimate k (by omega),penultimate k (by omega)]
  change (if -4<z then (if -(2*P)<z+1 ∧ z+1<2*P ∧ (z+1)%4=2 then 1 else 0)+
    (if -(2*P)<z+7 ∧ z+7<2*P ∧ (z+7)%4=2 then 1 else 0) else (0:ZMod 2))≠0 ↔ _
  have one : (1:ZMod 2)≠0 := by decide
  have two : (1:ZMod 2)+1=0 := by decide
  change _ ↔ (-3≤z ∧ z≤2*P-7 ∧ z%2=1) ∨ z=2*P-3
  have xor (A B : Prop) [Decidable A] [Decidable B] :
      (if A then (1:ZMod 2) else 0)+(if B then 1 else 0)≠0 ↔
      ((A ∧ ¬B) ∨ (¬A ∧ B)) := by
    by_cases a : A <;> by_cases b : B <;> simp [a,b] <;> decide
  by_cases halo : -4<z
  · rw [if_pos halo,xor]; omega
  · rw [if_neg halo]; constructor
    · intro absurd; exact (absurd rfl).elim
    · intro active; omega
def near (p : Point) : ℤ := p.1-|p.2|
def far (p : Point) : ℤ := p.1+|p.2|
def pocket (H : ℤ) (p : Point) : Prop := -4<near p ∧ far p<H-2

/-- Old vertices on the original cardinal back and on the two most recent
layers of the moving front. The only unoccupied jumping elbow has |Y|=2. -/
def installed (H : ℤ) (p : Point) : Prop :=
  (H-2≤far p ∧ far p≤H-1) ∨
  near p= -4 ∧ far p<H-2 ∨
  near p= -5 ∧ far p<H-2 ∧ p.2≠0 ∧ |p.2|≠2

def seals : Finset Edge :=
  {mkEdge (-3,1) (-2,2),mkEdge (-3,-1) (-2,-2)}

/-- No exterior source can even send an edge to an interior vertex once
the old rows and the two sealing diagonals have been installed. -/
theorem isolated (H : ℤ) (p q : Point) (outside : ¬pocket H p) (inside : pocket H q)
    (adj : Adjacent p q) : installed H p ∨ Blocked seals (mkEdge p q) := by
  by_cases old : installed H p
  · exact Or.inl old
  right
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [pocket,near,far,installed,Adjacent] at outside inside old adj
  have e : (x= -3 ∧ y=2 ∧ u= -2 ∧ v=1) ∨ (x= -3 ∧ y= -2 ∧ u= -2 ∧ v= -1) := by
    simp only [abs_eq_max_neg] at inside outside old
    omega
  rcases e with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    constructor <;> first | decide | rw [opp_mk]; simp [seals]

end ToothpickGrowth.Room.VBack
end

section

namespace ToothpickGrowth.Room.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def vRank (H : ℤ) (p : Point) : ℤ := p.1+min p.2 (2*H-p.2)

/-- The two installed cardinal layers at relative V-ranks 1 and 2 seal
the whole forward axial region; the old mirror elbow at rank 1 is optional. -/
theorem axialNoEntry (H : ℤ) (p q : Point) (outside : vRank H p≤2)
    (inside : 2<vRank H q) (central : 0<q.2 ∧ q.2<2*H) (adj : Adjacent p q) :
    (0≤p.2 ∧ p.2≤2*H) ∧ 1≤vRank H p ∧ vRank H p≤2 ∧ (vRank H p=2 ∨ p.2≠H) := by
  unfold vRank at *
  unfold Adjacent at adj
  omega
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
def vRear (H : ℕ) : Finset Edge :=
  (𝒷            H).biUnion fun j =>
    let y : ℤ := j
    let a : Point := (1-y,y)
    let b : Point := (1-y,y+1)
    let c : Point := (-y,y+1)
    let mir (p : Point) : Point := (p.1,2*(H:ℤ)-p.2)
    if j+1<H then {mkEdge a b,mkEdge b c,mkEdge (mir a) (mir b),mkEdge (mir b) (mir c)}
    else {mkEdge a b,mkEdge (mir a) (mir b)}
end ToothpickGrowth.Room.Frozen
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
  obtain ⟨i,idx,mem⟩ := 𝒜.mp                  m
  have lt := 𝒯.mp                idx
  let j := H-1-i
  have back : (j:ℤ)=(H:ℤ)-1-i := by dsimp [j]; omega
  apply 𝒜.mpr                 
  refine ⟨j,𝒯.mpr                (by dsimp [j]; omega),?_⟩
  simp only [𝒩                ,𝒢                   ] at mem ⊢
  rcases mem with rfl|rfl
  · right; rw [reflMk,back]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega
  · left; rw [reflMk,back]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega

theorem vRearSym (H : ℕ) : Edges H (vRear H) := by
  apply closed
  intro e m
  obtain ⟨i,idx,mem⟩ := 𝒜.mp                  m
  apply 𝒜.mpr                 
  refine ⟨i,idx,?_⟩
  dsimp only at mem ⊢
  split at mem <;> rename_i h <;> simp only [h,if_true,if_false] <;>
    simp only [𝒩                ,𝒢                   ] at mem ⊢
  · rcases mem with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inl (reflMk _ _ _)))
    · exact Or.inr (Or.inr (Or.inr (reflMk _ _ _)))
    · left; rw [reflMk]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega
    · right; left; rw [reflMk]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega
  · rcases mem with rfl|rfl
    · right; exact reflMk _ _ _
    · left; rw [reflMk]; congr 1 <;> apply Prod.ext <;> dsimp [point] <;> omega

@[simp] theorem lipLo (H i : ℕ) : point H (sideLip H false i)=sideLip H true i := rfl
@[simp] theorem lipHi (H i : ℕ) : point H (sideLip H true i)=sideLip H false i := by
  rw [←lipLo,point2]

theorem roofsSym (H : ℕ) : Edges H (axialRoofs H) := by
  apply closed
  intro e m
  obtain ⟨i,idx,mem⟩ := 𝒜.mp                  m
  apply 𝒜.mpr                 
  refine ⟨i,idx,?_⟩
  simp only [𝒩                ,𝒢                   ] at mem ⊢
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
  walls := by intro e; simp only [standard,𝒦               ,back e,roofsSym H e]
  jets t := by
    change Edges H (unoriented (axialJets H t))
    rw [jetsPair]; split
    · apply closed; intro e m
      simp only [𝒩                ,𝒢                   ] at m ⊢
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
    constructor <;> intro e m <;> rcases 𝒩.mp                 m with rfl|m
    · rw [a,b]; dsimp; omega
    · obtain rfl := 𝒢.mp                    m
      rw [flip,a,b]; dsimp [point]; omega
    · rw [a,b]; dsimp [Adjacent]; omega
    · obtain rfl := 𝒢.mp                    m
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
    simp only [𝒞                ,𝒩                ,𝒢                   ]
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
  (𝒷            (2*h)).image fun i => mkEdge (sideLip h false i) (sideLip h false (i+1))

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
    simp only [𝒢                   ] at jet
    subst e
    apply pairBound <;> simp [siteBound,heading,ok.2.2.1] <;> omega
  · simp at jet

def TipBound (t : ℕ) (p u : Point) : Prop :=
  siteBound t p ∧ heading t (p.1-u.1) (p.2-u.2)

theorem currentEdges {h c t z} (tips : ∀ p u, (p,u)∈z.live → TipBound t p u)
    {e} (he : e∈accepted (oneSide h c) (t+1) z) : segmentBound (t+1) e := by
  obtain ⟨hf,_⟩:=𝒞.mp                 he
  obtain ⟨sup,_⟩:=𝒞.mp                 hf
  rcases 𝒦.mp                sup with seed|jet
  · obtain ⟨⟨p,u⟩,mem,branch⟩:=𝒜.mp                  seed
    obtain ⟨b,hb,rfl⟩:=𝒥.mp                branch
    obtain ⟨bound,old⟩:=tips p u mem
    have hd:=nextDirection old (𝒬.mp                 hb)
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
    rcases 𝒦.mp                he with old|new
    · obtain ⟨a,b⟩:=ih old; exact ⟨monotoneBound a,monotoneBound b⟩
    · obtain ⟨a,b,_⟩:=currentEdges (allTips h c t) new; exact ⟨a,b⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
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
    obtain ⟨i,lt,mem⟩ := 𝒜.mp                  roof
    rcases 𝒩.mp                 mem with eq|eq
    · exact 𝒥.mpr                ⟨i,lt,eq.symm⟩
    · obtain rfl := 𝒢.mp                    eq
      rw [visibleMk] at vis
      have idx := 𝒯.mp                lt
      dsimp [sideLip] at vis; omega
  · intro roof
    obtain ⟨i,lt,rfl⟩ := 𝒥.mp                roof
    exact 𝒜.mpr                  ⟨i,lt,𝒽                      ..⟩

private theorem LowerPhaseFacts.visibleVertex {H : ℤ} {A B : Finset Edge}
    (same : ∀ e, visible H e → (e∈A ↔ e∈B)) {p : Point} (inside : p.2<H) :
    p∈vertices A ↔ p∈vertices B := by
  simp only [vertices,𝒜                 ,𝒩                ,𝒢                   ]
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
      simp only [𝒦               ,oldRoofs vis]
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
      rcases 𝒦.mp                offer with d|j
      · obtain ⟨⟨p,u⟩,mem,branch⟩ := 𝒜.mp                  d
        obtain ⟨v,_,rfl⟩ := 𝒥.mp                branch
        exact visibleMk.mpr (Or.inl (inside mem))
      · change e∈(lower H rear).jetsAt (t+1) at j
        rw [lowerJets] at j; unfold lowJets at j; split at j
        · obtain rfl := 𝒢.mp                    j
          rw [lowEdge,visibleMk]; dsimp; omega
        · simp at j
    have freeEq : free b (t+1) l=free a (t+1) g := by
      ext e
      by_cases h : e∈offers a (t+1) g
      · have v := seen h
        simp only [free,𝒞                ,raws,f.edges _ v,f.edges _ ((visibleOpp _ _).mpr v)]
        rfl
      · simp [free,raws,h]
    have adds : accepted b (t+1) l=accepted a (t+1) g := by unfold accepted; rw [freeEq]
    constructor
    · intro e v
      change e∈l.edges∪accepted b (t+1) l ↔ e∈g.edges∪accepted a (t+1) g
      rw [𝒦               ,𝒦               ,f.edges _ v,adds]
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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace AxialColorsFacts
end AxialColorsFacts
open AxialColorsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def color (t : ℕ) (p : Point) : Prop :=
  (p.1+p.2)%2=(((t:ℤ)/2)+1)%2

theorem bothVertices {F : Finset Edge} {p q} (he : mkEdge p q∈F) :
    p∈vertices F ∧ q∈vertices F := by
  constructor <;> apply 𝒜.mpr                  <;> refine ⟨_,he,?_⟩ <;>
    rcases mk_cases p q with eq|eq <;> simp [eq]

theorem wallsRemain (s : Script) (t : ℕ) : s.walls⊆(run s t).edges := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans 𝒸                       

theorem liveOld {s : Script} (empty : s.seeds=∅) {t : ℕ} {p u}
    (hl : (p,u)∈(run s t).live) : p∈vertices (run s t).edges := by
  cases t with
  | zero => simp [run,initial,empty] at hl
  | succ t =>
    obtain ⟨_,_,_,nbr⟩:=memArrivals.mp hl
    apply (vertex_iff _ _).mpr
    obtain ⟨ed,he,ep⟩:=(neighbor_iff _ _ _).mp nbr
    exact ⟨u,(neighbor_iff _ _ _).mpr ⟨ed,𝒪                      _ he,ep⟩⟩

theorem jetSource {h t : ℕ} (start : 4≤t) (end_ : t≤2*h) :
    ((t:ℤ)-1,(t:ℤ)/2-1)∈vertices (oneSide h c).walls := by
  have he : mkEdge (sideLip h false (t-2)) (sideLip h false ((t-2)+1))∈oneRoof h :=
    𝒥.mpr                ⟨t-2,𝒯.mpr                (by omega),rfl⟩
  have ev:= (bothVertices (F:=(oneSide h c).walls) (𝒪                      _ he)).1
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
  rcases 𝒦.mp                he with seed|jet
  · obtain ⟨⟨p,u⟩,mem,branch⟩:=𝒜.mp                  seed
    obtain ⟨b,hb,rfl⟩:=𝒥.mp                branch
    have old:=colors _ _ mem
    have dir:=(allTips h c t _ _ mem).2
    have next := nextDirection dir (𝒬.mp                 hb)
    exact ⟨p,p+b,rfl,liveOld (s:=oneSide h c) rfl mem,(allTips h c t _ _ mem).1.2,old,colorStep old next,by simpa using next⟩
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet
    split at jet
    · rename_i ok
      simp only [𝒢                   ] at jet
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
    obtain ⟨hf,_⟩:=𝒞.mp                 mem
    obtain ⟨raw,_⟩:=𝒞.mp                 hf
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
  simp only [accepted,𝒞                ,and_iff_left_iff_imp]
  intro mem bad
  exact noCross bad.1 (𝒞.mp                 mem).1 (𝒞.mp                 bad.2).1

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
  rcases 𝒦.mp                wall with back|roof
  · left
    obtain ⟨i,_,mem⟩:=𝒜.mp                  back
    simp only [𝒩                ,𝒢                   ] at mem
    rcases mem with rfl|rfl <;>
      apply unordered (P:=fun p q => p.1≤1 ∧ q.1≤1) (fun _ _ h => h.symm) <;> norm_num
  · right
    obtain ⟨i,_,rfl⟩:=𝒥.mp                roof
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
  · exact fun he => (𝒞.mp                 he).1
  · exact fun raw => 𝒞.mpr                 ⟨raw,rfl,fresh,fun hx => clear hx.2⟩

/-- The incoming endpoint of a north/sum extremizer sits on or below
both supporting lines from the preceding tick. -/
theorem oldEnd {h t : ℕ} {c : ℤ} {p u : Point} (hl : (p,u)∈(run (oneSide h c) (t+1)).live) :
    u.2≤(t:ℤ)-2 ∧ u.1+u.2≤(t:ℤ)+((t:ℤ)+1)/2-1 := by
  obtain ⟨absent,_,_,nbr⟩:=memArrivals.mp hl
  obtain ⟨e,mem,ends⟩:=(neighbor_iff _ _ _).mp nbr
  obtain ⟨hf,_⟩:=𝒞.mp                 mem
  obtain ⟨raw,_⟩:=𝒞.mp                 hf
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
      simp only [slantSteps,if_pos ev,𝒢                   ] at inc
      have hx:=congrArg Prod.fst inc
      have hy:=congrArg Prod.snd inc
      change p.1-u.1=1 at hx; change p.2-u.2=1 at hy
      simpa [branchDirs,hx,hy,slantSteps,od] using want
    · have od : (t+1)%2=0 := by omega
      simp only [slantSteps,if_neg ev,𝒩                ,𝒢                   ] at inc
      simp only [slantSteps,if_pos od,𝒢                   ] at want
      subst b
      rcases inc with inc|inc <;> have hx:=congrArg Prod.fst inc <;> have hy:=congrArg Prod.snd inc <;>
        dsimp at hx hy <;> simp [branchDirs,hx,hy]

private theorem SlantGasketFacts.canonicalLocal {h : ℕ} {c : ℤ} {t} {e}
    (he : e∈(run (oneSide h c) t).edges) : mkEdge e.1 e.2=e := by
  induction t with
  | zero =>
    rcases 𝒦.mp                he with rear|roof
    · obtain ⟨_,_,m⟩:=𝒜.mp                  rear
      simp only [𝒩                ,𝒢                   ] at m
      rcases m with rfl|rfl <;> exact canon_mk _ _
    · obtain ⟨_,_,rfl⟩:=𝒥.mp                roof
      exact canon_mk _ _
  | succ t ih =>
    rcases 𝒦.mp                he with old|new
    · exact ih old
    · obtain ⟨hf,_⟩:=𝒞.mp                 new
      obtain ⟨raw,_⟩:=𝒞.mp                 hf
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
  · exact fun he => (𝒞.mp                 he).1
  · intro raw
    have empty:= @slantVacant h t c q (by rw [high]; exact strictLevel _) right above
    obtain ⟨p,v,eq,old,bnd,_,_,dir⟩:=offerOrigin (liveColor h c t) raw
    rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have step:=(maximalHeading dir bnd.2 high).2
      apply 𝒞.mpr                
      refine ⟨raw,rfl,fun oldEdge => empty (bothVertices oldEdge).2,?_⟩
      rintro ⟨diag,opp⟩
      rw [opp_mk] at opp
      have alt:=oldSegment opp
      unfold onLip siteBound at alt; dsimp at alt
      rw [diag_mk] at diag
      simp at diag
      by_cases ev : t%2=0
      · simp only [slantSteps,if_pos ev,𝒢                   ] at step
        have dx:=congrArg Prod.fst step
        have dy:=congrArg Prod.snd step
        dsimp at dx dy
        unfold level at high
        omega
      · simp only [slantSteps,if_neg ev,𝒩                ,𝒢                   ] at step
        rcases step with h'|h' <;> have dx:=congrArg Prod.fst h' <;> have dy:=congrArg Prod.snd h' <;>
          dsimp at dx dy <;> omega
    · exact False.elim (empty old)

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace LowerEnvelopeFacts
end LowerEnvelopeFacts
open LowerEnvelopeFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber

def support (t : ℕ) (p : Point) : Prop :=
  siteBound t p ∧ 7-(t:ℤ)≤p.1 ∧ p.2-p.1≤level t-6

structure Envelope (H : ℕ) (rear : Finset Edge) (t : ℕ) : Prop where
  live (p u : Point) (hit : (p,u)∈(run (lower H rear) t).live) :
    support t p ∧ color t p
  history (e : Edge) (hit : e∈(run (lower H rear) t).edges) :
    e∈(lower H rear).walls ∨ support t e.1 ∧ support t e.2

structure Arrow (H : ℕ) (rear : Finset Edge) (t : ℕ) (p q : Point) : Prop where
  origin : p∈vertices (run (lower H rear) t).edges
  prev : p.2≤(t:ℤ)-2 ∧ p.1+p.2≤level t ∧ p.2-p.1≤level t-6
  sourceBound : support (t+1) p
  destBound : support (t+1) q
  sourceColor : color t p
  destColor : color (t+1) q
  head : heading (t+1) (q.1-p.1) (q.2-p.2)

private theorem LowerEnvelopeFacts.larger {t : ℕ} {p : Point} (s : support t p) : support (t+1) p := by
  unfold support siteBound level at *; push_cast; omega

private theorem LowerEnvelopeFacts.nozzleOld (H t : ℕ) (rear : Finset Edge) (age : 4≤t) (size : t≤2*H) :
    ((t:ℤ)-1,(t:ℤ)/2-1)∈vertices (lower H rear).walls := by
  have roof : mkEdge (sideLip H false (t-2)) (sideLip H false ((t-2)+1))∈oneRoof H :=
    𝒥.mpr                ⟨t-2,𝒯.mpr                (by omega),rfl⟩
  have v := (bothVertices (F:=(lower H rear).walls) (𝒪                      _ roof)).1
  have atP : sideLip H false (t-2)=((t:ℤ)-1,(t:ℤ)/2-1) := by
    apply Prod.ext <;> dsimp [sideLip] <;> omega
  rwa [atP] at v

theorem arrowOfEnvelope {H t : ℕ} {rear : Finset Edge} (env : Envelope H rear t) {e : Edge}
    (off : e∈offers (lower H rear) (t+1) (run (lower H rear) t)) :
    ∃ p q, e=mkEdge p q ∧ Arrow H rear t p q := by
  rcases 𝒦.mp                off with d|j
  · obtain ⟨⟨p,u⟩,m,b⟩ := 𝒜.mp                  d
    obtain ⟨v,bv,rfl⟩ := 𝒥.mp                b
    obtain ⟨s,c⟩ := env.live p u m
    have hd := nextDirection (lowerTips H rear t p u m).2 (𝒬.mp                 bv)
    refine ⟨p,p+v,rfl,liveOld (s:=lower H rear) rfl m,⟨s.1.2.1,s.1.2.2,s.2.2⟩,larger s,?_,c,?_,by simpa using hd⟩
    · unfold support siteBound level at *; unfold heading at hd
      rcases v with ⟨a,b⟩; dsimp at *; split at hd <;> omega
    · unfold color at *; unfold heading at hd
      rcases v with ⟨a,b⟩; dsimp at *; split at hd <;> omega
  · rw [lowerJets] at j
    unfold lowJets at j
    split at j
    · rename_i cond
      obtain rfl := 𝒢.mp                    j
      have w := nozzleOld H (t+1) rear cond.1 cond.2.1
      obtain ⟨ed,ew,ends⟩ := 𝒜.mp                  w
      refine ⟨_,_,rfl,𝒜.mpr                  ⟨ed,wallsRemain _ _ ew,ends⟩,?_,?_,?_,?_,?_,?_⟩ <;>
        dsimp [level,support,siteBound,color,heading] <;> first | simp [cond.2.2] <;> omega | omega
    · simp at j

theorem envelope (H t : ℕ) (rear : Finset Edge) : Envelope H rear t := by
  induction t with
  | zero => exact ⟨by simp [run,initial,lower,oneSide],fun _ m => Or.inl m⟩
  | succ t ih =>
    let s := lower H rear
    have arr {e : Edge} (add : e∈accepted s (t+1) (run s t)) :=
      arrowOfEnvelope ih (𝒞.mp                 (𝒞.mp                 add).1).1
    constructor
    · intro p u fresh
      obtain ⟨old,_,_,neighbor⟩ := memArrivals.mp fresh
      obtain ⟨e,hit,ends⟩ := (neighbor_iff _ _ _).mp neighbor
      obtain ⟨a,b,rfl,arrow⟩ := arr hit
      have which : a=p ∨ b=p := by
        rcases mk_cases a b with h|h <;> rw [h] at ends <;> dsimp at ends <;> tauto
      rcases which with rfl|rfl
      · exact False.elim (old arrow.origin)
      · exact ⟨arrow.destBound,arrow.destColor⟩
    · intro e hit
      rcases 𝒦.mp                hit with h|h
      · exact (ih.history e h).imp_right (fun p => ⟨larger p.1,larger p.2⟩)
      · obtain ⟨a,b,rfl,arrow⟩ := arr h
        right; rcases mk_cases a b with eq|eq <;> rw [eq]
        · exact ⟨arrow.sourceBound,arrow.destBound⟩
        · exact ⟨arrow.destBound,arrow.sourceBound⟩

theorem offered {H t : ℕ} {rear : Finset Edge} {e : Edge}
    (hit : e∈offers (lower H rear) (t+1) (run (lower H rear) t)) :
    ∃ p q, e=mkEdge p q ∧ Arrow H rear t p q :=
  arrowOfEnvelope (envelope H t rear) hit

theorem uncrossed {H t : ℕ} {rear : Finset Edge} {e : Edge}
    (hit : e∈offers (lower H rear) (t+1) (run (lower H rear) t)) (diag : isDiag e=true) :
    oppDiag e∉offers (lower H rear) (t+1) (run (lower H rear) t) := by
  intro other
  obtain ⟨p,q,rfl,a⟩ := offered hit
  obtain ⟨v,w,eq,b⟩ := offered other
  have c := a.sourceColor; have d := b.sourceColor; have h := a.head
  rw [diag_mk] at diag; rw [opp_mk] at eq
  rcases in_mk_edge eq with ⟨hv,_⟩|⟨_,hv⟩ <;> subst v <;>
    unfold color at c d <;> unfold heading at h <;> simp at diag <;> dsimp at d <;> omega

theorem lowerAccepted (H t : ℕ) (rear : Finset Edge) :
    let s := lower H rear
    accepted s (t+1) (run s t)=free s (t+1) (run s t) := by
  dsimp only; ext e; rw [accepted,𝒞                ]
  exact and_iff_left_of_imp (fun m ⟨diag,b⟩ =>
    uncrossed (𝒞.mp                 m).1 diag (𝒞.mp                 b).1)

end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.Sloping
namespace SlopingFacesFacts
end SlopingFacesFacts
open SlopingFacesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber

/-- false chooses northeast, true chooses northwest. -/
def rank (west : Bool) (p : Point) : ℤ := if west then p.2-p.1 else p.1+p.2
def top (west : Bool) (t : ℕ) : ℤ := if west then level t-6 else level t
def dx (west : Bool) : ℤ := if west then -1 else 1
def stepDirs (west : Bool) (t : ℕ) : Finset Point :=
  if t%2=0 then {(dx west,1)} else {(dx west,0),(0,1)}

private theorem SlopingFacesFacts.tall (west : Bool) (t : ℕ) : top west t<top west (t+1) := by
  cases west <;> dsimp [top,level] <;> omega

theorem liveRank {H t : ℕ} {rear : Finset Edge} {p u : Point}
    (m : (p,u)∈(run (lower H rear) t).live) (w : Bool) : rank w p≤top w t := by
  have s := ((envelope H t rear).live p u m).1
  cases w
  · exact s.1.2.2
  · exact s.2.2

theorem arrowRank {H t : ℕ} {rear : Finset Edge} {p q : Point}
    (a : Arrow H rear t p q) (w : Bool) : rank w p≤top w t := by
  cases w
  · exact a.prev.2.1
  · exact a.prev.2.2

theorem tightMove {t : ℕ} {p q : Point} {w : Bool} (bound : rank w p≤top w t)
    (high : rank w q=top w (t+1)) (dir : heading (t+1) (q.1-p.1) (q.2-p.2)) :
    rank w p=top w t ∧ q-p∈stepDirs w t := by
  cases w <;> by_cases par : t%2=0
  all_goals
    have a : (t+1)%2=0 ↔ t%2≠0 := by omega
    simp [rank,top,level] at bound high ⊢
    simp [stepDirs,dx,par]
    unfold heading at dir
    simp [a,par] at dir
    refine ⟨by omega,?_⟩
    first
    | apply Prod.ext <;> dsimp <;> omega
    | have either : q.2-p.2=0 ∨ q.2-p.2=1 := by omega
      rcases either with e|e
      · left; apply Prod.ext <;> dsimp <;> omega
      · right; apply Prod.ext <;> dsimp <;> omega

theorem incoming {H t : ℕ} {rear : Finset Edge} {p u : Point}
    (hit : (p,u)∈(run (lower H rear) (t+1)).live) : Arrow H rear t u p := by
  obtain ⟨old,_,_,nb⟩ := memArrivals.mp hit
  obtain ⟨e,m,ep⟩ := (neighbor_iff _ _ _).mp nb
  obtain ⟨a,b,rfl,v⟩ := offered (𝒞.mp                 (𝒞.mp                 m).1).1
  have which : (a=p ∧ b=u) ∨ (a=u ∧ b=p) := by
    rcases mk_cases a b with k|k <;> rw [k] at ep <;> dsimp at ep <;> tauto
  rcases which with ⟨rfl,_⟩|⟨rfl,rfl⟩
  · exact (old v.origin).elim
  · exact v

theorem outgoing {H t : ℕ} {rear : Finset Edge} {p u b : Point} {w : Bool}
    (hit : (p,u)∈(run (lower H rear) t).live) (high : rank w p=top w t)
    (move : b∈stepDirs w t) : b∈branchDirs (p.1-u.1,p.2-u.2) := by
  cases t with
  | zero => simp [run,initial,lower,oneSide] at hit
  | succ t =>
    have a := incoming hit
    have previous := (tightMove (arrowRank a w) high a.head).2
    cases w <;> by_cases even : t%2=0
    all_goals
      have other : (t+1)%2=0 ↔ t%2≠0 := by omega
      simp [stepDirs,dx,other,even] at previous move
      first
      | rcases previous with d|d <;> have x := congrArg Prod.fst d <;> have y := congrArg Prod.snd d <;>
          dsimp at x y <;> subst b <;> simp [branchDirs,x,y]
      | have x:=congrArg Prod.fst previous; have y:=congrArg Prod.snd previous
        dsimp at x y; rcases move with rfl|rfl <;> simp [branchDirs,x,y]

theorem starting {t : ℕ} {p q : Point} {w : Bool} (site : rank w q=top w (t+1))
    (step : q-p∈stepDirs w t) : rank w p=top w t := by
  cases w <;> by_cases ev : t%2=0
  all_goals
    simp [rank,top,level] at site ⊢
    simp [stepDirs,dx,ev] at step
    first
    | rcases step with h|h <;> have x:=congrArg Prod.fst h <;> have y:=congrArg Prod.snd h <;> dsimp at x y <;> omega
    | have x:=congrArg Prod.fst step; have y:=congrArg Prod.snd step
      dsimp at x y; omega

/-- This description precedes the collision checks and the degree-one
test. In particular it records both incident segments at a canceled site. -/
theorem raw {H t : ℕ} {rear : Finset Edge} {p q : Point} {w : Bool}
    (site : rank w q=top w (t+1)) :
    mkEdge p q∈offers (lower H rear) (t+1) (run (lower H rear) t) ↔
      (∃ u, (p,u)∈(run (lower H rear) t).live ∧ q-p∈stepDirs w t) ∨
      mkEdge p q∈(lower H rear).jetsAt (t+1) := by
  constructor
  · intro offer
    rcases 𝒦.mp                offer with d|j
    · obtain ⟨⟨a,u⟩,active,b⟩ := 𝒜.mp                  d
      obtain ⟨v,move,eq⟩ := 𝒥.mp                b
      have dir := nextDirection (lowerTips H rear t a u active).2 (𝒬.mp                 move)
      rcases in_mk_edge eq with ⟨rfl,ar⟩|⟨rfl,_⟩
      · change a+v=q at ar
        have hd : heading (t+1) (q.1-a.1) (q.2-a.2) := by rw [←ar]; simpa using dir
        exact Or.inl ⟨u,active,(tightMove (liveRank active w) site hd).2⟩
      · have max := liveRank active w; have less := tall w t; change rank w a=top w (t+1) at site; omega
    · exact Or.inr j
  · rintro (⟨u,active,move⟩|j)
    · apply 𝒱                    ; apply 𝒜.mpr                 
      have turn := outgoing active (starting site move) move
      refine ⟨(p,u),active,𝒥.mpr                ⟨q-p,𝒬.mpr                 turn,?_⟩⟩
      change mkEdge p (p+(q-p))=_; rw [show p+(q-p)=q by abel]
    · exact 𝒪                      _ j

end ToothpickGrowth.Room.Frozen.Horizontal.Sloping
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthWaveFacts
end NorthWaveFacts
open NorthWaveFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def points (z : State) : Finset Point := z.live.image Prod.fst

theorem point_mem {z : State} {p : Point} : p∈points z ↔ ∃u,(p,u)∈z.live := by
  simp only [points,𝒥               ]
  constructor
  · rintro ⟨⟨a,b⟩,hit,rfl⟩; exact ⟨b,hit⟩
  · rintro ⟨u,hit⟩; exact ⟨(p,u),hit,rfl⟩

private theorem NorthWaveFacts.canonicalBatch {h t : ℕ} {c : ℤ} {e}
    (mem : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge e.1 e.2=e := by
  obtain ⟨hf,_⟩:=𝒞.mp                 mem
  obtain ⟨raw,_⟩:=𝒞.mp                 hf
  obtain ⟨p,q,rfl,_⟩:=offerOrigin (liveColor h c t) raw
  exact canon_mk _ _

private theorem NorthWaveFacts.jetBelow {h t : ℕ} {c : ℤ} {u q : Point} (age : 4≤t) (high : q.2=(t:ℤ)-1) :
    mkEdge u q∉oneJet h (t+1) c := by
  intro hit
  unfold oneJet at hit
  split at hit
  · obtain eq:=𝒢.mp                    hit
    rcases in_mk_edge eq with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] at high <;> dsimp at high <;> omega
  · simp at hit

theorem northNeighbor {h t : ℕ} {c : ℤ} (age : 4≤t) {q u : Point}
    (high : q.2=(t:ℤ)-1) (right : 1<q.1) (width : q.1≤(t:ℤ)+1) :
    u∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q ↔
    u∈points (run (oneSide h c) t) ∧ q-u∈northSteps t := by
  rw [neighbor_mk (fun _ he => canonicalBatch he),mk_swap u q]
  constructor
  · intro hit
    obtain ⟨hf,_⟩:=𝒞.mp                 hit
    obtain ⟨raw,_⟩:=𝒞.mp                 hf
    rcases 𝒦.mp                raw with base|jet
    · obtain ⟨⟨v,w⟩,hl,branch⟩:=𝒜.mp                  base
      obtain ⟨b,hb,eq⟩:=𝒥.mp                branch
      obtain ⟨bound,old⟩:=allTips h c t v w hl
      have dh:=nextDirection old (𝒬.mp                 hb)
      rcases in_mk_edge eq with ⟨rfl,hq⟩|⟨rfl,_⟩
      · have yh:=congrArg Prod.snd hq
        change v.2+b.2=q.2 at yh
        have top : v.2=(t:ℤ)-2 := by unfold heading at dh; unfold siteBound at bound; omega
        have vert : b.2=1 := by omega
        have turn:=(northTurns hl top vert).mp (𝒬.mp                 hb)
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
    apply 𝒱                    
    apply 𝒜.mpr                 
    refine ⟨(u,w),hl,𝒥.mpr                ⟨q-u,𝒬.mpr                 br,?_⟩⟩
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
  simp only [northParents,𝒞                ,𝒥               ]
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
    obtain ⟨u,hu⟩:=𝓈.mp               (by omega : 0<(neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q).card)
    exact ⟨u,memArrivals.mpr ⟨absent,by simpa [oneSide,insideCap] using cap,one,hu⟩⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.VNorth
namespace VNorthFacts
end VNorthFacts
open VNorthFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber

abbrev stream (H : ℕ) := lower H (vRear H)

def backSite (H : ℕ) (p : Point) : Prop :=
  p.1≤1 ∧ ((H:ℤ)<p.2 ∨ p.1+p.2=1 ∨ p.1+p.2=2)

theorem vEndpoints {H : ℕ} {e : Edge} (mem : e∈vRear H) :
    backSite H e.1 ∧ backSite H e.2 := by
  have both {p q : Point} (a : backSite H p) (b : backSite H q) :
      backSite H (mkEdge p q).1 ∧ backSite H (mkEdge p q).2 := by
    rcases mk_cases p q with h|h <;> rw [h] <;> tauto
  obtain ⟨i,idx,m⟩ := 𝒜.mp                  mem
  have lt := 𝒯.mp                idx
  dsimp only at m
  split at m <;> simp only [𝒩                ,𝒢                   ] at m
  · rcases m with rfl|rfl|rfl|rfl <;> apply both <;> dsimp [backSite] <;> omega
  · rcases m with rfl|rfl <;> apply both <;> dsimp [backSite] <;> omega

theorem wallEndpoints {H : ℕ} {e : Edge} (m : e∈(stream H).walls) :
    (backSite H e.1 ∧ backSite H e.2) ∨ (onLip e.1 ∧ onLip e.2) := by
  rcases 𝒦.mp                m with rear|roof
  · exact Or.inl (vEndpoints rear)
  · right
    obtain ⟨i,_,rfl⟩ := 𝒥.mp                roof
    rcases mk_cases (sideLip H false i) (sideLip H false (i+1)) with eq|eq <;>
      rw [eq] <;> simp [onLip,sideLip]

theorem clear {H t : ℕ} {q : Point} (early : q.2≤(H:ℤ)) (ahead : (t:ℤ)-2<q.2)
    (w : 2<q.1+q.2) (high : (q.1-1)/2<q.2) :
    q∉vertices (run (stream H) t).edges := by
  intro m
  obtain ⟨e,hit,ep⟩ := 𝒜.mp                  m
  have atQ : q=e.1 ∨ q=e.2 := by simpa using ep
  rcases (envelope H t _).history e hit with wall|hist
  · have facts := wallEndpoints wall
    unfold backSite onLip at facts
    rcases atQ with rfl|rfl <;> omega
  · obtain ⟨a,b⟩ := hist
    rcases atQ with rfl|rfl
    · exact (not_lt_of_ge a.1.2.1) ahead
    · exact (not_lt_of_ge b.1.2.1) ahead

private theorem VNorthFacts.arrowTip {H t : ℕ} {p u : Point} (hit : (p,u)∈(run (stream H) (t+1)).live) :
    Arrow H (vRear H) t u p := by
  obtain ⟨old,_,_,nb⟩ := memArrivals.mp hit
  obtain ⟨e,m,ep⟩ := (neighbor_iff _ _ _).mp nb
  obtain ⟨a,b,rfl,v⟩ := offered (𝒞.mp                 (𝒞.mp                 m).1).1
  have which : (a=p ∧ b=u) ∨ (a=u ∧ b=p) := by
    rcases mk_cases a b with k|k <;> rw [k] at ep <;> dsimp at ep <;> tauto
  rcases which with ⟨rfl,_⟩|⟨rfl,rfl⟩
  · exact (old v.origin).elim
  · exact v

private theorem VNorthFacts.north {H t : ℕ} {p u : Point} (m : (p,u)∈(run (stream H) t).live)
    (top : p.2=(t:ℤ)-2) : p.2-u.2=1 := by
  cases t with
  | zero => simp [run,initial,stream,lower,oneSide] at m
  | succ t =>
    have src := (arrowTip m).prev.1
    have hd := (arrowTip m).head
    unfold heading at hd; omega

theorem upwards {H t : ℕ} {p u b : Point} (m : (p,u)∈(run (stream H) t).live)
    (top : p.2=(t:ℤ)-2) (up : b.2=1) :
    b∈branchDirs (p.1-u.1,p.2-u.2) ↔ b∈northSteps t := by
  have vert := north m top
  have dir := (lowerTips H _ t p u m).2
  unfold heading at dir
  rcases b with ⟨a,z⟩; change z=1 at up; subst z
  by_cases ev : t%2=0
  · rw [if_pos ev] at dir
    have xx : p.1-u.1=0 := by omega
    simp [branchDirs,vert,xx,northSteps,ev]
  · rw [if_neg ev] at dir
    have xx : p.1-u.1≠0 := by omega
    simp [branchDirs,vert,xx,northSteps,ev]

def band (t : ℕ) (q : Point) : Prop :=
  q.2=(t:ℤ)-2 ∧ 7-(t:ℤ)≤q.1 ∧ q.1≤(t:ℤ)-1

theorem northNbr {H t : ℕ} {p q : Point} (age : 4≤t) (time : t+1≤H+2)
    (front : band (t+1) q) :
    p∈neighbors (accepted (stream H) (t+1) (run (stream H) t)) q ↔
      p∈points (run (stream H) t) ∧ q-p∈northSteps t := by
  have canonical {e : Edge} (m : e∈accepted (stream H) (t+1) (run (stream H) t)) :
      mkEdge e.1 e.2=e := by
    obtain ⟨a,b,rfl,_⟩ := offered (𝒞.mp                 (𝒞.mp                 m).1).1
    exact canon_mk _ _
  rw [neighbor_mk (fun _ m => canonical m),mk_swap p q]
  constructor
  · intro ok
    have raw := (𝒞.mp                 (𝒞.mp                 ok).1).1
    rcases 𝒦.mp                raw with d|j
    · obtain ⟨⟨v,w⟩,alive,b⟩ := 𝒜.mp                  d
      obtain ⟨nd,turn,eq⟩ := 𝒥.mp                b
      have lim := (lowerTips H _ t v w alive).1.2.1
      have hd := nextDirection (lowerTips H _ t v w alive).2 (𝒬.mp                 turn)
      rcases in_mk_edge eq with ⟨rfl,arr⟩|⟨rfl,_⟩
      · change v+nd=q at arr
        have dy := congrArg Prod.snd arr
        have next := front.1
        change v.2+nd.2=q.2 at dy
        unfold heading at hd
        have up : nd.2=1 := by omega
        have top : v.2=(t:ℤ)-2 := by omega
        have arrow := (upwards alive top up).mp (𝒬.mp                 turn)
        have diff : q-v=nd := by rw [←arr]; abel
        exact ⟨point_mem.mpr ⟨w,alive⟩,diff ▸ arrow⟩
      · have bad := front.1; change v.2=((t+1:ℕ):ℤ)-2 at bad; omega
    · change mkEdge p q∈(lower H _).jetsAt (t+1) at j
      rw [lowerJets] at j; unfold lowJets at j
      split at j
      · obtain eq := 𝒢.mp                    j
        unfold lowEdge at eq
        have next := front.1
        rcases in_mk_edge eq with ⟨_,x⟩|⟨_,x⟩ <;> rw [x] at next <;> dsimp at next <;> omega
      · simp at j
  · rintro ⟨hp,step⟩
    obtain ⟨u,active⟩ := point_mem.mp hp
    have possible : (q-p).2=1 ∧ -1≤(q-p).1 ∧ (q-p).1≤1 := by
      unfold northSteps at step; split at step <;> simp at step
      · rcases step with s|s <;> rw [s] <;> decide
      · rw [step]; decide
    have top : p.2=(t:ℤ)-2 := by have f:=front.1; have z:=possible.1; change q.2-p.2=1 at z; omega
    have turn := (upwards active top possible.1).mpr step
    have raw : mkEdge p q∈offers (stream H) (t+1) (run (stream H) t) := by
      apply 𝒱                    ; apply 𝒜.mpr                 
      refine ⟨(p,u),active,𝒥.mpr                ⟨q-p,𝒬.mpr                 turn,?_⟩⟩
      change mkEdge p (p+(q-p))=_; rw [show p+(q-p)=q by abel]
    have vacant (x : ℤ) (lo : q.1-1≤x) (hi : x≤q.1+1) :
        (x,q.2)∉vertices (run (stream H) t).edges := by
      obtain ⟨y,l,r⟩ := front
      apply clear <;> dsimp <;> omega
    have x := vacant q.1 (by omega) (by omega)
    have other := vacant p.1 (by have r:=possible.2; change -1≤q.1-p.1 ∧ q.1-p.1≤1 at r; omega)
      (by have r:=possible.2; change -1≤q.1-p.1 ∧ q.1-p.1≤1 at r; omega)
    rw [lowerAccepted]; apply 𝒞.mpr                
    refine ⟨raw,rfl,fun m => x (bothVertices m).2,?_⟩
    rintro ⟨_,cross⟩
    rw [opp_mk] at cross; exact other (bothVertices cross).1

end ToothpickGrowth.Room.Frozen.Horizontal.VNorth
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.NorthEast
namespace NorthEastTransferFacts
end NorthEastTransferFacts
open NorthEastTransferFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Sloping

def West (W : Finset Edge) : Prop := ∀ e∈W, e.1.1≤1 ∧ e.2.1≤1

private theorem NorthEastTransferFacts.oldBeyond {H t : ℕ} {R : Finset Edge} (back : West R) {p q : Point}
    (far : level t<p.1+p.2 ∧ 1<p.1) :
    mkEdge p q∈(run (lower H R) t).edges ↔ mkEdge p q∈oneRoof H := by
  constructor
  · intro hit
    rcases (envelope H t R).history _ hit with wall|dynamic
    · rcases 𝒦.mp                wall with old|roof
      · have bad := back _ old
        rcases mk_cases p q with eq|eq <;> rw [eq] at bad <;> dsimp at bad <;> omega
      · exact roof
    · rcases mk_cases p q with eq|eq <;> rw [eq] at dynamic
      · have a := dynamic.1.1.2.2
        change p.1+p.2≤level t at a; omega
      · have a := dynamic.2.1.2.2
        change p.1+p.2≤level t at a; omega
  · exact fun p => wallsRemain _ _ (𝒪                      _ p)

private theorem NorthEastTransferFacts.vertexBeyond {H t : ℕ} {R : Finset Edge} (back : West R) {p : Point}
    (far : level t<p.1+p.2 ∧ 1<p.1) :
    p∈vertices (run (lower H R) t).edges ↔ p∈vertices (oneRoof H) := by
  constructor
  · intro m
    obtain ⟨e,hit,ends⟩ := 𝒜.mp                  m
    have whereAt : p=e.1 ∨ p=e.2 := by simpa using ends
    rcases (envelope H t R).history e hit with wall|dynamic
    · rcases 𝒦.mp                wall with rear|roof
      · have bad := back e rear
        rcases whereAt with rfl|rfl <;> omega
      · exact 𝒜.mpr                  ⟨e,roof,ends⟩
    · have a:=dynamic.1.1.2.2; have b:=dynamic.2.1.2.2
      change e.1.1+e.1.2≤level t at a; change e.2.1+e.2.2≤level t at b
      rcases whereAt with rfl|rfl <;> omega
  · rintro m
    obtain ⟨e,hit,ends⟩ := 𝒜.mp                  m
    exact 𝒜.mpr                  ⟨e,wallsRemain _ _ (𝒪                      _ hit),ends⟩

def Agree (H t : ℕ) (A B : Finset Edge) : Prop :=
  ∀ p u : Point, p.1+p.2=level t →
    ((p,u)∈(run (lower H A) t).live ↔ (p,u)∈(run (lower H B) t).live)

private theorem NorthEastTransferFacts.source {H t : ℕ} {A : Finset Edge} {p q : Point}
    (topQ : q.1+q.2=level (t+1)) (m : mkEdge p q∈offers (lower H A) (t+1) (run (lower H A) t)) :
    Arrow H A t p q := by
  obtain ⟨a,b,eq,arr⟩ := offered m
  rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact arr
  · have old := arr.prev.2.1; have gap := strictLevel t
    omega

theorem rawEq {H t : ℕ} {A B : Finset Edge} (old : Agree H t A B) {p q : Point}
    (topQ : q.1+q.2=level (t+1)) :
    mkEdge p q∈offers (lower H A) (t+1) (run (lower H A) t) ↔
    mkEdge p q∈offers (lower H B) (t+1) (run (lower H B) t) := by
  rw [raw (w:=false) topQ,raw (w:=false) topQ,lowerJets,lowerJets]
  apply or_congr_left
  exact ⟨fun ⟨u,live,step⟩ => ⟨u,(old p u (starting (w:=false) topQ step)).mp live,step⟩,
    fun ⟨u,live,step⟩ => ⟨u,(old p u (starting (w:=false) topQ step)).mpr live,step⟩⟩

theorem addedEq {H t : ℕ} {A B : Finset Edge} (left : West A) (right : West B)
    (old : Agree H t A B) {p q : Point} (topQ : q.1+q.2=level (t+1)) :
    mkEdge p q∈accepted (lower H A) (t+1) (run (lower H A) t) ↔
    mkEdge p q∈accepted (lower H B) (t+1) (run (lower H B) t) := by
  have common := rawEq old (p:=p) topQ
  rw [lowerAccepted,lowerAccepted,free,free,𝒞                ,𝒞                ,common]
  by_cases off : mkEdge p q∈offers (lower H B) (t+1) (run (lower H B) t)
  · have arr := source topQ off
    have maxY := arr.destBound.1.2.1
    have gap := strictLevel t
    have far : level t<q.1+q.2 ∧ 1<q.1 := by unfold level at *; omega
    have oldEq : mkEdge p q∈(run (lower H A) t).edges ↔ mkEdge p q∈(run (lower H B) t).edges := by
      rw [mk_swap q p]; exact (oldBeyond left far).trans (oldBeyond right far).symm
    rw [oldEq]
    by_cases d : isDiag (mkEdge p q)=true
    · have hd := arr.head
      have step := (tightMove (w:=false) arr.prev.2.1 topQ hd).2
      rw [diag_mk,𝒶               ,bne_iff_ne,bne_iff_ne] at d
      have one : q.1-p.1=1 ∧ q.2-p.2=1 ∧ t%2=0 := by
        unfold stepDirs at step
        split at step
        · rename_i ev
          have e := 𝒢.mp                    step
          have a:=congrArg Prod.fst e; have b:=congrArg Prod.snd e
          dsimp [dx] at a b; omega
        · simp only [𝒩                ,𝒢                   ] at step
          rcases step with h|h <;> have a:=congrArg Prod.fst h <;> have b:=congrArg Prod.snd h <;>
            dsimp [dx] at a b <;> omega
      have farOp : level t<q.1+p.2 ∧ 1<q.1 := by unfold level at *; omega
      have eq : oppDiag (mkEdge p q)∈(run (lower H A) t).edges ↔
          oppDiag (mkEdge p q)∈(run (lower H B) t).edges := by
        rw [opp_mk,mk_swap (q.1,p.2) (p.1,q.2)]
        exact (oldBeyond (p:=(q.1,p.2)) left farOp).trans (oldBeyond right farOp).symm
      rw [eq]; rfl
    · simp [d,lower,oneSide]
  · simp [off]

theorem records {H : ℕ} {A B : Finset Edge} (left : West A) (right : West B) (t : ℕ) : Agree H t A B := by
  induction t with
  | zero => simp [Agree,run,initial,lower,oneSide]
  | succ t ih =>
    intro q u line
    have star : neighbors (accepted (lower H A) (t+1) (run (lower H A) t)) q=
        neighbors (accepted (lower H B) (t+1) (run (lower H B) t)) q := by
      have can {R : Finset Edge} {e} (m : e∈accepted (lower H R) (t+1) (run (lower H R) t)) :
          mkEdge e.1 e.2=e := by
        obtain ⟨p,v,rfl,_⟩ := offered (𝒞.mp                 (𝒞.mp                 m).1).1
        exact canon_mk _ _
      ext p; rw [neighbor_mk (fun _ h => can h),neighbor_mk (fun _ h => can h),mk_swap p q]
      exact addedEq left right ih line
    by_cases possible : q.2≤((t+1:ℕ):ℤ)-2
    · have far : level t<q.1+q.2 ∧ 1<q.1 := by have gap := strictLevel t; unfold level at *; omega
      change (q,u)∈arrivals _ _ _ ↔ (q,u)∈arrivals _ _ _
      rw [memArrivals,memArrivals,star,vertexBeyond left far,vertexBeyond right far]; rfl
    · exact ⟨fun hot => False.elim (possible (lowerTips H A _ q u hot).1.2.1),
        fun hot => False.elim (possible (lowerTips H B _ q u hot).1.2.1)⟩

theorem straightWest (H : ℕ) : West (axialRear H) := by
  intro e m
  obtain ⟨i,_,hit⟩ := 𝒜.mp                  m
  simp only [𝒩                ,𝒢                   ] at hit
  have lhs (y z : ℤ) : (mkEdge (0,y) (1,z)).1.1≤1 ∧ (mkEdge (0,y) (1,z)).2.1≤1 := by
    rcases mk_cases ((0:ℤ),y) ((1:ℤ),z) with h|h <;> rw [h] <;> norm_num
  rcases hit with rfl|rfl <;> exact lhs _ _

theorem vWest (H : ℕ) : West (vRear H) := fun _ m => ⟨(VNorth.vEndpoints m).1.1,(VNorth.vEndpoints m).2.1⟩

end ToothpickGrowth.Room.Frozen.Horizontal.NorthEast
end

section

namespace ToothpickGrowth.Room.Frozen.CensusBits

def bit (p : Prop) [Decidable p] : ZMod 2 := if p then 1 else 0

theorem single {α : Type} [DecidableEq α] (a : α) (P : α → Prop) [DecidablePred P] :
    bit ((({a}:Finset α).filter P).card=1) = bit (P a) := by
  by_cases ha : P a <;> simp [bit,𝓐                      ,ha]

theorem two {α : Type} [DecidableEq α] (a b : α) (ab : a≠b)
    (P : α → Prop) [DecidablePred P] (J : Prop) [Decidable J] :
    bit (((({a,b}:Finset α).filter P) ∪ (if J then {b} else ∅)).card=1) =
      bit (P a) + (if J then 1 else bit (P b)) := by
  by_cases j : J <;> by_cases ha : P a <;> by_cases hb : P b <;>
    simp [bit,𝓭                   ,𝓐                      ,j,ha,hb,ab,Ne.symm ab] <;> decide

theorem plain {α : Type} [DecidableEq α] (a b : α) (ab : a≠b)
    (P : α → Prop) [DecidablePred P] :
    bit ((({a,b}:Finset α).filter P).card=1)=bit (P a)+bit (P b) := by
  simpa using two a b ab P False
end ToothpickGrowth.Room.Frozen.CensusBits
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
      simp only [accepted,free,offers,live,𝓉                   ,𝓃                 ]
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
  rw [l0,𝓉                   ,𝓃                 ]
  change (oneJet h 4 c).filter _=_
  rw [jet]
  apply 𝒿                        
  intro e eq
  obtain rfl:=𝒢.mp                    eq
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
  rw [memArrivals,𝒢                   ,Prod.mk.injEq]
  constructor
  · rintro ⟨fresh,_,_,hn⟩
    have atSite:=(vertex_iff _ _).mpr ⟨u,hn⟩
    rw [loc,𝒩                ,𝒢                   ] at atSite
    rcases atSite with rfl|rfl
    · contradiction
    · rw [nbr,𝒢                   ] at hn
      exact ⟨rfl,hn⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨nv,yes,by rw [nbr]; simp,by rw [nbr]; simp⟩

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Wire

open OMA.S_oeis_a194433

/-- The lower half of a corridor along the sterile reflection line y=0.
The zigzag back is at height -3 in odd columns and -4 in even columns. -/
def inside (v : Point) : Prop :=
  v.2 < 0 ∧ (-2 ≤ v.2 ∨ v.2 = -3 ∧ v.1 % 2 = 0)

/-- Relative position and incoming heading at each of the four phases. -/
def chart (a : ℤ) (v d : Point) (t : ℕ) : Prop :=
  let x := a - 4 * ((t/4 : ℕ) : ℤ)
  match t % 4 with
  | 0 => v = (x,-1) ∧ d = (-1,0)
  | 1 => v = (x-1,-2) ∧ d = (-1,-1)
  | 2 => (v = (x-2,-2) ∧ d = (-1,0)) ∨
          (v = (x-1,-3) ∧ d = (0,-1))
  | _ => (v = (x-3,-1) ∧ d = (-1,1)) ∨
          (v = (x-3,-3) ∧ d = (-1,-1))

theorem chart_next {a : ℤ} (odd : a%2 = 1) {v d b : Point} {t : ℕ}
    (old : chart a v d t) (hb : b ∈ branchDirs d)
    (awake : inside (v.1+b.1,v.2+b.2)) :
    chart a (v.1+b.1,v.2+b.2) b (t+1) := by
  rcases b with ⟨p,q⟩
  have ht : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
  rcases ht with h|h|h|h
  · have h' : (t+1)%4 = 1 := by omega
    simp only [chart,h,h'] at old ⊢
    obtain ⟨hv,hd⟩ := old
    all_goals
      subst v
      subst d
      norm_num [branchDirs] at hb
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        norm_num [inside] at awake <;> norm_num <;> omega
  · have h' : (t+1)%4 = 2 := by omega
    simp only [chart,h,h'] at old ⊢
    obtain ⟨hv,hd⟩ := old
    all_goals
      subst v
      subst d
      norm_num [branchDirs] at hb
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        norm_num [inside] at awake <;> norm_num <;> omega
  · have h' : (t+1)%4 = 3 := by omega
    simp only [chart,h,h'] at old ⊢
    rcases old with ⟨hv,hd⟩ | ⟨hv,hd⟩
    all_goals
      subst v
      subst d
      norm_num [branchDirs] at hb
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        norm_num [inside] at awake <;> norm_num <;> omega
  · have h' : (t+1)%4 = 0 := by omega
    simp only [chart,h,h'] at old ⊢
    rcases old with ⟨hv,hd⟩ | ⟨hv,hd⟩
    all_goals
      subst v
      subst d
      norm_num [branchDirs] at hb
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        norm_num [inside] at awake <;> norm_num <;> omega
/-- No such descendant can live beyond the west end of the channel. -/
theorem lifetime {a : ℤ} {v d : Point} {t : ℕ}
    (e : chart a v d t) (westEnd : 0 ≤ v.1) : (t : ℤ) ≤ a+1 := by
  have h : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases h with h|h|h|h
  · simp only [chart,h] at e
    obtain ⟨rfl,_⟩ := e
    dsimp only at westEnd
    omega
  · simp only [chart,h] at e
    obtain ⟨rfl,_⟩ := e
    dsimp only at westEnd
    omega
  · simp only [chart,h] at e
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp only at westEnd <;> omega
  · simp only [chart,h] at e
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp only at westEnd <;> omega

end ToothpickGrowth.Wire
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

/-- At two ticks before the midpoint, every even column 2,...,H is a
north-going source on row -4 in mirror-relative coordinates. -/
theorem completeRow (k : ℕ) (kp : 2 ≤ k) {x : ℤ} (low : 2 ≤ x) (hi : x≤(2:ℤ)^k)
    (even : x%2=0) : north (2^k-3) x≠0 := by
  have big : 4 ≤ (2:ℕ)^k := 𝒰                    (by decide : 0<2) kp
  obtain ⟨j,jk⟩ := 𝒵                             (by omega : k≠0)
  have parity : (2:ℤ)^k%2=0 := by rw [jk,pow_succ]; omega
  rw [northFormula,if_pos (by omega),show 2^k-3+2=2^k-1 by omega,fullPascal]
  have good : supported ((2:ℤ)^k) (x-1) := by unfold supported; omega
  simp [good]

/-- The two actual leading candidates from every even northgoing source
are both diagonal, so they form this staircase below the mirror channel. -/
noncomputable def northLinks (k : ℕ) : Finset Edge :=
  ((𝓰          2 ((2:ℤ)^k)).filter fun x => north (2^k-3) x≠0).biUnion fun x =>
    {mkEdge (x,-4) (x-1,-3),mkEdge (x,-4) (x+1,-3)}

private theorem AxialRetirementFacts.link (k : ℕ) (kp : 2 ≤ k) {x y : ℤ} (even : x%2=0) (low : 2≤x)
    (hi : x≤(2:ℤ)^k) (side : y=x-1 ∨ y=x+1) :
    mkEdge (x,-4) (y,-3)∈northLinks k := by
  apply 𝒜.mpr                 
  refine ⟨x,𝒞.mpr                 ⟨𝓖.mpr              ⟨low,hi⟩,completeRow k kp low hi even⟩,?_⟩
  rcases side with rfl|rfl <;> simp

private theorem AxialRetirementFacts.endpoints {S : Finset Edge} {p q : Point} (edge : mkEdge p q∈S) :
    p∈vertices S ∧ q∈vertices S := by
  constructor <;> apply 𝒜.mpr                  <;> refine ⟨_,edge,?_⟩ <;>
    rcases mk_cases p q with h|h <;> rw [h] <;> simp

/-- A fresh legal child is strictly to the right of the old axial back,
strictly below the sterile horizontal mirror, and cannot use the old links. -/
def survives (k : ℕ) (p q : Point) : Prop :=
  1-q.2%2 < q.1 ∧ q.2<0 ∧ q∉vertices (northLinks k) ∧ ¬Blocked (northLinks k) (mkEdge p q)

private theorem AxialRetirementFacts.forcedInside (k : ℕ) (kp : 2 ≤ k) {p q : Point}
    (active : ToothpickGrowth.Wire.inside p) (left : 0<p.1) (right : p.1≤(2:ℤ)^k)
    (adj : Adjacent p q) (safe : survives k p q) : ToothpickGrowth.Wire.inside q := by
  obtain ⟨leftQ,mirror,absent,clear⟩ := safe
  have lim : q.1 ≤ (2:ℤ)^k+1 := by have h := adj.1; omega
  have qpos : 0<q.1 := by omega
  obtain ⟨py,rows⟩ := active
  obtain ⟨xlo,xhi,ylo,yhi⟩ := adj
  have big : 4 ≤ (2:ℤ)^k := by exact_mod_cast (𝒰                    (by decide : 0<2) kp)
  obtain ⟨j,jk⟩ := 𝒵                             (by omega : k≠0)
  have parity : (2:ℤ)^k%2=0 := by rw [jk,pow_succ]; omega
  refine ⟨mirror,?_⟩
  by_cases top : -2≤q.2
  · exact Or.inl top
  · by_cases qq : q.2= -3
    · right; refine ⟨qq,?_⟩
      by_contra odd
      obtain ⟨x,lo,hi,ev,side⟩ : ∃ x : ℤ, 2≤x ∧ x≤(2:ℤ)^k ∧ x%2=0 ∧ (q.1=x-1 ∨ q.1=x+1) := by
        by_cases one : q.1=1
        · exact ⟨2,by omega,by omega,by decide,Or.inl (by omega)⟩
        · exact ⟨q.1-1,by omega,by omega,by omega,Or.inr (by omega)⟩
      have on := (endpoints (link k kp ev lo hi side)).2
      exact absent ((show (q.1,-3)=q from Prod.ext rfl qq.symm) ▸ on)
    · have bottom : q.2= -4 := by omega
      have pStrip : p.2= -3 ∧ p.1%2=0 := by omega
      have old := link k kp pStrip.2 (by omega : 2≤p.1) right (Or.inr rfl : p.1+1=p.1-1 ∨ p.1+1=p.1+1)
      by_cases same : p.1=q.1
      · exact False.elim (absent ((show (p.1,-4)=q from Prod.ext same bottom.symm) ▸ (endpoints old).1))
      · have crossing := link k kp pStrip.2 (by omega : 2≤p.1) right (show q.1=p.1-1 ∨ q.1=p.1+1 by omega)
        exact False.elim (clear ⟨by rcases mk_cases p q with e|e <;> simp [e,isDiag] <;> omega,by
          rw [opp_mk,bottom,pStrip.1]; exact crossing⟩)

private theorem AxialRetirementFacts.chartBound {a : ℤ} {t : ℕ} {p d : Point} (h : ToothpickGrowth.Wire.chart a p d t) :
    p.1≤a := by
  unfold ToothpickGrowth.Wire.chart at h
  split at h
  · obtain ⟨rfl,_⟩ := h; dsimp; omega
  · obtain ⟨rfl,_⟩ := h; dsimp; omega
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp <;> omega
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp <;> omega

/-- Every descendant of the west packet is extinct after 3M/4 in the
straight axial room. Time here is relative to the westward launch at M/2+2.
Only the forced north-front zigzag, the original back, and the mirror enter. -/
theorem westRetirement (k : ℕ) (kp : 2 ≤ k) {T : ℕ} (v d : ℕ → Point)
    (seed : v 0=((2:ℤ)^k-1,-1)) (west : d 0=(-1,0))
    (turn : ∀ t<T, d (t+1)∈branchDirs (d t))
    (advance : ∀ t<T, v (t+1)=((v t).1+(d (t+1)).1,(v t).2+(d (t+1)).2))
    (unit : ∀ t<T, Adjacent (v t) (v (t+1)))
    (safe : ∀ t<T, survives k (v t) (v (t+1))) : T≤2^k-2 := by
  let H : ℤ := 2^k
  have big : 4 ≤ (2:ℕ)^k := 𝒰                    (by decide : 0<2) kp
  have cast : (((2:ℕ)^k):ℤ)=H := by simp [H]
  obtain ⟨j,jk⟩ := 𝓂                       kp
  have modFour : H%4=0 := by dsimp [H]; rw [jk,pow_add]; change (4*(2:ℤ)^j)%4=0; omega
  have chart : ∀ t≤T, ToothpickGrowth.Wire.chart (H-1) (v t) (d t) t ∧ ToothpickGrowth.Wire.inside (v t) ∧ 0<(v t).1 := by
    intro t
    induction t with
    | zero =>
      intros; rw [seed,west]; simp [ToothpickGrowth.Wire.chart,ToothpickGrowth.Wire.inside,H]
      omega
    | succ t ih =>
      intro le
      have less : t<T := by omega
      obtain ⟨prior,zone,xpos⟩ := ih (by omega)
      have lim := chartBound prior
      have permitted := safe t less
      have good := forcedInside k kp zone xpos (by change (v t).1≤H; omega) (unit t less) permitted
      have br := ToothpickGrowth.Wire.chart_next (a:=H-1) (by omega) prior (turn t less)
        (by simpa only [←advance t less] using good)
      refine ⟨by simpa only [←advance t less] using br,good,?_⟩
      have back := permitted.1
      omega
  obtain ⟨endChart,_,positive⟩ := chart T (le_refl _)
  have last := ToothpickGrowth.Wire.lifetime endChart (by omega)
  by_contra! late
  have one : T=(2:ℕ)^k-1 ∨ T=2^k := by omega
  rcases one with one|one
  · have phase : T%4=3 := by omega
    simp only [ToothpickGrowth.Wire.chart,phase] at endChart
    rcases endChart with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] at positive <;> dsimp at positive <;> omega
  · have phase : T%4=0 := by omega
    simp only [ToothpickGrowth.Wire.chart,phase] at endChart
    rcases endChart with ⟨eq,_⟩; rw [eq] at positive; dsimp at positive; omega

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
    𝒜.mpr                  ⟨n,𝒯.mpr                small,by simp⟩
  have atWall:= (bothVertices (F:=(oneSide h c).walls) (𝒱                     _ e)).2
  convert atWall using 1 <;> apply Prod.ext <;> dsimp <;> omega

theorem oldWallQuiet {h t : ℕ} {c : ℤ} {p : Point} (mem : p∈vertices (oneSide h c).walls) :
    p∉points (run (oneSide h c) t) := by
  intro active
  obtain ⟨u,hl⟩:=point_mem.mp active
  cases t with
  | zero => simp [run,initial,oneSide] at hl
  | succ t =>
    apply (memArrivals.mp hl).1
    obtain ⟨e,wall,hp⟩:=𝒜.mp                  mem
    exact 𝒜.mpr                  ⟨e,wallsRemain _ t wall,hp⟩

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

namespace ToothpickGrowth.Room.Frozen.Horizontal.VNorth
namespace VNorthProfileFacts
end VNorthProfileFacts
open VNorthProfileFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber

def value (H t : ℕ) (x : ℤ) : ZMod 2 :=
  CensusBits.bit (northSite t x∈points (run (stream H) t))

private theorem VNorthProfileFacts.absent {H t : ℕ} {x : ℤ} (out : x<7-(t:ℤ) ∨ (t:ℤ)-1<x) :
    value H t x=0 := by
  have no : northSite t x∉points (run (stream H) t) := by
    intro m
    obtain ⟨u,f⟩ := point_mem.mp m
    have s := ((envelope H t _).live _ _ f).1
    have l:=s.2.1; have r:=s.1.1
    dsimp [northSite] at l r; omega
  simp [value,CensusBits.bit,no]
/-- The first three idle ticks leave both the oriented records and the old
walls unchanged for any rear, as no nozzle opens before the fourth tick. -/
theorem quiet (H t : ℕ) (rear : Finset Edge) (early : t<4) :
    run (lower H rear) t=initial (lower H rear) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance _ _ (run _ t)=_
    rw [ih (by omega)]
    have e : (lower H rear).jetsAt (t+1)=∅ := by rw [lowerJets,lowJets,if_neg (by omega)]
    simp [advance,accepted,free,offers,initial,show (lower H rear).seeds=∅ from rfl,e,arrivals,vertices]

theorem first {H : ℕ} (size : 2≤H) (x : ℤ) :
    value H 4 x=(if x=3 then 1 else 0) := by
  by_cases pos : x=3
  · subst x; rw [if_pos rfl]
    have f : northSite 4 3∈points (run (stream H) 4) := by
      apply point_mem.mpr; refine ⟨(3,1),?_⟩
      change ((3,2),(3,1))∈arrivals _ (run _ 3).edges (accepted _ 4 (run _ 3))
      have vac : (3,2)∉vertices (run (stream H) 3).edges := by
        apply clear <;> dsimp <;> omega
      have ok : mkEdge (3,1) (3,2)∉(run (stream H) 3).edges := fun m => vac (bothVertices m).2
      have jet : (stream H).jetsAt 4={mkEdge (3,1) (3,2)} := by
        rw [lowerJets,lowJets,if_pos (by omega)]; decide
      have no : (run (stream H) 3).live=∅ := congrArg State.live (quiet H 3 _ (by decide))
      have add : accepted (stream H) 4 (run (stream H) 3)={mkEdge (3,1) (3,2)} := by
        rw [lowerAccepted]; unfold free offers
        rw [no,𝓉                   ,𝓃                 ,jet]
        apply 𝒿                        ; intro e m
        obtain rfl := 𝒢.mp                    m
        exact ⟨rfl,ok,fun b => (by decide : isDiag (mkEdge (3,1) (3,2))≠true) b.1⟩
      rw [add,memArrivals]
      exact ⟨vac,by simp [stream,lower,oneSide,insideCap,looseCap]; omega,by decide,by decide⟩
    simp [value,CensusBits.bit,f]
  · have outside : x<7-(4:ℤ) ∨ (4:ℤ)-1<x := by omega
    rw [absent outside,if_neg pos]
end ToothpickGrowth.Room.Frozen.Horizontal.VNorth
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Sloping

def rim (west : Bool) (j : ℤ) : Point :=
  (if west then 3-(j+1)/2 else 3+(j+1)/2, 2+j)

theorem rimRank (w : Bool) (j : ℕ) : rank w (rim w j)=top w (4+j) := by
  cases w <;> dsimp [rank,rim,top,level] <;> omega

theorem northMove (w : Bool) (j : ℕ) : rim w (j+1)-rim w j∈northSteps (4+j) := by
  cases w <;> by_cases ev : (4+j)%2=0
  all_goals
    simp [northSteps,ev]
    first
    | apply Prod.ext <;> dsimp [rim] <;> omega
    | left; apply Prod.ext <;> dsimp [rim] <;> omega
    | right; apply Prod.ext <;> dsimp [rim] <;> omega

theorem onlyNorth {w : Bool} {j : ℕ} {u : Point} (bound : rank w u≤top w (4+j))
    (next : rim w (j+1)-u∈northSteps (4+j)) : u=rim w j := by
  cases w <;> by_cases ev : (4+j)%2=0
  all_goals
    simp [northSteps,ev] at next
    dsimp [rank,top,level] at bound
    first
    | rcases next with eq|eq <;> have x:=congrArg Prod.fst eq <;> have y:=congrArg Prod.snd eq <;>
        apply Prod.ext <;> dsimp [rim] at * <;> omega
    | have x:=congrArg Prod.fst next; have y:=congrArg Prod.snd next
      apply Prod.ext <;> dsimp [rim] at * <;> omega

/-- Both staircases consist of genuine directed arrivals at the first
clock compatible with their height, including the initial inlet. -/
theorem vee (w : Bool) (H j : ℕ) (size : 2≤H) (early : 4+j≤H+2) :
    (rim w j,rim w ((j:ℤ)-1))∈(run (VNorth.stream H) (4+j)).live := by
  induction j with
  | zero =>
    have bit:=VNorth.first (H:=H) size 3
    have lit : northSite 4 3∈points (run (VNorth.stream H) 4) := by
      by_contra absent
      simp [VNorth.value,CensusBits.bit,absent] at bit
    obtain ⟨u,tip⟩:=point_mem.mp lit
    have a:=incoming (t:=3) tip
    have b:=a.prev.1
    have hd:=a.head
    have eq : u=(3,1) := by
      apply Prod.ext <;> dsimp [northSite,heading] at * <;> omega
    subst u
    cases w <;> exact tip
  | succ j ih =>
    have old := ih (by omega)
    let p:=rim w j
    let q:=rim w ((j:ℤ)+1)
    let t:=4+j
    have ib : VNorth.band (t+1) q := by
      cases w <;> dsimp [q,t,VNorth.band,rim] <;> omega
    have star : neighbors (accepted (VNorth.stream H) (t+1) (run (VNorth.stream H) t)) q={p} := by
      ext u
      rw [VNorth.northNbr (by dsimp [t]; omega) (by dsimp [t]; omega) ib,𝒢                   ]
      constructor
      · rintro ⟨lit,mv⟩
        obtain ⟨prev,hot⟩:=point_mem.mp lit
        exact onlyNorth (liveRank hot w) mv
      · rintro rfl; exact ⟨point_mem.mpr ⟨_,old⟩,northMove w j⟩
    have vac : q∉vertices (run (VNorth.stream H) t).edges := by
      apply VNorth.clear <;> cases w <;> dsimp [q,t,rim] <;> omega
    have perm : (VNorth.stream H).allowed q=true := by
      cases w <;> simp [q,rim,VNorth.stream,lower,oneSide,insideCap,looseCap] <;> omega
    have hot : (q,p)∈(run (VNorth.stream H) (t+1)).live :=
      memArrivals.mpr ⟨vac,perm,by rw [star]; simp,by rw [star]; simp⟩
    simpa only [q,p,t,Nat.cast_succ,add_sub_cancel_right,𝓆            ] using hot

theorem straight (H j : ℕ) (size : 2≤H) (early : 4+j≤H+2) :
    (rim false j,rim false ((j:ℤ)-1))∈(run (lower H (axialRear H)) (4+j)).live :=
  (NorthEast.records (NorthEast.vWest H) (NorthEast.straightWest H) (4+j) _ _
    (rimRank false j)).mp (vee false H j size early)

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SlantWaveFacts
end SlantWaveFacts
open SlantWaveFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem SlantWaveFacts.batchCanon {h c t} {e} (he : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    mkEdge e.1 e.2=e := by
  obtain ⟨hf,_⟩:=𝒞.mp                 he
  obtain ⟨raw,_⟩:=𝒞.mp                 hf
  obtain ⟨v,w,rfl,_⟩:=offerOrigin (liveColor h c t) raw
  exact canon_mk _ _

theorem slantNeighbor {h t : ℕ} {c : ℤ} {q u : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    u∈neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q ↔
    (u∈points (run (oneSide h c) t) ∧ q-u∈slantSteps t) ∨ mkEdge u q∈oneJet h (t+1) c := by
  rw [neighbor_mk (fun _ he => batchCanon he),mk_swap u q,slantAccepted high right above]
  constructor
  · intro raw
    rcases 𝒦.mp                raw with base|jet
    · obtain ⟨⟨v,w⟩,hl,branch⟩:=𝒜.mp                  base
      obtain ⟨b,hb,eq⟩:=𝒥.mp                branch
      obtain ⟨bound,old⟩:=allTips h c t v w hl
      have dir:=nextDirection old (𝒬.mp                 hb)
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
        · obtain eq:=𝒢.mp                    step
          have a:=congrArg Prod.fst eq; have b:=congrArg Prod.snd eq
          dsimp at a b; omega
        · simp only [𝒩                ,𝒢                   ] at step
          rcases step with eq|eq <;> have a:=congrArg Prod.fst eq <;> have b:=congrArg Prod.snd eq <;>
            dsimp at a b <;> omega
      have turn:=slantTurns hl prior step
      apply 𝒱                    
      refine 𝒜.mpr                  ⟨(u,v),hl,𝒥.mpr                ⟨q-u,𝒬.mpr                 turn,?_⟩⟩
      change mkEdge u (u+(q-u))=_
      have eq : u+(q-u)=q := by abel
      rw [eq]
    · exact 𝒪                      _ jet

def slantParents (h t : ℕ) (c : ℤ) (q : Point) : Finset Point :=
  (((slantSteps t).image fun b => q-b).filter fun p => p∈points (run (oneSide h c) t)) ∪
    neighbors (oneJet h (t+1) c) q

private theorem SlantWaveFacts.jetCanon (h t : ℕ) (c : ℤ) : ∀ e∈oneJet h t c, mkEdge e.1 e.2=e := by
  intro e he
  unfold oneJet at he
  split at he
  · obtain rfl:=𝒢.mp                    he; exact canon_mk _ _
  · simp at he

theorem slantStar {h t : ℕ} {c : ℤ} {q : Point}
    (high : q.1+q.2=level (t+1)) (right : 1<q.1) (above : (q.1-1)/2<q.2) :
    neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q=slantParents h t c q := by
  ext p
  rw [slantNeighbor high right above]
  simp only [slantParents,𝒦               ,𝒞                ,𝒥               ,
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
    obtain ⟨u,hu⟩:=𝓈.mp               (by omega : 0<(neighbors (accepted (oneSide h c) (t+1) (run (oneSide h c) t)) q).card)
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
  simp only [𝒢                   ,exists_eq_left]
  rcases mk_cases a b with eq|eq <;> rw [eq] <;> dsimp
  all_goals by_cases j1 : j=1
  all_goals first
    | rw [if_pos j1,𝒢                   ]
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
    obtain ⟨k,rfl⟩:=𝒵                             zero
    have eq : pupil i (k+1+1)-(0,1)=pupil i (k+1)+(1,1) := by
      apply Prod.ext <;> dsimp [pupil,slantNode] <;> omega
    rw [eq,show nodeClock i (k+1+1)-1=nodeClock i (k+1)+1 by dsimp [nodeClock]; omega]
    apply midValue (by omega)
    dsimp [pupil,slantNode] at cap ⊢; omega

private theorem SlantPascalFacts.leftValue {h j : ℕ} {c : ℤ} (size : nodeClock 0 (j+1)≤2*h)
    (cap : (pupil 0 (j+1)).1+(pupil 0 (j+1)).2<c) :
    nodeValue h c 0 (j+1)=nodeValue h c 0 j := by
  simp only [nodeValue,if_neg (𝓗                j)]
  rw [nodeRec (by omega) size cap]
  simp only [eastZero,zero_add]
  exact northSlot cap

private theorem SlantPascalFacts.interiorValue {h i j : ℕ} {c : ℤ} (size : nodeClock (i+1) (j+1)≤2*h)
    (cap : (pupil (i+1) (j+1)).1+(pupil (i+1) (j+1)).2<c) :
    nodeValue h c (i+1) (j+1)=nodeValue h c i (j+1)+nodeValue h c (i+1) j := by
  rw [show nodeValue h c (i+1) (j+1)=_ from if_neg (𝓗                j),nodeRec (by omega) size cap]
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
        simpa only [Primary.cell,𝓜           ,Int.natCast_zero,zero_sub] using (extremes n).2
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
  apply 𝒱                    
  exact 𝒜.mpr                  ⟨(p,u),hl,𝒥.mpr                ⟨b,𝒬.mpr                 turn,rfl⟩⟩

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
  exact 𝒞.mpr                 ⟨raw,rfl,fresh,fun hx => clear hx.2⟩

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
  apply 𝒪                     
  apply northSourceClear (p:=p) (by omega) (by dsimp [p]; omega) (by dsimp; omega)
    right (by dsimp [p] at xb ⊢; omega) (by dsimp [p] at xb ⊢; omega) raw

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
  simp only [slantSteps,if_pos even,𝒢                   ] at inc
  have ux:=congrArg Prod.fst inc
  have uy:=congrArg Prod.snd inc
  have eq : u=p := by apply Prod.ext <;> dsimp at ux uy ⊢ <;> omega
  simpa only [eq] using hl
end ToothpickGrowth.Room.Frozen.AxialChamber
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
    apply 𝓀.mpr              ; simp [ptLe,put]
  unfold mkEdge; rw [ord]; split <;> rfl

@[simp] theorem opposite (o : Point) (e : Edge) : oppDiag (edge o e)=edge o (oppDiag e) :=
  (edgeMk o (e.1.1,e.2.2) (e.2.1,e.1.2)).symm
@[simp] theorem diag (o : Point) (e : Edge) : isDiag (edge o e)=isDiag e := by
  apply 𝓀.mpr              ; simp [isDiag,edge,put]

theorem star (o : Point) (A : Finset Edge) (p u : Point) :
    put o u∈neighbors (edges o A) (put o p) ↔ u∈neighbors A p := by
  rw [neighbor_iff,neighbor_iff]
  constructor
  · rintro ⟨e,hit,inc⟩
    obtain ⟨f,real,rfl⟩ := 𝒥.mp                hit
    exact ⟨f,real,by simpa only [edge,putInj] using inc⟩
  · rintro ⟨e,hit,inc⟩
    exact ⟨edge o e,(memEdges o e A).mpr hit,by simpa only [edge,putInj] using inc⟩

theorem mappedStar (o : Point) (A : Finset Edge) (p : Point) :
    neighbors (edges o A) (put o p)=(neighbors A p).image (put o) := by
  ext u
  obtain ⟨u,rfl⟩ : ∃q,put o q=u := ⟨pull o u,putPull o u⟩
  simp [star,𝒥               ]

theorem occupied (o : Point) (A : Finset Edge) (p : Point) :
    put o p∈vertices (edges o A) ↔ p∈vertices A := by
  rw [vertex_iff,vertex_iff,mappedStar]
  constructor
  · rintro ⟨v,h⟩; obtain ⟨u,hu,_⟩ := 𝒥.mp                h; exact ⟨u,hu⟩
  · rintro ⟨u,h⟩; exact ⟨put o u,𝒲                       _ h⟩

theorem degree (o : Point) (A : Finset Edge) (p : Point) :
    (neighbors (edges o A) (put o p)).card=(neighbors A p).card := by
  rw [mappedStar,𝒹                             ]; exact fun _ _ h => putInj.mp h

theorem branch (o p u : Point) (e : Edge) :
    edge o e∈branches (put o p) (put o u) ↔ e∈branches p u := by
  have dx : (put o p).1-(put o u).1=p.1-u.1 := by dsimp [put]; omega
  have dy : (put o p).2-(put o u).2=p.2-u.2 := by dsimp [put]; omega
  have dst (b : Point) : ((put o p).1+b.1,(put o p).2+b.2)=put o (p.1+b.1,p.2+b.2) := by
    dsimp [put]; apply Prod.ext <;> dsimp <;> omega
  simp only [branches,dx,dy,𝒥               ,dst,←edgeMk,edgeInj]

def script (o : Point) (P : Script) : Script where
  walls := edges o P.walls
  jetsAt t := edges o (P.jetsAt t)
  seeds := edges o P.seeds
  allowed p := P.allowed (pull o p)
  allowsEdge e := P.allowsEdge (down o e)

def state (o : Point) (z : State) : State := ⟨edges o z.edges,edges o z.live⟩

theorem offersIff (o : Point) (P : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈offers (script o P) t (state o z) ↔ e∈offers P t z := by
  simp only [offers,𝒦               ,𝒜                 ,script,state,memEdges]
  apply or_congr_left
  constructor
  · rintro ⟨v,hv,branchAt⟩
    obtain ⟨f,old,rfl⟩ := 𝒥.mp                hv
    exact ⟨f,old,(branch _ _ _ _).mp branchAt⟩
  · rintro ⟨v,hv,branchAt⟩
    exact ⟨edge o v,(memEdges o v _).mpr hv,(branch _ _ _ _).mpr branchAt⟩

theorem freeIff (o : Point) (P : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈free (script o P) t (state o z) ↔ e∈free P t z := by
  unfold free
  rw [𝒞                ,𝒞                ,offersIff]
  change (_ ∧ P.allowsEdge (down o (edge o e))=true ∧ edge o e∉edges o z.edges ∧
    ¬(isDiag (edge o e)=true ∧ oppDiag (edge o e)∈edges o z.edges)) ↔ _
  simp only [downEdge,diag,opposite,memEdges]

theorem acceptedIff (o : Point) (P : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈accepted (script o P) t (state o z) ↔ e∈accepted P t z := by
  simp only [accepted,𝒞                ,freeIff,opposite,diag]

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
    · simp [edges,A,𝓊                 ]
    · ext e
      obtain ⟨⟨p,u⟩,rfl⟩ : ∃f,edge o f=e := ⟨down o e,edgeDown o e⟩
      rw [memEdges]
      change (put o p,put o u)∈arrivals (script o P) (edges o z.edges) (edges o A) ↔ _
      rw [memArrivals,memArrivals,occupied,degree,star]
      simp [script]

end ToothpickGrowth.Room.Primary.Shift
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.Forward
namespace ForwardBackFacts
end ForwardBackFacts
open ForwardBackFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary NorthEast

def atLip (D : ℕ) (j : ℕ) : Point := (2*(D:ℤ)+1-j,(D:ℤ)+j)
def place (D : ℕ) (p : Point) : Point := (2*(D:ℤ)+p.1,(D:ℤ)+p.2)

private theorem ForwardBackFacts.row (k i j : ℕ) (sum : i+j=2^k-1) : cell i j≠0 := by
  have pos : 0<(2:ℕ)^k := by positivity
  have cast : (((2:ℕ)^k):ℤ)=(2:ℤ)^k := by norm_cast
  have cc : (i:ℤ)+j=(2:ℤ)^k-1 := by omega
  have on : supported ((2:ℤ)^k) ((i:ℤ)-j) := by dsimp [supported]; omega
  rw [cell,sum,fullPascal,if_pos on]; exact one_ne_zero

theorem newLink (k j : ℕ) (size : 2≤2^k) (idx : j<2^k) (delta : Point)
    (step : delta=(0,1) ∨ 0<j ∧ delta=(1,0))
    {R : Finset Edge} (rearSymm : Edges (2*(2^k:ℕ)) R) (west : West R) :
    let D : ℕ := 2^k
    mkEdge (atLip D j) (atLip D j+delta)∈(run (standard (2*D) R) (2*D+2)).edges := by
  let D : ℕ := 2^k
  let H := 2*D
  have jD : j<D := idx
  have largeD : 2≤D := size
  have widthH : H=2*D := rfl
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  let p := atLip D j
  let q := p+delta
  change mkEdge p q∈(run (standard H R) (H+2)).edges
  have visibleE : visible H (mkEdge p q) := visibleMk.mpr (Or.inl (by dsimp [p,atLip,H]; change j<D at idx; omega))
  have agree0 := (standardFits H (H+2) rearSymm).edges _ visibleE
  have agree1 := (lowerPhase H R (H+2) le_rfl).edges _ visibleE
  apply agree0.mp; apply agree1.mpr; apply 𝒪                     
  have face : q.1+q.2=level (H+1+1) := by
    rcases step with rfl|⟨_,rfl⟩ <;> dsimp [q,p,atLip,H,level] <;> omega
  apply (addedEq (straightWest H) west (records (straightWest H) west (H+1)) face).mp
  change mkEdge p q∈accepted (oneSide H (looseCap H)) (H+1+1) _
  apply (slantAccepted face (by rcases step with rfl|⟨_,rfl⟩ <;> dsimp [q,p,atLip] <;> omega)
    (by rcases step with rfl|⟨_,rfl⟩ <;> dsimp [q,p,atLip] <;> omega)).mpr
  by_cases pos : 0<j
  · let i := D-1-j
    have sum : i+j=2^k-1 := by dsimp [i,D]; omega
    have clock : nodeClock i j=H := by dsimp [nodeClock,i,H,D]; omega
    have isum : i+j+1=D := by dsimp [i]; omega
    have castSum : (i:ℤ)+j+1=D := by exact_mod_cast isum
    have here : pupil i j+(1,1)=p := by
      apply Prod.ext <;> dsimp [pupil,slantNode,p,atLip] <;> omega
    have cap : (pupil i j).1+(pupil i j).2+2<looseCap H := by
      dsimp [pupil,slantNode,looseCap]; omega
    have source := slantOddRecord (h:=H) (c:=looseCap H) pos (by omega : nodeClock i j≤2*H) cap (row k i j sum)
    have hd : delta∈branchDirs ((pupil i j+(1,1)).1-(pupil i j).1,(pupil i j+(1,1)).2-(pupil i j).2) := by
      rcases step with rfl|⟨_,rfl⟩ <;> simp [branchDirs]
    have add := offeredTurn (s:=oneSide H (looseCap H)) (t:=nodeClock i j+1+1) source hd
    change mkEdge (pupil i j+(1,1)) (pupil i j+(1,1)+delta)∈_ at add
    rwa [here,clock] at add
  · have zero : j=0 := by omega
    have up : delta=(0,1) := step.elim id (fun v => (pos v.1).elim)
    subst j; subst delta
    apply 𝒪                     
    change mkEdge p q∈oneJet H (H+1+1) (looseCap H)
    rw [oneJet,if_pos (by dsimp only [looseCap]; push_cast; omega),𝒢                   ]
    congr 1 <;> apply Prod.ext <;> dsimp [p,q,atLip] <;> omega

/-- The entire translated V wall can be frozen at the midpoint. Before
this time it may be absent; every stated edge is present by this tick. -/
theorem backInstalled (k : ℕ) (size : 2≤2^k) {R : Finset Edge}
    (sym : Edges (2*(2^k:ℕ)) R) (west : West R) {e : Edge} (wall : e∈vRear (2^k)) :
    let D : ℕ := 2^k
    mkEdge (place D e.1) (place D e.2)∈(run (standard (2*D) R) (2*D+2)).edges := by
  let D : ℕ := 2^k
  let H := 2*D
  let S := (run (standard H R) (H+2)).edges
  have mirror := (runSym (standardSym H sym) (H+2)).1
  have lift {p q : Point} (h : mkEdge (place D p) (place D q)∈S) :
      mkEdge (place D (mkEdge p q).1) (place D (mkEdge p q).2)∈S := by
    rcases mk_cases p q with ord|ord <;> rw [ord]
    · exact h
    · exact mk_swap _ _ ▸ h
  have doubles {p q : Point} (h : mkEdge (place D p) (place D q)∈S) :
      mkEdge (place D (point D p)) (place D (point D q))∈S := by
    have f (v : Point) : point H (place D v)=place D (point D v) := by
      apply Prod.ext <;> dsimp [place,point,H] <;> omega
    have m := (mirror _).mpr h
    rwa [reflMk,f,f] at m
  obtain ⟨j,lt,h⟩ := 𝒜.mp                  wall
  have idx := 𝒯.mp                lt
  let a : Point := (1-(j:ℤ),(j:ℤ))
  let b : Point := (1-(j:ℤ),(j:ℤ)+1)
  let c : Point := (-(j:ℤ),(j:ℤ)+1)
  have ab : mkEdge (place D a) (place D b)∈S := by
    have w:=newLink k j size idx (0,1) (Or.inl rfl) sym west
    have aa : atLip D j=place D a := by apply Prod.ext <;> dsimp [atLip,place,a] <;> omega
    have bb : atLip D j+(0,1)=place D b := by apply Prod.ext <;> dsimp [atLip,place,b] <;> omega
    change mkEdge (atLip D j) (atLip D j+(0,1))∈_ at w; rwa [bb,aa] at w
  have bc (next : j+1<2^k) : mkEdge (place D b) (place D c)∈S := by
    have w:=newLink k (j+1) size next (1,0) (Or.inr ⟨by omega,rfl⟩) sym west
    have cc : atLip D (j+1)=place D c := by apply Prod.ext <;> dsimp [atLip,place,c] <;> omega
    have bb : atLip D (j+1)+(1,0)=place D b := by apply Prod.ext <;> dsimp [atLip,place,b] <;> omega
    change mkEdge (atLip D (j+1)) (atLip D (j+1)+(1,0))∈_ at w
    rw [bb,cc] at w; exact mk_swap _ _ ▸ w
  change mkEdge (place D e.1) (place D e.2)∈S
  change e∈(if j+1<2^k then
    {mkEdge a b,mkEdge b c,mkEdge (point D a) (point D b),mkEdge (point D b) (point D c)}
    else {mkEdge a b,mkEdge (point D a) (point D b)}) at h
  split at h
  · rename_i next; simp only [𝒩                ,𝒢                   ] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact lift ab
    · exact lift (bc next)
    · exact lift (doubles ab)
    · exact lift (doubles (bc next))
  · simp only [𝒩                ,𝒢                   ] at h
    rcases h with rfl|rfl
    · exact lift ab
    · exact lift (doubles ab)

end ToothpickGrowth.Room.Frozen.Horizontal.Forward
end

section
namespace ToothpickGrowth.Room.Frozen.CornerReplay
namespace CornerReplayFacts
end CornerReplayFacts
open CornerReplayFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def visible (I : Point → Prop) (e : Edge) : Prop :=
  I e.1 ∨ I e.2 ∨ I (e.1.1,e.2.2) ∨ I (e.2.1,e.1.2)

theorem onMk {I : Point→Prop} {p q : Point} :
    visible I (mkEdge p q) ↔ I p ∨ I q ∨ I (p.1,q.2) ∨ I (q.1,p.2) := by
  rcases mk_cases p q with h|h <;> rw [h] <;> dsimp [visible] <;> tauto

theorem onOpp (I : Point→Prop) (e : Edge) : visible I (oppDiag e) ↔ visible I e := by
  obtain ⟨⟨x,y⟩,⟨X,Y⟩⟩ := e
  change visible I (mkEdge (x,Y) (X,y)) ↔ _; rw [onMk]; dsimp [visible]; tauto

structure Fits (I : Point→Prop) (a b : State) : Prop where
  past {e} : visible I e → (e∈a.edges ↔ e∈b.edges)
  live {p u : Point} : I p → ((p,u)∈a.live ↔ (p,u)∈b.live)

def sources (I : Point→Prop) (z : State) : Prop :=
  ∀ p u, (p,u)∈z.live → ∀ e∈branches p u, visible I e → I p

private theorem CornerReplayFacts.star {I : Point→Prop} {A B : Finset Edge}
    (same : ∀ e, visible I e → (e∈A ↔ e∈B)) {p : Point} (inside : I p) :
    neighbors A p=neighbors B p := by
  ext u; rw [neighbor_iff,neighbor_iff]
  have use {e : Edge} (ends : e.1=p ∧ e.2=u ∨ e.1=u ∧ e.2=p) :=
    same e (ends.elim (fun x => Or.inl (x.1 ▸ inside)) (fun y => Or.inr (Or.inl (y.2 ▸ inside))))
  exact ⟨fun ⟨e,m,ends⟩ => ⟨e,(use ends).mp m,ends⟩,fun ⟨e,m,ends⟩ => ⟨e,(use ends).mpr m,ends⟩⟩

theorem step {I : Point→Prop} {a b : Script} {t u : ℕ} {g l : State} (fit : Fits I g l)
    (jets : a.jetsAt t=b.jetsAt u) (perm : ∀ p, I p → a.allowed p=b.allowed p)
    (permit : ∀ e, visible I e → a.allowsEdge e=b.allowsEdge e)
    (world : sources I g) (localSrc : sources I l) :
    Fits I (advance a t g) (advance b u l) := by
  have off {e} (v : visible I e) : e∈offers a t g ↔ e∈offers b u l := by
    simp only [offers,𝒦               ,𝒜                 ,jets]
    apply or_congr_left
    exact ⟨fun ⟨⟨p,r⟩,tip,emit⟩ => ⟨(p,r),(fit.live (world _ _ tip _ emit v)).mp tip,emit⟩,
      fun ⟨⟨p,r⟩,tip,emit⟩ => ⟨(p,r),(fit.live (localSrc _ _ tip _ emit v)).mpr tip,emit⟩⟩
  have ok {e} (v : visible I e) : e∈free a t g ↔ e∈free b u l := by
    rw [free,free,𝒞                ,𝒞                ,off v,permit _ v,fit.past v,fit.past ((onOpp _ _).mpr v)]
  have acceptedEq (e) (v : visible I e) : e∈accepted a t g ↔ e∈accepted b u l := by
    rw [accepted,accepted,𝒞                ,𝒞                ,ok v,ok ((onOpp _ _).mpr v)]
  constructor
  · intro e v
    change e∈g.edges∪accepted _ _ _ ↔ e∈l.edges∪accepted _ _ _
    rw [𝒦               ,𝒦               ,fit.past v,acceptedEq e v]
  · intro p r inside
    change (p,r)∈arrivals a g.edges _ ↔ (p,r)∈arrivals b l.edges _
    rw [memArrivals,memArrivals,vertex_iff,vertex_iff,star (fun _ v => fit.past v) inside,
      star acceptedEq inside,perm p inside]

theorem run {I : Point→Prop} {a b : Script} (start shift : ℕ)
    (initial : Fits I (Frozen.run a start) (Frozen.run b shift))
    (gates : (∀ p, I p → a.allowed p=b.allowed p) ∧ (∀ e, visible I e → a.allowsEdge e=b.allowsEdge e))
    (inlets : ∀ t, a.jetsAt (start+t+1)=b.jetsAt (shift+t+1))
    (world : ∀ t, sources I (Frozen.run a (start+t)))
    (localSrc : ∀ t, sources I (Frozen.run b (shift+t))) (n : ℕ) :
    Fits I (Frozen.run a (start+n)) (Frozen.run b (shift+n)) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact step ih (inlets n) gates.1 gates.2 (world n) (localSrc n)

end ToothpickGrowth.Room.Frozen.CornerReplay
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.Forward
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary NorthEast

def offset (D : ℕ) : Point := (2*(D:ℤ),D)

def ahead (D : ℕ) (p : Point) : Prop :=
  3*(D:ℤ)+2<p.1+p.2 ∧ 3*(D:ℤ)+2<p.1+4*(D:ℤ)-p.2

theorem flipAhead (D : ℕ) (p : Point) : ahead D (point (2*(D:ℤ)) p) ↔ ahead D p := by
  dsimp [ahead,point]; omega

theorem flipCorner (D : ℕ) (e : Edge) :
    CornerReplay.visible (ahead D) (refl (2*(D:ℤ)) e) ↔ CornerReplay.visible (ahead D) e := by
  dsimp [refl]; split <;> dsimp [CornerReplay.visible,ahead,point] <;> omega

theorem lipShift (D i : ℕ) (up : Bool) :
    sideLip (2*D) up (2*D+i)=Shift.put (offset D) (sideLip D up i) := by
  cases up <;> apply Prod.ext <;> dsimp [sideLip,Shift.put,offset] <;> omega

theorem roofShift (D : ℕ) : Shift.edges (offset D) (axialRoofs D)⊆axialRoofs (2*D) := by
  rintro _ m
  obtain ⟨f,h,rfl⟩ := 𝒥.mp                m
  obtain ⟨i,idx,m⟩ := 𝒜.mp                  h
  have lt := 𝒯.mp                idx
  apply 𝒜.mpr                 ; refine ⟨2*D+i,𝒯.mpr                (by omega),?_⟩
  simp only [𝒩                ,𝒢                   ] at m ⊢
  rcases m with rfl|rfl
  · left; simp only [Shift.edgeMk,←lipShift,𝓆            ]
  · right; simp only [Shift.edgeMk,←lipShift,𝓆            ]

theorem roofAhead {D : ℕ} {e : Edge} (roof : e∈axialRoofs (2*D))
    (watch : CornerReplay.visible (ahead D) e) : e∈Shift.edges (offset D) (axialRoofs D) := by
  obtain ⟨i,idx,m⟩ := 𝒜.mp                  roof
  have lt := 𝒯.mp                idx
  have big : 2*D ≤ i := by
    simp only [𝒩                ,𝒢                   ] at m
    rcases m with rfl|rfl <;> rw [CornerReplay.onMk] at watch <;> dsimp [ahead,sideLip] at watch <;> omega
  obtain ⟨j,rfl⟩ := 𝓂                       big
  have sub : j<2*D := by omega
  apply 𝒥.mpr               
  simp only [𝒩                ,𝒢                   ] at m
  rcases m with rfl|rfl
  · refine ⟨_,𝒜.mpr                  ⟨j,𝒯.mpr                sub,𝒽                      ..⟩,?_⟩
    simp only [Shift.edgeMk,←lipShift,𝓆            ]
  · refine ⟨_,𝒜.mpr                  ⟨j,𝒯.mpr                sub,𝓏                        (𝓍                         _)⟩,?_⟩
    simp only [Shift.edgeMk,←lipShift,𝓆            ]

theorem afterJets (D t : ℕ) (age : 3≤t) {R W : Finset Edge} :
    (standard (2*D) R).jetsAt (2*D+t)=(Shift.script (offset D) (standard D W)).jetsAt t := by
  change unoriented (axialJets (2*D) (2*D+t))=Shift.edges (offset D) (unoriented (axialJets D t))
  have cond : (4≤2*D+t ∧ 2*D+t≤2*(2*D) ∧ (2*D+t)%2=0) ↔ (4≤t ∧ t≤2*D ∧ t%2=0) := by omega
  unfold axialJets; rw [if_congr cond rfl rfl]
  split
  · simp only [unoriented,𝓬                  ,𝓫                     ,Shift.edges,Shift.edgeMk]
    apply congrArg₂ Insert.insert
    · congr 1 <;> apply Prod.ext <;> dsimp [Shift.put,offset] <;> push_cast <;> omega
    · congr 1 <;> congr 1 <;> apply Prod.ext <;> dsimp [Shift.put,offset] <;> push_cast <;> omega
  · simp [unoriented,Shift.edges]

theorem awayRear {D : ℕ} {R : Finset Edge} (w : West R) {e : Edge} (m : e∈R) :
    ¬CornerReplay.visible (ahead D) e := by
  obtain ⟨a,b⟩ := w _ m
  dsimp [CornerReplay.visible,ahead]; omega

end ToothpickGrowth.Room.Frozen.Horizontal.Forward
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
  · apply 𝒱                     _
    rcases rear with ⟨xz,low,high,odd,Xz,ys⟩
    let i := (y/2).toNat
    have ic : (i:ℤ)=y/2 := 𝒳                   (by omega)
    apply 𝒜.mpr                 
    refine ⟨i,𝒯.mpr                (by omega),?_⟩
    simp only [𝒩                ,𝒢                   ]
    rcases ys with l|r
    · left; congr 1 <;> apply Prod.ext <;> dsimp at * <;> omega
    · right; congr 1 <;> apply Prod.ext <;> dsimp at * <;> omega
  · apply 𝒪                      _
    obtain ⟨lo,hi,step,even,l|u⟩ := roof
    all_goals
      let i := (x-1).toNat
      have ic : (i:ℤ)=x-1 := 𝒳                   (by omega)
      apply 𝒜.mpr                 
      refine ⟨i,𝒯.mpr                (by omega),?_⟩
      simp only [𝒩                ,𝒢                   ]
    · left; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] at * <;> omega
    · right; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] at * <;> omega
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
  apply 𝒜.mpr                 
  refine ⟨_,installed,?_⟩
  rcases mk_cases a b with m|m <;> rw [m] <;> simp only [𝒩                ,𝒢                   ] <;> tauto

theorem sideStaticSite {H : ℕ} (hp : 0<H) {p : Point} (on : sideVertex (2*H) p) :
    p∈vertices (Frozen.axial H).walls := by
  rcases p with ⟨x,y⟩
  rcases on with rear|roof
  · dsimp at rear
    let i := (min (y/2) ((H:ℤ)-1)).toNat
    have index : (i:ℤ)=min (y/2) ((H:ℤ)-1) := 𝒳                   (by omega)
    let j : ℤ := 2*(i:ℤ)+1
    have pair (b : ℤ) (h : b=j-1 ∨ b=j+1) : mkEdge (0,j) (1,b)∈(Frozen.axial H).walls := by
      apply 𝒱                     _
      apply 𝒜.mpr                 
      exact ⟨i,𝒯.mpr                (by omega),by
        rcases h with rfl|rfl <;> simp [j]⟩
    by_cases odd : y%2=1
    · apply eitherEndpoint (pair (j-1) (Or.inl rfl)); left
      apply Prod.ext <;> dsimp [j] <;> omega
    · apply eitherEndpoint (pair y (by dsimp [j]; omega)); right
      apply Prod.ext <;> dsimp <;> omega
  · dsimp at roof
    let i := ((x-1).toNat)
    have ic : (i:ℤ)=x-1 := 𝒳                   (by omega)
    have hold (up : Bool) : sideLip H up i∈vertices (Frozen.axial H).walls := by
      let k := min i (2*H-1)
      have installed : mkEdge (sideLip H up k) (sideLip H up (k+1))∈(Frozen.axial H).walls := by
        apply 𝒪                      _
        apply 𝒜.mpr                 
        refine ⟨k,𝒯.mpr                (by dsimp [k]; omega),?_⟩
        cases up <;> simp
      apply eitherEndpoint installed
      by_cases top : i=2*H
      · right; congr 1; dsimp [k]; omega
      · left; congr 1; dsimp [k]; omega
    rcases roof.2.2 with low|hi
    · convert hold false using 1; apply Prod.ext <;> dsimp [sideLip] <;> omega
    · convert hold true using 1; apply Prod.ext <;> dsimp [sideLip] <;> omega
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.Hull
namespace HullGeometryFacts
end HullGeometryFacts
open HullGeometryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber
open ToothpickGrowth.Room.Oblique (vRank axialNoEntry)

def vInside (H : ℕ) (p : Point) : Prop :=
  2<vRank H p ∧ p.1≤2*p.2 ∧ p.1≤2*(2*(H:ℤ)-p.2)

theorem vertical {H : ℕ} {p : Point} (m : vInside H p) : 0<p.2 ∧ p.2<2*(H:ℤ) := by
  dsimp [vInside,vRank] at m; omega

theorem roofSite {H : ℕ} (size : 0<H) {p : Point} (x0 : 1≤p.1) (xe : p.1≤2*(H:ℤ)+1)
    (roof : p.2=(p.1-1)/2 ∨ p.2=2*(H:ℤ)-(p.1-1)/2) : p∈vertices (axialRoofs H) := by
  let i := (p.1-1).toNat
  have ii : (i:ℤ)=p.1-1 := by dsimp [i]; omega
  have hold (up : Bool) : sideLip H up i∈vertices (axialRoofs H) := by
    let j := min i (2*H-1)
    have s : mkEdge (sideLip H up j) (sideLip H up (j+1))∈axialRoofs H := by
      apply 𝒜.mpr                 ; refine ⟨j,𝒯.mpr                (by dsimp [j]; omega),?_⟩
      cases up <;> simp
    by_cases less : i<2*H
    · have h : j=i := by dsimp [j]; omega
      rw [←h]; exact (bothVertices s).1
    · have h : j+1=i := by dsimp [j]; omega
      rw [←h]; exact (bothVertices s).2
  rcases roof with low|hi
  · have atP : sideLip H false i=p := by apply Prod.ext <;> dsimp [sideLip] <;> omega
    exact atP ▸ hold false
  · have atP : sideLip H true i=p := by apply Prod.ext <;> dsimp [sideLip] <;> omega
    exact atP ▸ hold true

theorem roofDiag {H : ℕ} {p q : Point} (lo : 1≤p.1) (hi : p.1≤2*(H:ℤ))
    (step : q.1=p.1+1) (even : p.1%2=0)
    (row : (p.2=(p.1-1)/2 ∧ q.2=p.1/2) ∨
      (p.2=2*(H:ℤ)-(p.1-1)/2 ∧ q.2=2*(H:ℤ)-p.1/2)) :
    mkEdge p q∈axialRoofs H := by
  let i := (p.1-1).toNat
  have ii : (i:ℤ)=p.1-1 := by dsimp [i]; omega
  apply 𝒜.mpr                 ; refine ⟨i,𝒯.mpr                (by omega),?_⟩
  simp only [𝒩                ,𝒢                   ]
  rcases row with a|b
  · left; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] <;> omega
  · right; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] <;> omega

private theorem HullGeometryFacts.subVertices {S T : Finset Edge} (inc : S⊆T) {p} (m : p∈vertices S) : p∈vertices T := by
  obtain ⟨e,h,ep⟩ := 𝒜.mp                  m; exact 𝒜.mpr                  ⟨e,inc h,ep⟩

/-- A unit step leaving through either sloping roof must end on its wall
or cross its diagonal. The argument only assumes a prior point between
the two roofs and strictly inside the two endpoint heights. -/
theorem roofEscape {H : ℕ} {p q : Point} (high : 0<p.2 ∧ p.2<2*(H:ℤ))
    (pLo : p.1≤2*p.2) (pHi : p.1≤2*(2*(H:ℤ)-p.2)) (adj : Adjacent p q)
    (escape : 2*q.2<q.1 ∨ 2*(2*(H:ℤ)-q.2)<q.1) :
    q∈vertices (axialRoofs H) ∨ Blocked (axialRoofs H) (mkEdge p q) := by
  obtain ⟨x,X,y,Y⟩ := adj
  have lim : p.1≤2*(H:ℤ) := by omega
  rcases escape with lower|upper
  · by_cases on : q.2=(q.1-1)/2
    · exact Or.inl (roofSite (by omega) (by omega) (by omega) (Or.inl on))
    · right
      constructor
      · rw [diag_mk]; simp; omega
      · rw [opp_mk]
        apply roofDiag <;> dsimp <;> first | omega | exact Or.inl ⟨by omega,by omega⟩
  · by_cases on : q.2=2*(H:ℤ)-(q.1-1)/2
    · exact Or.inl (roofSite (by omega) (by omega) (by omega) (Or.inr on))
    · right
      constructor
      · rw [diag_mk]; simp; omega
      · rw [opp_mk]
        apply roofDiag <;> dsimp <;> first | omega | exact Or.inr ⟨by omega,by omega⟩

private theorem HullGeometryFacts.lowerRearSite {H : ℕ} {p : Point} (bottom : 0<p.2) (upper : p.2≤(H:ℤ))
    (atWall : (p.1+p.2=1 ∧ p.2≠(H:ℤ)) ∨ p.1+p.2=2) : p∈vertices (vRear H) := by
  have wall (i : ℕ) (idx : i<H) :
      mkEdge (1-(i:ℤ),(i:ℤ)) (1-(i:ℤ),(i:ℤ)+1)∈vRear H := by
    apply 𝒜.mpr                 ; refine ⟨i,𝒯.mpr                idx,?_⟩
    dsimp only; split <;> exact 𝒽                      ..
  rcases atWall with a|b
  · let i := p.2.toNat
    have ii : (i:ℤ)=p.2 := by dsimp [i]; omega
    have pt : (1-(i:ℤ),(i:ℤ))=p := Prod.ext (by omega) ii
    rw [←pt]; exact (bothVertices (wall i (by omega))).1
  · let i:=(p.2-1).toNat
    have ii : (i:ℤ)=p.2-1 := by dsimp [i]; omega
    have pt : (1-(i:ℤ),(i:ℤ)+1)=p := Prod.ext (by omega) (by omega)
    rw [←pt]; exact (bothVertices (wall i (by omega))).2

theorem vRearSite {H : ℕ} {p : Point} (inside : 0<p.2 ∧ p.2<2*(H:ℤ))
    (wall : vRank H p=1 ∧ p.2≠(H:ℤ) ∨ vRank H p=2) : p∈vertices (vRear H) := by
  by_cases low : p.2≤(H:ℤ)
  · apply lowerRearSite inside.1 low
    dsimp [vRank] at wall; omega
  · apply (vertex (vRearSym H) p).mp
    apply lowerRearSite <;> dsimp [point,vRank] at * <;> omega

theorem noExitV {H : ℕ} {p q : Point} (inner : vInside H p) (outer : ¬vInside H q) (adj : Adjacent p q) :
    q∈vertices (standard H (vRear H)).walls ∨ Blocked (standard H (vRear H)).walls (mkEdge p q) := by
  have span:=vertical inner
  by_cases roof : 2*q.2<q.1 ∨ 2*(2*(H:ℤ)-q.2)<q.1
  · rcases roofEscape span inner.2.1 inner.2.2 adj roof with site|block
    · exact Or.inl (subVertices 𝓅                         site)
    · exact Or.inr ⟨block.1,𝒪                      _ block.2⟩
  · have low : vRank H q≤2 := by dsimp [vInside] at outer; omega
    have flip : Adjacent q p := by unfold Adjacent at *; omega
    obtain ⟨band,rank1,rank2,except⟩ := axialNoEntry H q p low inner.1 span flip
    have strict : 0<q.2 ∧ q.2<2*(H:ℤ) := by dsimp [vRank] at rank1; omega
    exact Or.inl (subVertices 𝒸                        (vRearSite strict (by omega)))

theorem noExitStraight {H : ℕ} (size : 0<H) {p q : Point} (inner : sideInside (2*H) p)
    (outer : ¬sideInside (2*H) q) (adj : Adjacent p q) :
    q∈vertices (standard H (axialRear H)).walls ∨ Blocked (standard H (axialRear H)).walls (mkEdge p q) := by
  have flip : Adjacent q p := by unfold Adjacent at *; omega
  rcases sideBarrier (by omega) inner outer flip with old|⟨dx,dy,block⟩
  · exact Or.inl (sideStaticSite size old)
  · right; constructor
    · simp [diag_mk,Ne.symm dx,Ne.symm dy]
    · rw [opp_mk]
      rcases block with one|other
      · rw [mk_swap (q.1,p.2) (p.1,q.2)]; exact sideWallDiag one
      · exact sideWallDiag other

end ToothpickGrowth.Room.Frozen.Horizontal.Hull
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.Hull
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

def rear (H : ℕ) (vee : Bool) := if vee then vRear H else axialRear H
def domain (H : ℕ) (vee : Bool) (p : Point) := if vee then vInside H p else sideInside (2*H) p

theorem noExit (H : ℕ) (vee : Bool) (size : 0<H) {p q : Point} (inP : domain H vee p)
    (out : ¬domain H vee q) (adj : Adjacent p q) :
    q∈vertices (standard H (rear H vee)).walls ∨ Blocked (standard H (rear H vee)).walls (mkEdge p q) := by
  cases vee
  · exact noExitStraight size inP out adj
  · exact noExitV inP out adj

theorem feed (H t : ℕ) (vee : Bool) {p q : Point} (jet : (p,q)∈axialJets H t) :
    p∈vertices (axialRoofs H) ∧ domain H vee q := by
  unfold axialJets at jet; split at jet
  next h =>
    simp only [𝒩                ,𝒢                   ,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      constructor
      · apply roofSite <;> (try dsimp) <;> omega
      · cases vee <;> dsimp [domain,vInside,sideInside,ToothpickGrowth.Room.Oblique.vRank] <;> omega
  next => simp at jet

theorem activeDomain (H : ℕ) (vee : Bool) (size : 0<H) (t : ℕ) (q u : Point)
    (hit : (q,u)∈(run (standard H (rear H vee)) t).live) : domain H vee q := by
  let s := standard H (rear H vee)
  induction t generalizing q u with
  | zero => simp [run,initial,standard] at hit
  | succ t ih =>
    obtain ⟨absent,_,_,near⟩ := memArrivals.mp hit
    have adj : Adjacent q u := Mirror.shortRun (s:=s) (by simp [s,Mirror.ShortLive,standard])
      (fun k => (jetFacts H k).2) (t+1) q u hit
    obtain ⟨e,add,ends⟩ := (neighbor_iff _ _ _).mp near
    have segment {p v : Point} (eq : mkEdge p v=e) : (p=q ∧ v=u) ∨ (p=u ∧ v=q) := by
      rcases mk_cases p v with o|o <;> rw [o] at eq <;> subst e <;> dsimp at ends <;> tauto
    have seen {w : Point} (old : w∈vertices s.walls) : w∈vertices (run s t).edges := by
      obtain ⟨ed,m,ep⟩ := 𝒜.mp                  old
      exact 𝒜.mpr                  ⟨ed,wallsRemain _ _ m,ep⟩
    have permitted := (𝒞.mp                 (𝒞.mp                 add).1)
    rcases 𝒦.mp                permitted.1 with dynamic|jet
    · obtain ⟨⟨p,z⟩,live,m⟩ := 𝒜.mp                  dynamic
      obtain ⟨b,_,eq⟩ := 𝒥.mp                m
      have current := ih p z live
      rcases segment eq with ⟨x,_⟩|⟨xu,xq⟩
      · exact x ▸ current
      · by_contra out
        change p=u at xu
        have dir : Adjacent p q := by rw [xu]; unfold Adjacent at *; omega
        rcases noExit H vee size current out dir with old|cut
        · exact absent (seen old)
        · have est : mkEdge p q=e := by rwa [xq] at eq
          have barred : Blocked s.walls e := est ▸ cut
          exact permitted.2.2.2 ⟨barred.1,wallsRemain _ _ barred.2⟩
    · obtain ⟨⟨p,v⟩,inlet,eq⟩ := 𝒥.mp                jet
      obtain ⟨wall,inside⟩ := feed H (t+1) vee inlet
      rcases segment eq with ⟨rfl,_⟩|⟨_,rfl⟩
      · obtain ⟨ed,m,ep⟩ := 𝒜.mp                  wall
        exact (absent (seen (𝒜.mpr                  ⟨ed,𝒪                      _ m,ep⟩))).elim
      · exact inside

theorem roofBound (H : ℕ) (vee : Bool) (size : 0<H) (t : ℕ) {q u : Point}
    (hit : (q,u)∈(run (standard H (rear H vee)) t).live) :
    0<q.2 ∧ q.2<2*(H:ℤ) ∧ q.1≤2*q.2 ∧ q.1≤2*(2*(H:ℤ)-q.2) := by
  have d := activeDomain H vee size t q u hit
  cases vee
  · change sideInside (2*(H:ℤ)) q at d; exact ⟨d.1,d.2.1,d.2.2.2⟩
  · change vInside H q at d; exact ⟨(vertical d).1,(vertical d).2,d.2⟩

end ToothpickGrowth.Room.Frozen.Horizontal.Hull
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.Forward
namespace ForwardSeamFacts
end ForwardSeamFacts
open ForwardSeamFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary NorthEast

theorem currentSubset (s : Script) (t n : ℕ) : (run s t).edges⊆(run s (t+n)).edges := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans 𝒸                       

private theorem ForwardSeamFacts.singleHistory {s : Script} {t : ℕ} {p u v : Point}
    (tip : (p,u)∈(run s (t+1)).live) (near : v∈neighbors (run s (t+1)).edges p) : v=u := by
  obtain ⟨vac,_,one,nbr⟩ := memArrivals.mp tip
  obtain ⟨e,past,ends⟩ := (neighbor_iff _ _ _).mp near
  rcases 𝒦.mp                past with old|newEdge
  · exact (vac ((vertex_iff _ _).mpr ⟨v,(neighbor_iff _ _ _).mpr ⟨e,old,ends⟩⟩)).elim
  · have n := (neighbor_iff _ _ _).mpr ⟨e,newEdge,ends⟩
    obtain ⟨q,only⟩ := 𝒻.mp                  one
    rw [only,𝒢                   ] at n nbr; exact n.trans nbr.symm

private theorem ForwardSeamFacts.nearOfLink {S : Finset Edge} {p q : Point} (mem : mkEdge p q∈S) : q∈neighbors S p := by
  apply (neighbor_iff _ _ _).mpr; refine ⟨_,mem,?_⟩
  rcases mk_cases p q with h|h <;> simp [h]

theorem quietLower (k n : ℕ) (size : 2≤2^k) {R : Finset Edge} (sym : Edges (2*(2^k:ℕ)) R) (west : West R)
    {p u : Point} (hit : (p,u)∈(run (standard (2*2^k) R) (2*2^k+2+n)).live)
    (bottom : (2^k:ℕ)<p.2) (top : p.2<2*(2^k:ℕ)) :
    p.1+p.2≠3*(2^k:ℕ)+1 ∧ p.1+p.2≠3*(2^k:ℕ)+2 := by
  let D : ℕ := 2^k
  let H := 2*D
  let A := (run (standard H R) (H+2+n)).edges
  have lo : (D:ℤ)<p.2 := bottom
  have hi : p.2<2*(D:ℤ) := top
  let j := (p.2-D).toNat
  have jy : (j:ℤ)=p.2-D := by dsimp [j]; omega
  have lim : j<D := by omega
  have pos : 0<j := by omega
  have get (i : ℕ) (lt : i<D) (b : Point) (dir : b=(0,1) ∨ 0 < i ∧ b=(1,0)) :
      mkEdge (atLip D i) (atLip D i+b)∈A :=
    currentSubset (standard H R) (H+2) n (newLink k i size lt b dir sym west)
  have only {v : Point} (m : mkEdge p v∈A) : v=u := by
    have clock : H+2+n=(H+1+n)+1 := by omega
    change (p,u)∈(run (standard H R) (H+2+n)).live at hit
    change mkEdge p v∈(run (standard H R) (H+2+n)).edges at m
    rw [clock] at hit m
    exact singleHistory hit (nearOfLink m)
  constructor
  · intro rank
    change p.1+p.2=3*(D:ℤ)+1 at rank
    have org : atLip D j=p := by apply Prod.ext <;> dsimp [atLip] <;> omega
    have north:=get j lim (0,1) (Or.inl rfl)
    have east:=get j lim (1,0) (Or.inr ⟨pos,rfl⟩)
    rw [org] at north east
    have eq := (only north).trans (only east).symm
    have x := congrArg Prod.fst eq; dsimp at x; omega
  · intro rank
    change p.1+p.2=3*(D:ℤ)+2 at rank
    have before : ((j-1:ℕ):ℤ)=(j:ℤ)-1 := by omega
    have north:=get (j-1) (by omega) (0,1) (Or.inl rfl)
    have east:=get j lim (1,0) (Or.inr ⟨pos,rfl⟩)
    have y : atLip D (j-1)+(0,1)=p := by apply Prod.ext <;> dsimp [atLip] <;> omega
    have x : atLip D j+(1,0)=p := by apply Prod.ext <;> dsimp [atLip] <;> omega
    rw [y,mk_swap] at north; rw [x,mk_swap] at east
    have eq := (only north).trans (only east).symm
    have z := congrArg Prod.fst eq; dsimp [atLip] at z; omega

theorem rearMirror (H : ℕ) (vee : Bool) : Edges H (Hull.rear H vee) := by
  cases vee
  · exact rearSym H
  · exact vRearSym H

theorem rearLeft (H : ℕ) (vee : Bool) : West (Hull.rear H vee) := by
  cases vee
  · exact straightWest H
  · exact vWest H

theorem sealedSources (k n : ℕ) (size : 2≤2^k) (vee : Bool) :
    let D : ℕ := 2^k
    CornerReplay.sources (ahead D) (run (standard (2*D) (Hull.rear (2*D) vee)) (2*D+2+n)) := by
  let D : ℕ := 2^k
  let H := 2*D
  let R := Hull.rear H vee
  let s := standard H R
  let t := H+2+n
  have sym : Edges H R := rearMirror H vee
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have low {p u : Point} (down : p.2<(H:ℤ)) (m : (p,u)∈(run s t).live) {e : Edge}
      (b : e∈branches p u) (look : CornerReplay.visible (ahead D) e) : ahead D p := by
    obtain ⟨a,dir,rfl⟩ := 𝒥.mp                b
    have near := direction_bounds (Mirror.shortRun (s:=s) (by simp [s,Mirror.ShortLive,standard])
      (fun i => (jetFacts H i).2) t p u m) (𝒬.mp                 dir)
    rw [CornerReplay.onMk] at look
    have possible : 3*(D:ℤ)+1≤p.1+p.2 := by dsimp [ahead] at look; omega
    have roof := (Hull.roofBound H vee (by dsimp [H,D]; positivity) t m).2.2.1
    have y : (D:ℤ)<p.2 := by omega
    have quiet := quietLower k n size (by simpa [H,D] using sym) (rearLeft H vee) m y (by omega)
    change p.1+p.2≠3*(D:ℤ)+1 ∧ p.1+p.2≠3*(D:ℤ)+2 at quiet
    dsimp [ahead]; omega
  change CornerReplay.sources (ahead D) (run s t)
  intro p u tip e b look
  have m : (p,u)∈(run s t).live := tip
  by_cases below : p.2<(H:ℤ)
  · exact low below m b look
  · have off := noAxis (standardSym H sym) (by simp [NoAxis,standard]) (fun i => (jetFacts H i).1) t p u m
    have lowerY : (point H p).2<(H:ℤ) := by dsimp [point]; omega
    have reflected := (runSym (standardSym H sym) t).2 p u |>.mpr m
    have watch : CornerReplay.visible (ahead D) (refl H e) := by rw [castH]; exact (flipCorner D e).mpr look
    have inside := low lowerY reflected (branchForward H b) watch
    rw [castH,flipAhead] at inside; exact inside

end ToothpickGrowth.Room.Frozen.Horizontal.Forward
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber

theorem historyMono (s : Script) {a b : ℕ} (le : a≤b) : (run s a).edges⊆(run s b).edges := by
  obtain ⟨n,rfl⟩:=𝓂                       le
  exact Forward.currentSubset s a n

theorem links {H t : ℕ} {R : Finset Edge} {p u : Point} (m : (p,u)∈(run (lower H R) (t+1)).live) :
    mkEdge u p∈(run (lower H R) (t+1)).edges := by
  have can {e : Edge} (a : e∈accepted (lower H R) (t+1) (run (lower H R) t)) : mkEdge e.1 e.2=e := by
    obtain ⟨P,Q,rfl,_⟩:=offered (𝒞.mp                 (𝒞.mp                 a).1).1
    exact canon_mk _ _
  rw [mk_swap p u]
  exact 𝒪                      _ ((neighbor_mk (fun _ h => can h) _ _).mp (memArrivals.mp m).2.2.2)

theorem uniqueNeighbor {s : Script} {t : ℕ} {p u v : Point}
    (a : (p,u)∈(run s (t+1)).live) (b : (p,v)∈(run s (t+1)).live) : u=v := by
  obtain ⟨q,one⟩:=𝒻.mp                  (memArrivals.mp a).2.2.1
  have x:=(memArrivals.mp a).2.2.2; have y:=(memArrivals.mp b).2.2.2
  rw [one,𝒢                   ] at x y
  exact x.trans y.symm

theorem vertexMono {A B : Finset Edge} (sub : A⊆B) : vertices A⊆vertices B := by
  intro p m; obtain ⟨e,h,ep⟩:=𝒜.mp                  m
  exact 𝒜.mpr                  ⟨e,sub h,ep⟩

/-- A fresh directed record cannot occur after a previous visit. -/
theorem firstClock {s : Script} {t j : ℕ} {p u : Point}
    (seen : p∈vertices (run s j).edges) (hot : (p,u)∈(run s (t+1)).live) : t+1≤j := by
  by_contra! late
  exact (memArrivals.mp hot).1 (vertexMono (historyMono s (by omega : j≤t)) seen)

abbrev realStream (H : ℕ) (shape : Bool) := lower H (Hull.rear H shape)

theorem realRim (H j : ℕ) (shape west : Bool) (side : west=true → shape=true)
    (size : 2≤H) (early : 4+j≤H+2) :
    (rim west j,rim west ((j:ℤ)-1))∈(run (realStream H shape) (4+j)).live := by
  cases shape <;> cases west
  · exact straight H j size early
  · contradiction
  · exact vee false H j size early
  · exact vee true H j size early

theorem realRimLink (H j t : ℕ) (shape west : Bool) (side : west=true → shape=true)
    (size : 2≤H) (le : j≤t) (early : 4+t≤H+2) :
    mkEdge (rim west ((j:ℤ)-1)) (rim west j)∈(run (realStream H shape) (4+t)).edges := by
  have hit:=realRim H j shape west side size (by omega)
  rw [show 4+j=3+j+1 by omega] at hit
  exact historyMono _ (by omega : 3+j+1≤4+t) (links hit)

theorem realRimOnly (H t j : ℕ) (shape west : Bool) (side : west=true → shape=true)
    (size : 2≤H) (early : 4+t≤H+2) {u : Point} (hot : (rim west j,u)∈(run (realStream H shape) (4+t)).live) :
    j=t ∧ u=rim west ((j:ℤ)-1) := by
  have hb:=(lowerTips H _ _ _ _ hot).1.2.1
  change 2+(j:ℤ)≤((4+t:ℕ):ℤ)-2 at hb
  have reached:=realRim H j shape west side size (by omega)
  rw [show 4+t=3+t+1 by omega] at hot
  have noLate:=firstClock (t:=3+t) (liveOld (s:=realStream H shape) rfl reached) hot
  have eq : j=t := by omega
  subst t
  rw [show 4+j=3+j+1 by omega] at reached
  exact ⟨rfl,uniqueNeighbor hot reached⟩

theorem lowerHull (H t : ℕ) (shape : Bool) (size : 2≤H) (early : t<H+2)
    {p u : Point} (hot : (p,u)∈(run (realStream H shape) t).live) :
    0<p.2 ∧ p.1≤2*p.2 := by
  have bound:=(lowerTips H _ t _ _ hot).1.2.1
  have m:=(ordinaryLower (Forward.rearMirror H shape) (𝓢            early) (by omega : p.2<(H:ℤ))).mpr hot
  have wall:=Hull.roofBound H shape (by omega) t m
  exact ⟨wall.1,wall.2.2.1⟩

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase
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
  simp only [nativeState,𝒜                 ,𝒥               ,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hot,w,inc,rfl,rfl⟩; exact ⟨hot,inc⟩
  · rintro ⟨hot,inc⟩; exact ⟨p,hot,u,inc,rfl,rfl⟩

def unforced (n : ℕ) : Script where
  walls := (nativeState n).edges
  seeds := (nativeState n).live
  jetsAt _ := ∅

private theorem NativeDynamicsFacts.offerRaw {n t tick : ℕ} {e : Edge} (offer : e∈offers (unforced n) tick (nativeState t)) :
    e∈rawCandidates (structureAt t) := by
  simp only [offers,unforced,𝓩                 ,𝒜                 ] at offer
  obtain ⟨⟨p,u⟩,live,branch⟩ := offer
  obtain ⟨site,adj⟩ := nativeLive.mp live
  obtain ⟨b,dir,eq⟩ := 𝒥.mp                branch
  exact raw_of_proposes ⟨(mem_freshLeaves.mp site).2.2,u,adj,b,𝒬.mp                 dir,eq⟩

theorem nativeFree (n t tick : ℕ) (late : 2≤t) :
    free (unforced n) tick (nativeState t)=freeCandidates (structureAt t) := by
  ext e
  simp only [free,𝒞                ,unforced,nativeState,eq_self,true_and] 
  constructor
  · rintro ⟨hit,old,cross⟩
    exact 𝒞.mpr                 ⟨@offerRaw n t tick e hit,old,cross⟩
  · intro hit
    obtain ⟨raw,old,cross⟩ := 𝒞.mp                 hit
    obtain ⟨p,origin⟩ := exists_proposes raw
    have fresh := stage_age t late p e origin hit
    obtain ⟨degree,u,hu,b,hb,eq⟩ := origin
    have tip : p∈tips t := mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨u,hu⟩,fresh,degree⟩
    refine ⟨?_,old,cross⟩
    apply 𝒱                     _
    exact 𝒜.mpr                  ⟨(p,u),nativeLive.mpr ⟨tip,hu⟩,
      𝒥.mpr                ⟨b,𝒬.mpr                 hb,eq⟩⟩

theorem nativeAccepted (n t tick : ℕ) (late : 2≤t) :
    accepted (unforced n) tick (nativeState t)=addedEdges (structureAt t) := by
  unfold accepted addedEdges; rw [nativeFree n t tick late]

private theorem NativeDynamicsFacts.neighborsUnion' (S T : Finset Edge) (p : Point) :
    neighbors (S∪T) p=neighbors S p∪neighbors T p := by
  ext u
  simp only [neighbor_iff,𝒦               ]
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
        𝓁.mpr                                 fun w h => old ((vertex_iff _ _).mpr ⟨w,h⟩)
      have star : neighbors (structureAt (t+1)) p=neighbors (addedEdges (structureAt t)) p := by
        rw [next,neighborsUnion',empty,𝓃                 ]
      rw [vertex_iff (structureAt (t+1)) p,star]; simp only [old,not_false_eq_true,true_and]
      exact ⟨fun ⟨one,h⟩ => ⟨⟨⟨u,h⟩,one⟩,h⟩,fun ⟨⟨_,one⟩,h⟩ => ⟨one,h⟩⟩
end ToothpickGrowth.Room.Primary
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary Sloping

abbrev nativeStream := Shift.script (3,1) (unforced 1)

theorem nativeFromOne (t : ℕ) : run (unforced 1) t=nativeState (1+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    cases t with
    | zero => decide
    | succ t => exact nativeAdvance 1 _ _ (by omega)

def rotate (w : Bool) (p : Point) : Point := (if w then -p.2 else p.2,p.1)
def original (w : Bool) (p : Point) : Point := (p.2-1,if w then 3-p.1 else p.1-3)

theorem rotSym (w : Bool) : GridSym (rotate w) := by
  cases w
  · have eq : rotate false=quarter ∘ flipY ∘ id := by funext p; simp [rotate,quarter,flipY]
    rw [eq]; exact GridSym.turn (GridSym.flip GridSym.identity)
  · exact GridSym.turn GridSym.identity

theorem nativeImage (w : Bool) (p : Point) : Shift.put (3,1) (rotate w (original w p))=p := by
  cases w <;> apply Prod.ext <;> dsimp [rotate,original,Shift.put] <;> omega

theorem nativeRecord (w : Bool) (t : ℕ) (p u : Point) :
    (p,u)∈(run nativeStream t).live ↔ (original w p,original w u)∈(nativeState (1+t)).live := by
  rw [nativeStream,Shift.runImage,nativeFromOne]
  conv_lhs => rw [←nativeImage w p,←nativeImage w u]
  rw [show (Shift.put (3,1) (rotate w (original w p)),Shift.put (3,1) (rotate w (original w u)))=
    Shift.edge (3,1) (rotate w (original w p),rotate w (original w u)) by rfl]
  change Shift.edge _ _∈Shift.edges (3,1) _ ↔ _
  rw [Shift.memEdges,nativeLive,nativeLive,(rotSym w).active,(rotSym w).neighbor]

theorem peak {n : ℕ} (h : 1≤n) :
    (((n:ℤ),(n:ℤ)/2),((n:ℤ)-1,((n:ℤ)-1)/2))∈(nativeState n).live := by
  have edge:=peak_link n h
  have star:=tip_neighbors edge
  rw [nativeLive]
  have near : ((n:ℤ)-1,((n:ℤ)-1)/2)∈neighbors (structureAt n) ((n:ℤ),(n:ℤ)/2) := by rw [star]; simp
  refine ⟨mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨_,near⟩,?_,by rw [star]; simp⟩,near⟩
  intro old
  have before:=(vertex_bound old).1
  dsimp at before; omega

theorem nativeRim (w : Bool) (t : ℕ) :
    (rim w t,rim w ((t:ℤ)-1))∈(run nativeStream t).live := by
  rw [nativeRecord w]
  convert peak (n:=1+t) (by omega) using 2 <;> cases w <;>
    first | rfl | apply Prod.ext <;> dsimp [original,rim] <;> omega

theorem nativeBounds {t : ℕ} {p u : Point} (w : Bool) (hot : (p,u)∈(run nativeStream t).live) :
    p.2≤(t:ℤ)+2 ∧ rank w p≤top w (4+t) := by
  have ⟨active,_⟩:=nativeLive.mp ((nativeRecord w t p u).mp hot)
  have visited:=(mem_freshLeaves.mp active).1
  have x:=(vertex_bound visited).1
  have sl:=slant_vertex_bound visited
  cases w <;> dsimp [original,rank,top,level] at * <;> omega

theorem nativeOnly {t j : ℕ} {w : Bool} {u : Point} (hot : (rim w j,u)∈(run nativeStream t).live) :
    j=t ∧ u=rim w ((j:ℤ)-1) := by
  have b:=(nativeBounds w hot).1
  change 2+(j:ℤ)≤(t:ℤ)+2 at b
  have ⟨active,_⟩:=nativeLive.mp ((nativeRecord w t _ _).mp hot)
  have old:=(mem_freshLeaves.mp active).2.1
  have born:=nativeRim w j
  have visit:=(mem_freshLeaves.mp (nativeLive.mp ((nativeRecord w j _ _).mp born)).1).1
  have eq : j=t := by
    by_contra h
    exact old (occupiedMono (by omega : 1+j≤1+t-1) visit)
  subst t
  have a:=(nativeRecord w j _ _).mp hot
  have c:=(nativeRecord w j _ _).mp born
  obtain ⟨v,only⟩:=𝒻.mp                  (mem_freshLeaves.mp active).2.2
  have left:=(nativeLive.mp a).2; have right:=(nativeLive.mp c).2
  rw [only,𝒢                   ] at left right
  have same:=congrArg (fun v=>Shift.put (3,1) (rotate w v)) (left.trans right.symm)
  exact ⟨rfl,by simpa only [nativeImage] using same⟩

theorem nativeLink (w : Bool) {j t : ℕ} (le : j≤t) :
    mkEdge (rim w ((j:ℤ)-1)) (rim w j)∈(run nativeStream t).edges := by
  apply historyMono nativeStream le
  rw [nativeStream,Shift.runImage,nativeFromOne]
  let p:=rim w j
  let u:=rim w ((j:ℤ)-1)
  have m:=(nativeRecord w j p u).mp (nativeRim w j)
  have inc:=((rotSym w).neighbor _ _ _).mpr (nativeLive.mp m).2
  have physical:=(neighbor_mk (structure_invariants (1+j)).2.1 _ _).mp inc
  rw [mk_swap (rotate w (original w u)) (rotate w (original w p))] at physical
  have ed:=(Shift.memEdges (3,1) _ (structureAt (1+j))).mpr physical
  rw [Shift.edgeMk,nativeImage,nativeImage] at ed
  exact ed

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase
end

section
namespace ToothpickGrowth.Room.Frozen.DiagonalReplay
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- A presently available site is admitted by the program and still
absent from its cumulative history. This also models the six permanently
occupied sites in the isolated diamond script. -/
def available (s : Script) (z : State) (p : Point) := s.allowed p=true ∧ p∉vertices z.edges

structure Fits (I : Point→Prop) (a b : Script) (g l : State) : Prop where
  diagonal {e : Edge} : isDiag e=true → CornerReplay.visible I e → (e∈g.edges ↔ e∈l.edges)
  vacancy {p : Point} : I p → (available a g p ↔ available b l p)
  tips {p u : Point} : I p → ((p,u)∈g.live ↔ (p,u)∈l.live)

theorem step {I : Point→Prop} {a b : Script} {t j : ℕ} {g l : State} (f : Fits I a b g l)
    (jets : ∀ e, CornerReplay.visible I e → (e∈a.jetsAt t ↔ e∈b.jetsAt j))
    (gates : ∀ e,CornerReplay.visible I e → a.allowsEdge e=b.allowsEdge e)
    (world : CornerReplay.sources I g) (pocket : CornerReplay.sources I l) :
    Fits I a b (advance a t g) (advance b j l) := by
  have raw {e} (w : CornerReplay.visible I e) : e∈offers a t g ↔ e∈offers b j l := by
    simp only [offers,𝒦               ,𝒜                 ,jets _ w]
    apply or_congr_left
    exact ⟨fun ⟨⟨p,u⟩,hot,h⟩ => ⟨(p,u),(f.tips (world _ _ hot _ h w)).mp hot,h⟩,
      fun ⟨⟨p,u⟩,hot,h⟩ => ⟨(p,u),(f.tips (pocket _ _ hot _ h w)).mpr hot,h⟩⟩
  have cleared {e} (d : isDiag e=true) (w : CornerReplay.visible I e) : e∈free a t g ↔ e∈free b j l := by
    rw [free,free,𝒞                ,𝒞                ,raw w,gates _ w,f.diagonal d w,
      f.diagonal (opposite_is_diagonal d) ((CornerReplay.onOpp _ _).mpr w)]
  have slant {e} (d : isDiag e=true) (w : CornerReplay.visible I e) : e∈accepted a t g ↔ e∈accepted b j l := by
    rw [accepted,accepted,𝒞                ,𝒞                ,cleared d w,
      cleared (opposite_is_diagonal d) ((CornerReplay.onOpp _ _).mpr w)]
  have star {p : Point} (inP : I p) (empty : available a g p) :
      neighbors (accepted a t g) p=neighbors (accepted b j l) p := by
    ext u
    rw [neighbor_iff,neighbor_iff]
    have useEdge {e : Edge} (whereAt : e.1=p ∧ e.2=u ∨ e.1=u ∧ e.2=p) :
        e∈accepted a t g ↔ e∈accepted b j l := by
      have visible := whereAt.elim (fun h => (Or.inl (h.1 ▸ inP) : CornerReplay.visible I e))
        (fun h => Or.inr (Or.inl (h.2 ▸ inP)))
      by_cases d : isDiag e=true
      · exact slant d visible
      · have absent {S : Finset Edge} (vac : p∉vertices S) : e∉S := by
          intro m
          exact vac ((vertex_iff _ _).mpr ⟨u,(neighbor_iff _ _ _).mpr ⟨e,m,whereAt⟩⟩)
        have r:=absent empty.2
        have l:=absent ((f.vacancy inP).mp empty).2
        simp [accepted,free,d,r,l,raw visible,gates _ visible]
    exact ⟨fun ⟨e,m,h⟩ => ⟨e,(useEdge h).mp m,h⟩,fun ⟨e,m,h⟩ => ⟨e,(useEdge h).mpr m,h⟩⟩
  have changeVac (s : Script) (n : ℕ) (z : State) (p : Point) :
      available s (advance s n z) p ↔ available s z p ∧ ¬(neighbors (accepted s n z) p).Nonempty := by
    change (s.allowed p=true ∧ p∉vertices (z.edges∪accepted s n z)) ↔ _
    have splitVertex (A B : Finset Edge) : vertices (A∪B)=vertices A∪vertices B := by
      simp [vertices,𝒾                   ]
    rw [splitVertex,𝒦               ,vertex_iff (accepted s n z)]; unfold available; tauto
  constructor
  · intro e d w
    change e∈g.edges∪accepted _ _ _ ↔ e∈l.edges∪accepted _ _ _
    rw [𝒦               ,𝒦               ,f.diagonal d w,slant d w]
  · intro p inP
    rw [changeVac,changeVac]
    by_cases empty : available a g p
    · rw [star inP empty,f.vacancy inP]
    · simp [empty,mt (f.vacancy inP).mpr empty]
  · intro p u inP
    change (p,u)∈arrivals a g.edges _ ↔ (p,u)∈arrivals b l.edges _
    rw [memArrivals,memArrivals]
    by_cases empty : available a g p
    · have other:=(f.vacancy inP).mp empty
      rw [star inP empty]; simp [empty.2,other.2,empty.1,other.1]
    · have other:=mt (f.vacancy inP).mpr empty
      unfold available at empty other; tauto

end ToothpickGrowth.Room.Frozen.DiagonalReplay
end

section
namespace ToothpickGrowth.Room.Frozen.WedgeReplay
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 DiagonalReplay

/-- Raw candidates can differ across the staircase only when the opposing
diagonal already exists. Such a difference disappears in the free set. -/
theorem step {I : Point→Prop} {a b : Script} {t j : ℕ} {g l : State} (f : Fits I a b g l)
    (same : ∀ e, CornerReplay.visible I e →
      (e∈offers a t g ↔ e∈offers b j l) ∨ (isDiag e=true ∧ oppDiag e∈g.edges))
    (gates : ∀ e,CornerReplay.visible I e → a.allowsEdge e=b.allowsEdge e) :
    Fits I a b (advance a t g) (advance b j l) := by
  have cleared {e} (d : isDiag e=true) (w : CornerReplay.visible I e) : e∈free a t g ↔ e∈free b j l := by
    rcases same _ w with r|⟨_,block⟩
    · rw [free,free,𝒞                ,𝒞                ,r,gates _ w,f.diagonal d w,
        f.diagonal (opposite_is_diagonal d) ((CornerReplay.onOpp _ _).mpr w)]
    · have other := (f.diagonal (opposite_is_diagonal d) ((CornerReplay.onOpp _ _).mpr w)).mp block
      simp [free,d,block,other]
  have slant {e} (d : isDiag e=true) (w : CornerReplay.visible I e) : e∈accepted a t g ↔ e∈accepted b j l := by
    rw [accepted,accepted,𝒞                ,𝒞                ,cleared d w,
      cleared (opposite_is_diagonal d) ((CornerReplay.onOpp _ _).mpr w)]
  have star {p : Point} (inP : I p) (empty : available a g p) :
      neighbors (accepted a t g) p=neighbors (accepted b j l) p := by
    ext u
    rw [neighbor_iff,neighbor_iff]
    have useEdge {e : Edge} (whereAt : e.1=p ∧ e.2=u ∨ e.1=u ∧ e.2=p) :
        e∈accepted a t g ↔ e∈accepted b j l := by
      have visible := whereAt.elim (fun h => (Or.inl (h.1 ▸ inP) : CornerReplay.visible I e))
        (fun h => Or.inr (Or.inl (h.2 ▸ inP)))
      by_cases d : isDiag e=true
      · exact slant d visible
      · have absent {S : Finset Edge} (vac : p∉vertices S) : e∉S := by
          intro m
          exact vac ((vertex_iff _ _).mpr ⟨u,(neighbor_iff _ _ _).mpr ⟨e,m,whereAt⟩⟩)
        have r:=absent empty.2
        have l:=absent ((f.vacancy inP).mp empty).2
        have raw := (same _ visible).resolve_right (fun b => d b.1)
        simp [accepted,free,d,r,l,raw,gates _ visible]
    exact ⟨fun ⟨e,m,h⟩ => ⟨e,(useEdge h).mp m,h⟩,fun ⟨e,m,h⟩ => ⟨e,(useEdge h).mpr m,h⟩⟩
  have changeVac (s : Script) (n : ℕ) (z : State) (p : Point) :
      available s (advance s n z) p ↔ available s z p ∧ ¬(neighbors (accepted s n z) p).Nonempty := by
    change (s.allowed p=true ∧ p∉vertices (z.edges∪accepted s n z)) ↔ _
    have splitVertex (A B : Finset Edge) : vertices (A∪B)=vertices A∪vertices B := by
      simp [vertices,𝒾                   ]
    rw [splitVertex,𝒦               ,vertex_iff (accepted s n z)]; unfold available; tauto
  constructor
  · intro e d w
    change e∈g.edges∪accepted _ _ _ ↔ e∈l.edges∪accepted _ _ _
    rw [𝒦               ,𝒦               ,f.diagonal d w,slant d w]
  · intro p inP
    rw [changeVac,changeVac]
    by_cases empty : available a g p
    · rw [star inP empty,f.vacancy inP]
    · simp [empty,mt (f.vacancy inP).mpr empty]
  · intro p u inP
    change (p,u)∈arrivals a g.edges _ ↔ (p,u)∈arrivals b l.edges _
    rw [memArrivals,memArrivals]
    by_cases empty : available a g p
    · have other:=(f.vacancy inP).mp empty
      rw [star inP empty]; simp [empty.2,other.2,empty.1,other.1]
    · have other:=mt (f.vacancy inP).mpr empty
      unfold available at empty other; tauto

/-- For each visible branch, a common live record suffices unless a
permanently installed diagonal blocks the branch. -/
def explained (I : Point→Prop) (g l : State) := ∀ p u, (p,u)∈g.live →
  ∀ e∈branches p u, CornerReplay.visible I e →
    ((p,u)∈l.live) ∨ (isDiag e=true ∧ oppDiag e∈g.edges)

theorem bySources {I : Point→Prop} {a b : Script} {t j : ℕ} {g l : State} (f : Fits I a b g l)
    (jets : ∀ e, CornerReplay.visible I e → (e∈a.jetsAt t ↔ e∈b.jetsAt j))
    (gates : ∀ e,CornerReplay.visible I e → a.allowsEdge e=b.allowsEdge e)
    (world : explained I g l) (copy : explained I l g) :
    Fits I a b (advance a t g) (advance b j l) := by
  apply step f _ gates
  intro e w
  by_cases block : isDiag e=true ∧ oppDiag e∈g.edges
  · exact Or.inr block
  left
  have other : ¬(isDiag e=true ∧ oppDiag e∈l.edges) := fun ⟨d,b⟩ =>
    block ⟨d,(f.diagonal (opposite_is_diagonal d) ((CornerReplay.onOpp _ _).mpr w)).mpr b⟩
  simp only [offers,𝒦               ,𝒜                 ,jets _ w]
  apply or_congr_left
  exact ⟨fun ⟨⟨p,u⟩,h,m⟩ => ⟨(p,u),(world _ _ h _ m w).resolve_right block,m⟩,
    fun ⟨⟨p,u⟩,h,m⟩ => ⟨(p,u),(copy _ _ h _ m w).resolve_right other,m⟩⟩

end ToothpickGrowth.Room.Frozen.WedgeReplay
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Sloping

def score (west : Bool) (p : Point) : ℤ :=
  if west then 10-2*p.1-p.2 else 2*p.1-p.2-2

theorem strip {w : Bool} {p : Point} (lower : 2≤ score w p) (upper : score w p≤3) :
    p=rim w (p.2-2) := by
  cases w <;> apply Prod.ext <;> dsimp [rim,score] at * <;> omega

theorem outsideCross {w : Bool} {p q : Point} (adj : Adjacent p q) (away : score w p<2)
    (seen : CornerReplay.visible (fun v => 3<score w v) (mkEdge p q)) :
    score w p=1 ∧ (p.2-2)%2=1 ∧ isDiag (mkEdge p q)=true ∧
      oppDiag (mkEdge p q)=mkEdge (rim w (p.2-3)) (rim w (p.2-2)) := by
  rw [CornerReplay.onMk] at seen
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩
  cases w
  all_goals
    dsimp [score,Adjacent] at adj away seen ⊢
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [diag_mk]; simp; omega
    · rw [opp_mk]
      congr 1 <;> apply Prod.ext <;> dsimp [rim] <;> omega

theorem insideCross {w : Bool} {p q : Point} (adj : Adjacent p q) (away : 3<score w p)
    (seen : CornerReplay.visible (fun v => score w v<2) (mkEdge p q)) :
    score w p=4 ∧ (p.2-1)%2=1 ∧ isDiag (mkEdge p q)=true ∧
      oppDiag (mkEdge p q)=mkEdge (rim w (p.2-2)) (rim w (p.2-1)) := by
  rw [CornerReplay.onMk] at seen
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩
  cases w
  all_goals
    dsimp [score,Adjacent] at adj away seen ⊢
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [diag_mk]; simp; omega
    · rw [opp_mk,mk_swap (a,y) (x,b)]
      congr 1 <;> apply Prod.ext <;> dsimp [rim] <;> omega

theorem innerReady {w : Bool} {t : ℕ} {p : Point} (outer : score w p=4)
    (long : p.2≤(t:ℤ)+2) (slant : rank w p≤top w (4+t)) : p.2-1≤t := by
  cases w <;> dsimp [score,rank,top,level] at * <;> omega

theorem seenMono {I J : Point→Prop} {e : Edge} (sub : ∀ p, I p → J p)
    (m : CornerReplay.visible I e) : CornerReplay.visible J e := by
  rcases m with a|b|c|d
  · exact Or.inl (sub _ a)
  · exact Or.inr (Or.inl (sub _ b))
  · exact Or.inr (Or.inr (Or.inl (sub _ c)))
  · exact Or.inr (Or.inr (Or.inr (sub _ d)))

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary Sloping

def middle (H : ℕ) (p : Point) : Prop :=
  score false p<2 ∧ score true p<2 ∧ p.2≤(H:ℤ)

structure Tracks (t : ℕ) (z : State) : Prop where
  travel {p u : Point} (m : (p,u)∈z.live) : Adjacent p u
  bounds {p u : Point} (w : Bool) (m : (p,u)∈z.live) : p.2≤(t:ℤ)+2 ∧ rank w p≤top w (4+t)
  present (w : Bool) : (rim w t,rim w ((t:ℤ)-1))∈z.live
  only {j : ℕ} {w : Bool} {u : Point} (m : (rim w j,u)∈z.live) : j=t ∧ u=rim w ((j:ℤ)-1)
  wall (w : Bool) {j : ℕ} (le : j≤t) : mkEdge (rim w ((j:ℤ)-1)) (rim w j)∈z.edges

theorem realTracks (H t : ℕ) (size : 2≤H) (early : 4+t≤H+2) :
    Tracks t (run (VNorth.stream H) (4+t)) := by
  constructor
  · intro p u m; have hd:=(lowerTips H _ _ p u m).2
    exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1⟩
  · intro p u w m
    have height:=(lowerTips H _ _ p u m).1.2.1
    exact ⟨by omega,liveRank m w⟩
  · exact fun w => vee w H t size early
  · intro j w u m; exact realRimOnly H t j true w (by simp) size early m
  · intro w j le; exact realRimLink H j t true w (by simp) size le early

theorem nativeTracks (t : ℕ) : Tracks t (run nativeStream t) := by
  constructor
  · intro p u m
    have h:=(nativeLive.mp ((nativeRecord false t p u).mp m)).2
    have lim:=unit_neighbor (structure_invariants _).2.2 h
    dsimp [Adjacent,original] at *; omega
  · exact fun w m => nativeBounds w m
  · exact fun w => nativeRim w t
  · exact fun m => nativeOnly m
  · exact fun w _ le => nativeLink w le

theorem innerSources {H t : ℕ} {a b : State} (left : Tracks t a) (right : Tracks t b)
    (early : 4+t<H+2) (same : ∀ {p u}, middle H p → (p,u)∈a.live → (p,u)∈b.live) :
    WedgeReplay.explained (middle H) a b := by
  intro p u hot e br seen
  by_cases internal : middle H p
  · exact Or.inl (same internal hot)
  obtain ⟨d,move,rfl⟩:=𝒥.mp                br
  let q:=p+d
  change CornerReplay.visible (middle H) (mkEdge p q) at seen
  have short:=direction_bounds (left.travel hot) (𝒬.mp                 move)
  have adj : Adjacent p q := by dsimp [q,Adjacent]; omega
  have lower : 2≤p.2 := by
    have both:=CornerReplay.onMk.mp seen
    dsimp [middle,score] at both
    dsimp [Adjacent] at adj
    omega
  have high:=(left.bounds false hot).1
  have outside : ∃ w : Bool, 2≤ score w p := by
    by_cases re : 2≤ score false p
    · exact ⟨false,re⟩
    · exact ⟨true,by dsimp [middle] at internal; omega⟩
  obtain ⟨w,ex⟩:=outside
  by_cases stripP : score w p≤3
  · let j:=(p.2-2).toNat
    have jy : (j:ℤ)=p.2-2 := 𝒳                   (by omega)
    have eq : p=rim w j := by rw [jy]; exact strip ex stripP
    rw [eq] at hot
    obtain ⟨sameT,prev⟩:=left.only hot
    exact Or.inl (by rw [eq,prev,sameT]; exact right.present w)
  · have wseen : CornerReplay.visible (fun v => score w v<2) (mkEdge p q) :=
      seenMono (fun v (h : middle H v) => by cases w; exact h.1; exact h.2.1) seen
    obtain ⟨outside,_,diag,cross⟩:=insideCross adj (lt_of_not_ge stripP) wseen
    have ready:=innerReady outside (left.bounds w hot).1 (left.bounds w hot).2
    let j:=(p.2-1).toNat
    have jy : (j:ℤ)=p.2-1 := 𝒳                   (by omega)
    have jold : (j:ℤ)-1=p.2-2 := by omega
    refine Or.inr ⟨diag,?_⟩
    change oppDiag (mkEdge p q)∈a.edges
    rw [cross,←jold,←jy]; exact left.wall w (by omega)

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase
namespace NorthComparisonFacts
end NorthComparisonFacts
open NorthComparisonFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

private theorem NorthComparisonFacts.above {H : ℕ} {p : Point} (h : middle H p) : 3≤p.2 := by
  dsimp [middle,score] at h; omega

private theorem NorthComparisonFacts.staticClear (H : ℕ) {e : Edge} (old : e∈(VNorth.stream H).walls) :
    ¬CornerReplay.visible (middle H) e := by
  rcases 𝒦.mp                old with back|roof
  · obtain ⟨j,r,h⟩:=𝒜.mp                  back
    have idx:=𝒯.mp                r
    dsimp only at h; split at h <;> simp only [𝒩                ,𝒢                   ] at h
    · rcases h with rfl|rfl|rfl|rfl <;> rw [CornerReplay.onMk] <;> dsimp [middle,score] <;> omega
    · rcases h with rfl|rfl <;> rw [CornerReplay.onMk] <;> dsimp [middle,score] <;> omega
  · obtain ⟨j,_,rfl⟩:=𝒥.mp                roof
    rw [CornerReplay.onMk]; dsimp [sideLip,middle,score]; omega

private theorem NorthComparisonFacts.jetAway {H t : ℕ} {e : Edge} (m : e∈(VNorth.stream H).jetsAt t) :
    ¬CornerReplay.visible (middle H) e := by
  rw [lowerJets] at m; unfold lowJets at m
  split at m
  · rename_i cond
    obtain rfl:=𝒢.mp                    m
    rw [lowEdge,CornerReplay.onMk]; dsimp [middle,score]; omega
  · simp at m

private theorem NorthComparisonFacts.startMiddle (H : ℕ) :
    DiagonalReplay.Fits (middle H) (VNorth.stream H) nativeStream (run (VNorth.stream H) 4) (run nativeStream 0) := by
  let a:=VNorth.stream H
  have quietA {e : Edge} (m : e∈(run a 4).edges) : ¬CornerReplay.visible (middle H) e := by
    rcases (envelope H 4 _).history e m with stat|⟨x,y⟩
    · exact staticClear H stat
    · have u:=x.1.2.1; have v:=y.1.2.1
      intro seen
      rcases seen with h|h|h|h <;> have := above h <;> (try dsimp at *) <;> omega
  have quietB {e : Edge} (m : e∈(run nativeStream 0).edges) : ¬CornerReplay.visible (middle H) e := by
    have small : ∀ e∈(run nativeStream 0).edges,e.1.2≤2 ∧ e.2.2≤2 := by decide
    have lim:=small _ m; intro seen
    rcases seen with h|h|h|h <;> have := above h <;> (try dsimp at *) <;> omega
  have absent {A : Finset Edge} (clear : ∀ e∈A,¬CornerReplay.visible (middle H) e)
      {p : Point} (inside : middle H p) : p∉vertices A := by
    intro m; obtain ⟨e,h,ep⟩:=𝒜.mp                  m
    have endpoint : p=e.1 ∨ p=e.2 := by simpa using ep
    exact clear e h (endpoint.elim (fun e=>Or.inl (e ▸ inside)) (fun e=>Or.inr (Or.inl (e ▸ inside))))
  constructor
  · intro e _ seen; exact ⟨fun h=>(quietA h seen).elim,fun h=>(quietB h seen).elim⟩
  · intro p inside
    have freshA:=absent (fun _ h=>quietA h) inside
    have freshB:=absent (fun _ h=>quietB h) inside
    have allow : (VNorth.stream H).allowed p=true := by
      change decide (p.1+p.2<looseCap H)=true
      rw [decide_eq_true_eq]; dsimp [middle,score,looseCap] at *; omega
    change ((VNorth.stream H).allowed p=true ∧ _) ↔ (true=true ∧ _)
    exact ⟨fun _=>⟨rfl,freshB⟩,fun _=>⟨allow,freshA⟩⟩
  · intro p u inside
    have y:=above inside
    constructor
    · intro m; have b:=(lowerTips H _ 4 _ _ m).1.2.1; omega
    · intro m; have b:=(nativeBounds false m).1; omega

theorem northComparison (H t : ℕ) (size : 2≤H) (early : 4+t≤H+2) :
    DiagonalReplay.Fits (middle H) (VNorth.stream H) nativeStream
      (run (VNorth.stream H) (4+t)) (run nativeStream t) := by
  induction t with
  | zero => exact startMiddle H
  | succ t ih =>
    have f:=ih (by omega)
    have left:=realTracks H t size (by omega)
    have right:=nativeTracks t
    apply WedgeReplay.bySources f
    · intro e w
      have empty : nativeStream.jetsAt (t+1)=∅ := by simp [nativeStream,Shift.script,Shift.edges,unforced]
      rw [empty]
      exact ⟨fun j=>(jetAway j w).elim,fun h=>(𝒴                   _ h).elim⟩
    · intro e w; rfl
    · exact innerSources left right (by omega) fun i m => (f.tips i).mp m
    · exact innerSources right left (by omega) fun i m => (f.tips i).mpr m

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase
namespace RightWedgeFacts
end RightWedgeFacts
open RightWedgeFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber DiagonalReplay

def east (p : Point) : Prop := 3<score false p

private theorem RightWedgeFacts.rearHidden (H : ℕ) (shape : Bool) {e : Edge} (m : e∈Hull.rear H shape) :
    ¬CornerReplay.visible east e := by
  have zero {p q : Point} (x : p.1≤1) (X : q.1≤1) (y : 0≤p.2) (Y : 0≤q.2) :
      ¬CornerReplay.visible east (mkEdge p q) := by
    rw [CornerReplay.onMk]; dsimp [east,score]; omega
  cases shape
  · obtain ⟨i,_,h⟩:=𝒜.mp                  m
    simp only [𝒩                ,𝒢                   ] at h
    rcases h with rfl|rfl <;> apply zero <;> dsimp <;> omega
  · obtain ⟨i,ran,h⟩:=𝒜.mp                  m
    have hi:=𝒯.mp                ran
    dsimp only at h
    split at h <;> simp only [𝒩                ,𝒢                   ] at h
    · rcases h with rfl|rfl|rfl|rfl <;> apply zero <;> dsimp <;> omega
    · rcases h with rfl|rfl <;> apply zero <;> dsimp <;> omega

private theorem RightWedgeFacts.firstFit (H : ℕ) (a b : Bool) :
    DiagonalReplay.Fits east (realStream H a) (realStream H b) (run (realStream H a) 4) (run (realStream H b) 4) := by
  let A:=realStream H a
  let B:=realStream H b
  have roof (shape : Bool) {e : Edge} (seen : CornerReplay.visible east e) :
      e∈(realStream H shape).walls ↔ e∈oneRoof H :=
    (𝒦               ).trans (or_iff_right (fun m => rearHidden H shape m seen))
  have sites (shape : Bool) {p : Point} (inside : east p) :
      p∈vertices (realStream H shape).walls ↔ p∈vertices (oneRoof H) := by
    constructor
    · intro m; obtain ⟨e,hit,ep⟩:=𝒜.mp                  m
      have endpoint : p=e.1 ∨ p=e.2 := by simpa using ep
      have seen : CornerReplay.visible east e := endpoint.elim (fun h=>Or.inl (h ▸ inside)) (fun h=>Or.inr (Or.inl (h ▸ inside)))
      exact 𝒜.mpr                  ⟨e,(roof shape seen).mp hit,ep⟩
    · exact fun h => vertexMono (𝓅                         (s₁:=Hull.rear H shape)) h
  have fit : DiagonalReplay.Fits east A B (initial A) (initial B) := by
    constructor
    · intro e _ w; exact (roof a w).trans (roof b w).symm
    · intro p i
      change (_ ∧ p∉vertices A.walls) ↔ (_ ∧ p∉vertices B.walls)
      rw [sites a i,sites b i]; rfl
    · intro _ _ _; rfl
  change DiagonalReplay.Fits east A B (advance A 4 (run A 3)) (advance B 4 (run B 3))
  rw [VNorth.quiet H 3 _ (by decide),VNorth.quiet H 3 _ (by decide)]
  apply DiagonalReplay.step fit
  · intro e _; rfl
  · intro e _; rfl
  · intro p u h; exact (𝒴                   _ h).elim
  · intro p u h; exact (𝒴                   _ h).elim

private theorem RightWedgeFacts.driven (H t : ℕ) (a b : Bool) (size : 2≤H) (early : 4+t<H+2)
    (same : ∀ {p u}, east p → (p,u)∈(run (realStream H a) (4+t)).live →
        (p,u)∈(run (realStream H b) (4+t)).live) :
    WedgeReplay.explained east (run (realStream H a) (4+t)) (run (realStream H b) (4+t)) := by
  intro p u hot e br seen
  by_cases inside : east p
  · exact Or.inl (same inside hot)
  obtain ⟨d,move,rfl⟩:=𝒥.mp                br
  let q:=p+d
  have hd:=nextDirection (lowerTips H _ (4+t) p u hot).2 (𝒬.mp                 move)
  have adj : Adjacent p q := by dsimp [q,Adjacent]; unfold heading at hd; omega
  have height:=(lowerTips H _ (4+t) p u hot).1.2.1
  have hull:=lowerHull H (4+t) a size early hot
  by_cases stripP : 2≤ score false p
  · have atP:=strip stripP (le_of_not_gt inside)
    have y0 : 2≤p.2 := by dsimp [score] at stripP; omega
    let j:=(p.2-2).toNat
    have jy : (j:ℤ)=p.2-2 := 𝒳                   (by omega)
    have eq : p=rim false j := by rwa [jy]
    have active:=hot
    rw [eq] at active
    obtain ⟨sameT,prev⟩:=realRimOnly H t j a false (by simp) size (by omega) active
    rw [eq,prev,←sameT]
    exact Or.inl (realRim H j b false (by simp) size (by omega))
  · have facts:=outsideCross (w:=false) adj (lt_of_not_ge stripP) seen
    refine Or.inr ⟨facts.2.2.1,?_⟩
    change oppDiag (mkEdge p q)∈(run (realStream H a) (4+t)).edges
    rw [facts.2.2.2]
    by_cases start : p.2=1
    · rw [start]
      have old : mkEdge (rim false (1-3)) (rim false (1-2))∈oneRoof H :=
        𝒥.mpr                ⟨1,𝒯.mpr                (by omega),rfl⟩
      exact wallsRemain (realStream H a) (4+t) (𝒪                      _ old)
    · let j:=(p.2-2).toNat
      have jy : (j:ℤ)=p.2-2 := 𝒳                   (by omega)
      have prev : (j:ℤ)-1=p.2-3 := by omega
      rw [←prev,←jy]
      exact realRimLink H j t a false (by simp) size (by omega) (by omega)

theorem rightComparison (H t : ℕ) (size : 2≤H) (early : 4+t≤H+2) :
    DiagonalReplay.Fits east (realStream H true) (realStream H false) (run (realStream H true) (4+t)) (run (realStream H false) (4+t)) := by
  induction t with
  | zero => exact firstFit H true false
  | succ t ih =>
    have fit:=ih (by omega)
    apply WedgeReplay.bySources fit
    · intro e _; rfl
    · intro e _; rfl
    · exact driven H t true false size (by omega) fun i m => (fit.tips i).mp m
    · exact driven H t false true size (by omega) fun i m => (fit.tips i).mpr m

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase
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
  cases b <;> apply 𝓀.mpr               <;> simp [point,linear,isDiag,and_comm]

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
    obtain ⟨e,he,rfl⟩:=𝒥.mp                hf
    exact ⟨e,he,(g.ends e p q).mp link⟩
  · rintro ⟨e,he,link⟩
    exact ⟨g.edge e,𝒲                       _ he,(g.ends e p q).mpr link⟩

theorem neighbors_image (g : Frame) (S : Finset Edge) (p : Point) :
    neighbors (g.edges S) (g.point p)=(neighbors S p).image g.point := by
  ext x
  obtain ⟨q,rfl⟩ : ∃q,g.point q=x := ⟨g.inverse x,g.point_inverse x⟩
  simp [g.neighbor,𝒥               ]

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
  simp only [records,𝒥               ]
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
    obtain ⟨z,hz,rfl⟩ := 𝒥.mp                he
    obtain ⟨b,hb,rfl⟩ := 𝒥.mp                hz
    refine 𝒥.mpr                ⟨g.linear b,𝒬.mpr                 ((g.direction _ _ (sub_ne_zero.mpr hd)).mpr (𝒬.mp                 hb)),?_⟩
    change mkEdge _ _=g.edge (mkEdge p (p+b))
    rw [edge_mk,point_add]
  · intro he
    obtain ⟨b,hb,rfl⟩ := 𝒥.mp                he
    have inv (x : Point) : g.linear (g.linear x)=x := by rcases g with ⟨s,o⟩; cases s <;> simp [linear]
    have mem : g.linear b∈branchDirs (p-u) := (g.direction _ _ (sub_ne_zero.mpr hd)).mp (by simpa [inv] using 𝒬.mp                 hb)
    apply 𝒥.mpr               
    refine ⟨mkEdge p (p+g.linear b),𝒥.mpr                ⟨_,𝒬.mpr                 mem,rfl⟩,?_⟩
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
    obtain ⟨f,hf,eq⟩:=𝒥.mp                hit
    have same := (g.edge_inj_iff f e).mp eq
    rw [hc f hf,ce] at same
    exact same ▸ hf
  · exact fun h => 𝒲                       _ h

theorem filter_edges {g : Frame} {S : Finset Edge} {p q : Edge → Prop}
    [DecidablePred p] [DecidablePred q] (same : ∀ e∈S, q (g.edge e) ↔ p e) :
    (g.edges S).filter q = g.edges (S.filter p) := by
  ext e
  constructor
  · intro he
    obtain ⟨im,keep⟩:=𝒞.mp                 he
    obtain ⟨x,hx,rfl⟩:=𝒥.mp                im
    exact 𝒥.mpr                ⟨x,𝒞.mpr                 ⟨hx,(same _ hx).mp keep⟩,rfl⟩
  · intro he
    obtain ⟨x,hx,rfl⟩:=𝒥.mp                he
    obtain ⟨hs,keep⟩:=𝒞.mp                 hx
    exact 𝒞.mpr                 ⟨𝒲                       _ hs,(same _ hs).mpr keep⟩

theorem offers_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) :
    offers (g.script s) t (g.state z) = g.edges (offers s t z) := by
  ext e
  constructor
  · intro sup
    rcases 𝒦.mp                sup with ours|jet
    · obtain ⟨r,mem,br⟩:=𝒜.mp                  ours
      obtain ⟨⟨p,u⟩,live,rfl⟩:=𝒥.mp                mem
      change e∈branches (g.point p) (g.point u) at br
      rw [←g.branches_image (ok _ live)] at br
      obtain ⟨x,hx,rfl⟩:=𝒥.mp                br
      exact 𝒥.mpr                ⟨x,𝒱                     _ (𝒜.mpr                  ⟨(p,u),live,hx⟩),rfl⟩
    · obtain ⟨x,hx,rfl⟩:=𝒥.mp                jet
      exact 𝒥.mpr                ⟨x,𝒪                      _ hx,rfl⟩
  · intro hit
    obtain ⟨x,hx,rfl⟩:=𝒥.mp                hit
    rcases 𝒦.mp                hx with ours|jet
    · obtain ⟨⟨p,u⟩,live,br⟩:=𝒜.mp                  ours
      apply 𝒱                    
      refine 𝒜.mpr                  ⟨g.record (p,u),𝒲                       _ live,?_⟩
      change g.edge x∈branches (g.point p) (g.point u)
      rw [←g.branches_image (ok _ live)]
      exact 𝒲                       _ br
    · exact 𝒪                      _ (𝒲                       _ jet)

theorem rawCanonical {s : Script} {t : ℕ} {z : State} (jets : Canonical (s.jetsAt t)) :
    Canonical (offers s t z) := by
  intro e he
  rcases 𝒦.mp                he with ours|jet
  · obtain ⟨_,_,hit⟩:=𝒜.mp                  ours
    obtain ⟨_,_,rfl⟩:=𝒥.mp                hit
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
    fun e he => rawCanonical jets e (𝒞.mp                 he).1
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
  rw [mem_records,memArrivals,memArrivals,g.vertex,g.neighbor,g.neighbors_image,𝒹                              _ g.point_injective]
  simp [script]

theorem advance_image (g : Frame) (s : Script) (t : ℕ) (z : State)
    (ok : ∀ r∈z.live, r.1≠r.2) (hist : Canonical z.edges) (jets : Canonical (s.jetsAt t)) :
    advance (g.script s) t (g.state z)=g.state (advance s t z) := by
  unfold advance
  rw [g.accepted_image s t z ok hist jets]
  change State.mk (g.edges z.edges ∪ g.edges (accepted s t z))
      (arrivals (g.script s) (g.edges z.edges) (g.edges (accepted s t z))) = _
  rw [arrivals_image]
  simp only [state,edges,𝓊                 ]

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
      (𝒞.mp                 (𝒞.mp                 he).1).1
    constructor
    · intro e he
      rcases 𝒦.mp                he with old|new
      · exact ih.1 e old
      · exact rc e (raw new)
    · rintro ⟨p,u⟩ hr
      obtain ⟨_,_,_,hn⟩:=memArrivals.mp hr
      obtain ⟨e,he,ends⟩:=(neighbor_iff _ _ _).mp hn
      have nl : e.1≠e.2 := by
        rcases 𝒦.mp                (raw he) with internal|jet
        · obtain ⟨⟨v,w⟩,_,br⟩:=𝒜.mp                  internal
          obtain ⟨b,hb,rfl⟩:=𝒥.mp                br
          have diff:=branch_nonloop (𝒬.mp                 hb)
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

namespace ToothpickGrowth.DiamondPortal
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
    exact ⟨u,(neighbor_iff _ _ _).mpr ⟨e,𝒪                      _ em,ends⟩⟩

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
  obtain ⟨f,_⟩:=𝒞.mp                 hit
  obtain ⟨offered,_⟩:=𝒞.mp                 f
  rcases 𝒦.mp                offered with raw|jet
  · obtain ⟨⟨s,v⟩,active,edge⟩:=𝒜.mp                  raw
    obtain ⟨b,move,eq⟩:=𝒥.mp                edge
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
      simpa using 𝒬.mp                 move
  · exact False.elim (𝒴                   _ jet)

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
    rcases 𝒦.mp                m with raw|jet
    · obtain ⟨⟨p,u⟩,tip,out⟩:=𝒜.mp                  raw
      obtain ⟨b,walk,eq⟩:=𝒥.mp                out
      refine ⟨p,u,(p.1+b.1,p.2+b.2),tip,?_,eq⟩
      simpa using 𝒬.mp                 walk
    · exact False.elim (𝒴                   _ jet)
  · rintro ⟨p,u,q,tip,walk,eq⟩
    apply 𝒱                    
    apply 𝒜.mpr                 
    refine ⟨(p,u),tip,𝒥.mpr                ⟨(q.1-p.1,q.2-p.2),𝒬.mpr                 walk,?_⟩⟩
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
    rcases 𝒦.mp                mem with earlier|add
    · have past:=ih earlier
      unfold eastBound at *; push_cast; omega
    · have raw := (𝒞.mp                 (𝒞.mp                 add).1).1
      obtain ⟨p,u,q,live,walk,eq⟩:=offersDiamond.mp raw
      obtain ⟨base,dir,_⟩:=allDiamondTips d t live
      have here:=boundNext base (nextDirection dir walk)
      rw [←eq]
      rcases mk_cases p q with h|h <;> rw [h] <;> first | exact here | exact here.symm

theorem seenEnvelope (d : ℤ) (t : ℕ) {p : Point} (m : p∈vertices (run (diamond d) t).edges) :
    eastBound t p := by
  obtain ⟨e,hit,ends⟩:=𝒜.mp                  m
  rcases 𝒩.mp                 ends with eq|eq
  · exact eq ▸ (fullEnvelope d t hit).1
  · exact (𝒢.mp                    eq) ▸ (fullEnvelope d t hit).2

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
  rw [←eq,diag_mk,𝒶               ,bne_iff_ne,bne_iff_ne] at diag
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
  apply 𝒞.mpr                
  refine ⟨𝒞.mpr                 ⟨em,rfl,new,fun h => clear h.2⟩,?_⟩
  rintro ⟨dg,fc⟩
  exact neverSimultaneous em dg (𝒞.mp                 fc).1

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
  obtain ⟨p,u,q,_,_,eq⟩:=offersDiamond.mp (𝒞.mp                 (𝒞.mp                 m).1).1
  exact eq ▸ canon_mk p q

/-- Exact complete incoming-neighbor relation on the next east column. -/
theorem eastNeighbor (d : ℤ) (t : ℕ) (y : ℤ) (v : Point) :
    v∈neighbors (accepted (diamond d) (t+1) (run (diamond d) t)) ((t:ℤ)+1,y) ↔
      v.1=t ∧ eastTip d t v.2 ∧ nextHeight t v.2 y := by
  rw [neighbor_mk (fun _ => acceptedCanon)]
  constructor
  · intro add
    obtain ⟨p,u,q,tip,turn,eq⟩:=offersDiamond.mp (𝒞.mp                 (𝒞.mp                 add).1).1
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
    have some : (neighbors A p).Nonempty := 𝓈.mp               (by omega)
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
  · have eq : S={p,q} := 𝓇          fun v => by simpa [a,b] using mem v
    simp [eq,diff,a,b]
  · have eq : S={p} := 𝓇          fun v => by simpa [a,b] using mem v
    simp [eq,a,b]
  · have eq : S={q} := 𝓇          fun v => by simpa [a,b] using mem v
    simp [eq,a,b]
  · have eq : S=∅ := 𝓇          fun v => by simpa [a,b] using mem v
    simp [eq,a,b]

theorem cardOneOne {α : Type} [DecidableEq α] {S : Finset α} (P : Prop)
    (p : α) (mem : ∀ v, v∈S ↔ v=p ∧ P) : S.card=1 ↔ P := by
  by_cases a : P
  · have eq : S={p} := 𝓇          fun v => by simpa [a] using mem v
    simp [eq,a]
  · have eq : S=∅ := 𝓇          fun v => by simpa [a] using mem v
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

/-! ## Reflection across the horizontal axis -/

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
end ToothpickGrowth.DiamondPortal

/-! ## The rear and roofs of each axial chamber -/

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
end ToothpickGrowth.DiamondPortal

/-! ## Signed parents of eastern axial jets -/

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
end ToothpickGrowth.DiamondPortal

/-! ## The first departure from all leading faces -/

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open Diamond (supportSum)

/-- The union of the three moving extremal faces of the two-seed pulse. -/
def onHull (t : ℕ) (p : Point) : Prop :=
  p.1=t ∨ p.1+p.2=supportSum t ∨ p.1-p.2=supportSum t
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
private theorem SignedBoundaryFacts.binNat (i j : ℕ) : bin (i+j) i=cell i j := by
  unfold bin cell; congr 1; omega

theorem firstCell (v : ℕ) : cell 0 v=1 := by
  rw [←binNat]
  simp only [𝓜           ,Nat.cast_zero]
  induction v with
  | zero => decide
  | succ n ih => rw [binStep,ih,binLow n _ (by norm_num),add_zero]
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
  induction j,le using 𝓘                with
  | base=>exact fun _ x=>x
  | succ _ _ ih=>exact ih.trans 𝒸                       
/-- Occupied lower diamond lip records occur at a unique clock, both at
the positive-clock sites and the time-zero seed on the old rear. -/
theorem diamondRimTime {H t : ℕ} (big : 4≤H) {p u : Point}
    (lit : (p,u)∈(run (diamond ((H:ℤ)+2)) t).live) (lo : 0≤p.1)
    (yy : p.2= -((p.1+1)/2+1)) (perm : p.1-p.2<(H:ℤ)) : p.1=(t:ℤ) := by
  let n:=p.1.toNat
  have nc : (n:ℤ)=p.1 := 𝒳                   lo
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
    · obtain ⟨e,mem,site⟩:=𝒜.mp                  old
      exact (memArrivals.mp lit).1 (𝒜.mpr                  ⟨e,hist previous mem,site⟩)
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
  | succ _ ih=>exact ih.trans 𝒸                       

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
      intro e add;obtain ⟨p,u,q,_,_,rfl⟩:=offersDiamond.mp (𝒞.mp                 (𝒞.mp                 add).1).1;exact canon_mk _ _
    have edge:=(neighbor_mk canon _ _).mp (memArrivals.mp lit).2.2.2
    have veto:=(𝒞.mp                 (𝒞.mp                 edge).1).2.2.2
    rcases possibles with rfl|rfl
    · exact veto ⟨by decide,walls t (by decide : oppDiag (mkEdge (-2,-1) (-3,0))∈oldCross)⟩
    · exact veto ⟨by decide,walls t (by decide : oppDiag (mkEdge (-2,-1) (-1,-2))∈oldCross)⟩

end ToothpickGrowth.Room.Frozen.Oblique.Acute
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal

def chart : Frame := ⟨true,(4,2)⟩
def placed (H : ℕ) := chart.script (diamond (looseCap H))
def region (H : ℕ) (p : Point) : Prop :=
  3<score true p ∧ 2<p.1+p.2 ∧ p.1≤2*p.2 ∧ p.2≤(H:ℤ)

theorem diamondOK (d : ℤ) : ScriptOK (diamond d) := by
  constructor
  · change ∀ e∈oldCross, mkEdge e.1 e.2=e
    decide
  · exact fun _ _ h => (𝒴                   _ h).elim
  · exact fun _ _ h => (𝒴                   _ h).elim
  · change ∀ r∈diamondSeeds,r.1≠r.2
    decide

theorem unplace (H t : ℕ) (p u : Point) :
    (p,u)∈(run (placed H) t).live ↔
    (chart.inverse p,chart.inverse u)∈(run (diamond (looseCap H)) t).live := by
  rw [placed,chart.run_image _ (diamondOK _)]; change _∈chart.records _ ↔ _
  simpa using chart.mem_records (run (diamond (looseCap H)) t).live (chart.inverse p) (chart.inverse u)

theorem inv (p : Point) : chart.inverse p=(p.2-2,p.1-4) := rfl

theorem localRim (j : ℤ) : chart.inverse (rim true j)=(j,-((j+1)/2+1)) := by
  rw [inv];apply Prod.ext <;> dsimp [rim] <;> omega

theorem placedRim (H j : ℕ) (early : 4+j≤H+2) :
    (rim true j,rim true ((j:ℤ)-1))∈(run (placed H) j).live := by
  apply (unplace _ _ _ _).mpr
  rw [localRim,localRim]
  have h:=lowerRimRecord (looseCap H) (by dsimp [looseCap];omega) j (by dsimp [looseCap];omega)
  convert h using 2 <;> apply Prod.ext <;> dsimp <;> omega

theorem placedRimOnly (H t j : ℕ) (early : 4+t≤H+2) {u : Point}
    (hot : (rim true j,u)∈(run (placed H) t).live) :
    j=t ∧ u=rim true ((j:ℤ)-1) := by
  have m:=(unplace _ _ _ _).mp hot
  rw [localRim] at m
  have hi:=(allDiamondTips _ t m).1.1
  change (j:ℤ)≤t at hi
  let n:=8*H+18
  have cap : looseCap H=(n:ℤ)+2 := by dsimp [looseCap,n];omega
  rw [cap] at m
  have clock:=Oblique.Acute.diamondRimTime (H:=n) (by dsimp [n];omega) m (by dsimp;omega) rfl (by dsimp [n];omega)
  have jt : j=t := by change (j:ℤ)=t at clock;omega
  subst t;refine ⟨rfl,?_⟩
  cases j with
  | succ j=>exact uniqueNeighbor hot (placedRim H (j+1) early)
  | zero=>
    have el:=(unplace H 0 _ _).mp hot
    rw [localRim] at el
    change ((0,-1),chart.inverse u)∈diamondSeeds at el
    have eq : chart.inverse u=(-1,-1) := by simpa [diamondSeeds] using el
    have put:=congrArg chart.point eq
    rw [Frame.point_inverse] at put
    exact put

theorem placedRimLink (H t j : ℕ) (pos : 0<j) (le : j≤t) (early : 4+t≤H+2) :
    mkEdge (rim true ((j:ℤ)-1)) (rim true j)∈(run (placed H) t).edges := by
  obtain ⟨j,rfl⟩:=𝒵                             (by omega : j≠0)
  apply historyMono _ le
  have mark:=placedRim H (j+1) (by omega)
  have canon : Canonical (accepted (placed H) (j+1) (run (placed H) j)) := by
    intro e h
    apply Frame.rawCanonical (s:=placed H) (z:=run (placed H) j) (t:=j+1) _ e (𝒞.mp                 (𝒞.mp                 h).1).1
    simp [placed,Frame.script,Frame.edges,diamond,Canonical]
  apply 𝒪                     
  rw [mk_swap]
  exact (neighbor_mk canon _ _).mp (memArrivals.mp mark).2.2.2

theorem sharedWall (H : ℕ) :
    mkEdge (2,0) (3,1)∈(placed H).walls := by
  change _∈chart.edges oldCross
  exact 𝒥.mpr                ⟨mkEdge (-2,-2) (-1,-1),by decide,by decide⟩

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
namespace NorthwestInitialFacts
end NorthwestInitialFacts
open NorthwestInitialFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber DiagonalReplay ToothpickGrowth.DiamondPortal

abbrev joint := mkEdge (2,0) (3,1)

private theorem NorthwestInitialFacts.rearAway {H : ℕ} {e : Edge} (wall : e∈Hull.rear H true) :
    ¬CornerReplay.visible (region H) e := by
  obtain ⟨i,ran,h⟩:=𝒜.mp                  wall
  have hi:=𝒯.mp                ran
  dsimp only at h
  split at h <;> simp only [𝒩                ,𝒢                   ] at h
  · rcases h with rfl|rfl|rfl|rfl <;> rw [CornerReplay.onMk] <;> dsimp [region] <;> omega
  · rcases h with rfl|rfl <;> rw [CornerReplay.onMk] <;> dsimp [region] <;> omega

private theorem NorthwestInitialFacts.realOld (H : ℕ) (size : 2≤H) {e : Edge} (seen : CornerReplay.visible (region H) e) :
    e∈(realStream H true).walls ↔ e=joint := by
  constructor
  · intro hit
    rcases 𝒦.mp                hit with rear|roof
    · exact (rearAway rear seen).elim
    · obtain ⟨i,_,rfl⟩:=𝒥.mp                roof
      rw [CornerReplay.onMk] at seen
      have one : i=1 := by dsimp [region,score,sideLip] at seen;omega
      subst i;rfl
  · rintro rfl
    exact 𝒪                      _ (𝒥.mpr                ⟨1,𝒯.mpr                (by omega),rfl⟩)

private theorem NorthwestInitialFacts.copyOld (H : ℕ) {e : Edge} (seen : CornerReplay.visible (region H) e) :
    e∈(placed H).walls ↔ e=joint := by
  let P := fun p : Point => 3<score true p ∧ 2<p.1+p.2 ∧ p.1≤2*p.2
  have h : CornerReplay.visible P e := seenMono (fun _ (i : region H _) => ⟨i.1,i.2.1,i.2.2.1⟩) seen
  have census : ∀ f∈chart.edges oldCross, CornerReplay.visible P f → f=joint := by
    dsimp only [CornerReplay.visible,P,score]
    decide
  exact ⟨fun hit=>census e hit h, fun eq=>eq ▸ sharedWall H⟩

theorem noJets (H k : ℕ) {e : Edge} (seen : CornerReplay.visible (region H) e) :
    e∉(realStream H true).jetsAt k := by
  rw [lowerJets,lowJets]
  split <;> simp only [𝒢                   ,𝒴                  ,not_false_eq_true]
  rename_i cond
  rintro rfl
  rw [lowEdge,CornerReplay.onMk] at seen
  dsimp [region,score] at seen
  omega

private theorem NorthwestInitialFacts.noNew (H : ℕ) {e : Edge} (seen : CornerReplay.visible (region H) e) :
    e∉accepted (realStream H true) 4 (run (realStream H true) 3) := by
  rw [VNorth.quiet H 3 _ (by decide)]
  intro m
  have raw:=(𝒞.mp                 (𝒞.mp                 m).1).1
  rcases 𝒦.mp                raw with internal|jet
  · change _∈(∅ : Finset (Point×Point)).biUnion _ at internal
    simpa using internal
  · exact noJets H 4 seen jet

private theorem NorthwestInitialFacts.permissible (H : ℕ) {p : Point} (i : region H p) :
    (realStream H true).allowed p=true ∧ (placed H).allowed p=true := by
  have ⟨rank,back,slope,ceiling⟩:=i
  dsimp [score] at rank
  have fresh : chart.inverse p∉oldSites := by
    rw [inv];simp only [oldSites,𝒩                ,𝒢                   ,Prod.mk.injEq];omega
  constructor
  · change decide (p.1+p.2<looseCap H)=true
    apply decide_eq_true;dsimp [looseCap];omega
  · change allowedDiamond (looseCap H) (chart.inverse p)=true
    unfold allowedDiamond
    apply decide_eq_true
    rw [inv] at fresh ⊢
    dsimp only at fresh ⊢
    exact ⟨by omega,by dsimp [looseCap];omega,by omega,by dsimp [looseCap];omega,fresh⟩

theorem firstFit (H : ℕ) (size : 2≤H) :
    DiagonalReplay.Fits (region H) (realStream H true) (placed H) (run (realStream H true) 4) (run (placed H) 0) := by
  have edge {e : Edge} (seen : CornerReplay.visible (region H) e) :
      e∈(run (realStream H true) 4).edges ↔ e∈(run (placed H) 0).edges := by
    change e∈(run (realStream H true) 3).edges∪accepted _ _ _ ↔ e∈(placed H).walls
    rw [𝒦               ,or_iff_left (noNew H seen),VNorth.quiet H 3 _ (by decide)]
    exact (realOld H size seen).trans (copyOld H seen).symm
  have ends {p : Point} {e : Edge} (i : region H p) (ep : p∈({e.1,e.2}:Finset Point)) :
      CornerReplay.visible (region H) e := by
    simp only [𝒩                ,𝒢                   ] at ep
    rcases ep with rfl|rfl
    · exact Or.inl i
    · exact Or.inr (Or.inl i)
  constructor
  · exact fun _ seen => edge seen
  · intro p i
    have eq : p∈vertices (run (realStream H true) 4).edges ↔ p∈vertices (run (placed H) 0).edges := by
      simp only [vertices,𝒜                 ]
      exact ⟨fun ⟨e,m,ep⟩=>⟨e,(edge (ends i ep)).mp m,ep⟩,
        fun ⟨e,m,ep⟩=>⟨e,(edge (ends i ep)).mpr m,ep⟩⟩
    unfold available;rw [eq,(permissible H i).1,(permissible H i).2]
  · intro p u i
    have absent : (p,u)∉(run (realStream H true) 4).live := by
      intro hot
      obtain ⟨e,hit,h⟩:=(neighbor_iff _ _ _).mp (memArrivals.mp hot).2.2.2
      exact noNew H (ends i (by rcases h with ⟨h,_⟩|⟨_,h⟩ <;> simp [h])) hit
    rw [iff_false_left absent,unplace]
    change (chart.inverse p,chart.inverse u)∉diamondSeeds
    simp only [diamondSeeds,𝒩                ,𝒢                   ,Prod.mk.injEq,inv]
    dsimp [region,score] at i;omega

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal

structure Tracks (H t : ℕ) (z : State) : Prop where
  travel {p u : Point} : (p,u)∈z.live → Adjacent p u
  high {p u : Point} : (p,u)∈z.live → p.2≤(t:ℤ)+2
  inside {p u : Point} : (p,u)∈z.live → 3<score true p → region H p
  low {p u : Point} : (p,u)∈z.live → 0≤p.2 → 2≤ score true p → score true p≤3 → 2≤p.2
  present : (rim true t,rim true ((t:ℤ)-1))∈z.live
  only {j : ℕ} {u : Point} : (rim true j,u)∈z.live → j=t ∧ u=rim true ((j:ℤ)-1)
  wall {j : ℕ} : 0<j → j≤t → mkEdge (rim true ((j:ℤ)-1)) (rim true j)∈z.edges
  first {p u : Point} : (p,u)∈z.live → p.2=1 → score true p=1 → False

theorem realInside (H t : ℕ) (size : 2≤H) (early : 4+t≤H+2) {p u : Point}
    (hot : (p,u)∈(run (realStream H true) (4+t)).live) (side : p.2<(H:ℤ)) (w : 3<score true p) : region H p := by
  have hit:=(ordinaryLower (Forward.rearMirror H true) early side).mpr hot
  have bound:=Hull.activeDomain H true (by omega) _ _ _ hit
  change Hull.vInside H p at bound
  obtain ⟨lower,slope,_⟩:=bound
  dsimp [ToothpickGrowth.Room.Oblique.vRank] at lower
  exact ⟨w,by omega,slope,by omega⟩

theorem realTracks (H t : ℕ) (size : 2≤H) (early : 4+t<H+2) :
    Tracks H t (run (realStream H true) (4+t)) := by
  have base:=Staircase.realTracks H t size (𝓢            early)
  constructor
  · exact base.travel
  · exact fun hot => (base.bounds true hot).1
  · intro p u hot w
    have hi:=(base.bounds true hot).1
    exact realInside H t size (by omega) hot (by omega) w
  · intro p u hot _ s z
    have hull:=lowerHull H (4+t) true size early hot
    dsimp [score] at s z;omega
  · exact base.present true
  · exact base.only
  · exact fun _ le=>base.wall true le
  · intro p u hot height rank
    have hull:=lowerHull H (4+t) true size early hot
    dsimp [score] at rank;omega

theorem copyTracks (H t : ℕ) (early : 4+t<H+2) :
    Tracks H t (run (placed H) t) := by
  have back {p u : Point} (m : (p,u)∈(run (diamond (looseCap H)) t).live) : -4<p.1+p.2 := by
    cases t with
    | zero=>change (p,u)∈diamondSeeds at m;simp [diamondSeeds] at m;rcases m with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    | succ _=>exact (diamondRecords m).1
  constructor
  · intro p u hot
    have shot:=(unplace _ _ _ _).mp hot
    have h:=(allDiamondTips _ t shot).2.1
    rw [inv,inv] at h
    dsimp [heading,Adjacent] at h ⊢;omega
  · intro p u hot
    have hi:=(allDiamondTips _ t ((unplace _ _ _ _).mp hot)).1.1
    rw [inv] at hi;dsimp at hi;omega
  · intro p u hot w
    have shot:=(unplace _ _ _ _).mp hot
    have b:=back shot;have hi:=(allDiamondTips _ t shot).1.1
    rw [inv] at b hi
    dsimp at b hi
    refine ⟨w,by omega,?_,by omega⟩
    by_contra! out
    have bad : chart.inverse p=(-2,-1) := by rw [inv];apply Prod.ext <;> dsimp [score] at w ⊢ <;> omega
    rw [bad] at shot;exact Oblique.Acute.diamondGhost _ _ _ shot
  · intro p u hot lo s z
    have shot:=(unplace _ _ _ _).mp hot
    rw [inv] at shot
    by_contra! small
    have either : (p.2-2,p.1-4)=((-2,0):Point) ∨ (p.2-2,p.1-4)=((-1,-1):Point) := by
      dsimp [score] at s z;simp only [Prod.mk.injEq];omega
    cases t with
    | zero=>
      change ((p.2-2,p.1-4),chart.inverse u)∈diamondSeeds at shot
      simp [diamondSeeds] at shot;omega
    | succ t=>
      have clear:=(diamondRecords shot).2.2.2.2
      rcases either with h|h <;> rw [h] at clear <;> exact clear (by decide)
  · exact placedRim H t (by omega)
  · exact fun m=>placedRimOnly H t _ (by omega) m
  · exact fun pos le=>placedRimLink H t _ pos le (by omega)
  · intro p u hot height rank
    have shot:=(unplace _ _ _ _).mp hot
    have pt : chart.inverse p=((-1,0):Point) := by rw [inv];apply Prod.ext <;> dsimp [score] at rank ⊢ <;> omega
    rw [pt] at shot
    cases t with
    | zero=>change ((-1,0),chart.inverse u)∈diamondSeeds at shot;simpa [diamondSeeds] using shot
    | succ t=>exact (diamondRecords shot).2.2.2.2 (by decide)

theorem driven {H t : ℕ} {a b : State} (src : Tracks H t a) (dst : Tracks H t b)
    (same : ∀ {p u}, region H p → (p,u)∈a.live → (p,u)∈b.live) :
    WedgeReplay.explained (region H) a b := by
  intro p u hot e br seen
  by_cases interior : 3<score true p
  · exact Or.inl (same (src.inside hot interior) hot)
  obtain ⟨d,move,rfl⟩:=𝒥.mp                br
  let q:=p+d
  change CornerReplay.visible (region H) (mkEdge p q) at seen
  have short:=direction_bounds (src.travel hot) (𝒬.mp                 move)
  have adj : Adjacent p q := by dsimp [q,Adjacent];omega
  have lo : 0≤p.2 := by
    have hit:=CornerReplay.onMk.mp seen
    dsimp [region] at hit
    dsimp [Adjacent] at adj;omega
  by_cases stripP : 2≤ score true p
  · have ht:=src.low hot lo stripP (le_of_not_gt interior)
    let j:=(p.2-2).toNat
    have jy : (j:ℤ)=p.2-2 := 𝒳                   (by omega)
    have eq : p=rim true j := by rw [jy];exact strip stripP (le_of_not_gt interior)
    rw [eq] at hot
    obtain ⟨clock,prev⟩:=src.only hot
    rw [eq,prev,clock];exact Or.inl dst.present
  · have g:=outsideCross (w:=true) adj (lt_of_not_ge stripP) (seenMono (fun _ (h : region H _)=>h.1) seen)
    refine Or.inr ⟨g.2.2.1,?_⟩
    change oppDiag (mkEdge p q)∈a.edges
    rw [g.2.2.2]
    by_cases first : p.2=1
    · exact (src.first hot first g.1).elim
    · have hi:=src.high hot
      have odd:=g.2.1
      let j:=(p.2-2).toNat
      have jy : (j:ℤ)=p.2-2 := 𝒳                   (by omega)
      have old : (j:ℤ)-1=p.2-3 := by omega
      rw [←old,←jy];exact src.wall (by omega) (by omega)

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber DiagonalReplay ToothpickGrowth.DiamondPortal

/-- All directed births in the northwest wedge agree with the lower side
of the translated diamond, through and including the inspection clock. -/
theorem comparison (H j : ℕ) (size : 2≤H) (early : 4+j≤H+2) :
    DiagonalReplay.Fits (region H) (realStream H true) (placed H) (run (realStream H true) (4+j)) (run (placed H) j) := by
  induction j with
  | zero=>exact firstFit H size
  | succ j ih=>
    have f:=ih (by omega)
    apply WedgeReplay.bySources f
    · intro e seen
      have ours:=noJets H (4+j+1) seen
      have copy : e∉(placed H).jetsAt (j+1) := by simp [placed,Frame.script,Frame.edges,diamond]
      exact iff_of_false ours copy
    · intro e _;rfl
    · exact driven (realTracks H j size (by omega)) (copyTracks H j (by omega)) fun inside m=>(f.tips inside).mp m
    · exact driven (copyTracks H j (by omega)) (realTracks H j size (by omega)) fun inside m=>(f.tips inside).mpr m

theorem northwestRecord (H j : ℕ) (size : 2≤H) (early : 4+j≤H+2) {p u : Point}
    (low : p.2<(H:ℤ)) (west : 3<score true p) (hot : (p,u)∈(run (realStream H true) (4+j)).live) :
    ((p.2-2,p.1-4),(u.2-2,u.1-4))∈(run (diamond (looseCap H)) j).live :=
  (unplace H j p u).mp (((comparison H j size early).tips (realInside H j size early hot low west)).mp hot)

end ToothpickGrowth.Room.Frozen.Horizontal.Staircase.Northwest
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Backward
namespace BackwardParentFacts
end BackwardParentFacts
open BackwardParentFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary Forward

private theorem BackwardParentFacts.received {H t : ℕ} {R : Finset Edge} {p u : Point}
    (tip : (p,u)∈(run (standard H R) (t+1)).live) :
    mkEdge u p∈accepted (standard H R) (t+1) (run (standard H R) t) := by
  have nb := (memArrivals.mp tip).2.2.2
  have canonical : ∀ e∈accepted (standard H R) (t+1) (run (standard H R) t), mkEdge e.1 e.2=e := by
    intro e m
    rcases 𝒦.mp                (𝒞.mp                 (𝒞.mp                 m).1).1 with dyn|jet
    · obtain ⟨⟨p,q⟩,_,h⟩ := 𝒜.mp                  dyn
      obtain ⟨_,_,rfl⟩ := 𝒥.mp                h; exact canon_mk _ _
    · obtain ⟨_,_,rfl⟩ := 𝒥.mp                jet; exact canon_mk _ _
  rw [neighbor_mk canonical,mk_swap] at nb; exact nb

theorem legal {H t : ℕ} {R : Finset Edge} {p u : Point}
    (tip : (p,u)∈(run (standard H R) (t+1)).live) :
    ¬Blocked (run (standard H R) t).edges (mkEdge u p) :=
  (𝒞.mp                 (𝒞.mp                 (received tip)).1).2.2.2

theorem parent {H t : ℕ} {R : Finset Edge} {p u : Point}
    (tip : (p,u)∈(run (standard H R) (t+1)).live) :
    (u,p)∈axialJets H (t+1) ∨ ∃ v, (u,v)∈(run (standard H R) t).live ∧
      p-u∈branchDirs (u-v) := by
  have raw := (𝒞.mp                 (𝒞.mp                 (received tip)).1).1
  have absent := (memArrivals.mp tip).1
  rcases 𝒦.mp                raw with dyn|jet
  · right
    obtain ⟨⟨w,v⟩,hot,br⟩ := 𝒜.mp                  dyn
    obtain ⟨b,dir,eq⟩ := 𝒥.mp                br
    change mkEdge w (w+b)=mkEdge u p at eq
    rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · refine ⟨v,hot,?_⟩
      change (w+b)-w∈branchDirs (w.1-v.1,w.2-v.2)
      simpa using 𝒬.mp                 dir
    · exact (absent (liveOld rfl hot)).elim
  · left
    obtain ⟨⟨w,v⟩,inlet,eq⟩ := 𝒥.mp                jet
    change mkEdge w v=mkEdge u p at eq
    rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact inlet
    · obtain ⟨wall, _⟩ := Hull.feed H (t+1) false inlet
      obtain ⟨e,m,ep⟩ := 𝒜.mp                  wall
      exact (absent (𝒜.mpr                  ⟨e,wallsRemain _ t (𝒪                      R m),ep⟩)).elim

theorem jetAhead {D n : ℕ} {u p : Point} (j : (u,p)∈axialJets (2*D) (2*D+2+n+1)) : ahead D p := by
  unfold axialJets at j; split at j
  next cond =>
    simp only [𝒩                ,𝒢                   ,Prod.mk.injEq] at j
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [ahead] <;> omega
  next => simp at j

theorem previousOutside (k n : ℕ) (size : 2≤2^k) (vee : Bool) {p u : Point} :
    let D : ℕ := 2^k
    let H := 2*D
    let s := standard H (Hull.rear H vee)
    (p,u)∈(run s (H+2+n+1)).live → p.2<(H:ℤ) → ¬ahead D p →
    ∃ v, (u,v)∈(run s (H+2+n)).live ∧ p-u∈branchDirs (u-v) ∧ u.2<(H:ℤ) ∧ ¬ahead D u := by
  let D : ℕ := 2^k
  let H := 2*D
  let R := Hull.rear H vee
  let s := standard H R
  change (p,u)∈(run s (H+2+n+1)).live → p.2<(H:ℤ) → ¬ahead D p → _
  intro m below outside
  rcases parent m with j|⟨v,hot,b⟩
  · exact (outside (jetAhead j)).elim
  have sym : Edges H R := rearMirror H vee
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have off := noAxis (standardSym H sym) (by simp [NoAxis,standard]) (fun i => (jetFacts H i).1) (H+2+n) u v hot
  have adj := Mirror.shortRun (s:=s) (by simp [s,Mirror.ShortLive,standard]) (fun i => (jetFacts H i).2) (H+2+n+1) p u m
  unfold Adjacent at adj
  refine ⟨v,hot,b,by omega,?_⟩
  intro inU
  have band : 3*(D:ℤ)+1≤p.1+p.2 ∧ p.1+p.2≤3*(D:ℤ)+2 := by
    change ahead D u at inU; change ¬ahead D p at outside
    unfold ahead at inU outside; omega
  have roof := (Hull.roofBound H vee (by dsimp [H,D]; positivity) (H+2+n+1) m).2.2.1
  have low : (D:ℤ)<p.2 := by omega
  have quiet := quietLower k (n+1) size (by simpa [H,D] using sym) (rearLeft H vee) m low (by omega)
  change p.1+p.2≠3*(D:ℤ)+1 ∧ p.1+p.2≠3*(D:ℤ)+2 at quiet
  omega

end ToothpickGrowth.Room.Frozen.Horizontal.Backward
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Backward
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary Forward

structure Trace (s : Script) (D beginAt n : ℕ) (f g : ℕ→Point) : Prop where
  active (i : ℕ) (bound : i≤n) : (f i,g i)∈(run s (beginAt+i)).live
  below (i : ℕ) (bound : i≤n) : (f i).2<2*(D:ℤ)
  outside (i : ℕ) (bound : i≤n) : ¬ahead D (f i)
  linked (i : ℕ) (bound : i<n) : g (i+1)=f i
  turns (i : ℕ) (bound : i<n) : f (i+1)-g (i+1)∈branchDirs (f i-g i)

theorem trace (k : ℕ) (size : 2≤2^k) (vee : Bool) (n : ℕ) {p u : Point} :
    let D : ℕ := 2^k
    let H := 2*D
    let s := standard H (Hull.rear H vee)
    (p,u)∈(run s (H+2+n)).live → p.2<2*(D:ℤ) → ¬ahead D p →
    ∃ f g, Trace s D (H+2) n f g ∧ f n=p ∧ g n=u := by
  let D : ℕ := 2^k
  let H := 2*D
  let s := standard H (Hull.rear H vee)
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  change (p,u)∈(run s (H+2+n)).live → p.2<2*(D:ℤ) → ¬ahead D p → _
  intro tip down out
  induction n generalizing p u with
  | zero =>
    refine ⟨fun _ => p, fun _ => u,?_,rfl,rfl⟩
    constructor
    · intro i h
      obtain rfl : i=0 := by omega
      exact tip
    · exact fun _ _ => down
    · exact fun _ _ => out
    · intro _ h; omega
    · intro _ h; omega
  | succ n ih =>
    obtain ⟨v,m,branch,low,behind⟩ := previousOutside k n size vee tip (by omega) out
    obtain ⟨f,g,path,ends,back⟩ := ih m (by omega) behind
    let f' (i : ℕ) := if i=n+1 then p else f i
    let g' (i : ℕ) := if i=n+1 then u else g i
    refine ⟨f',g',?_,by simp [f'],by simp [g']⟩
    constructor
    · intro i bound
      by_cases eq : i=n+1
      · subst i; simpa [f',g'] using tip
      · simpa [f',g',eq] using path.active i (by omega)
    · intro i bound
      by_cases eq : i=n+1
      · simpa [f',eq,D] using down
      · simpa [f',eq] using path.below i (by omega)
    · intro i bound
      by_cases eq : i=n+1
      · simpa [f',eq] using out
      · simpa [f',eq] using path.outside i (by omega)
    · intro i bound
      have ex : i≠n+1 := by omega
      by_cases eq : i=n
      · subst i; simp [f',g',ends]
      · simpa [g',f',ex,eq,show i+1≠n+1 by omega] using path.linked i (by omega)
    · intro i bound
      have ex : i≠n+1 := by omega
      by_cases eq : i=n
      · subst i; simpa [f',g',ends,back] using branch
      · simpa [g',f',ex,eq,show i+1≠n+1 by omega] using path.turns i (by omega)

end ToothpickGrowth.Room.Frozen.Horizontal.Backward
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Straight
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

def origin (D : ℕ) : Point := (0,2*(D:ℤ))

theorem northRail (k : ℕ) (kp : 2≤k) :
    let D : ℕ := 2^k
    Shift.edges (origin D) (Axial.northLinks k)⊆(run (axial (2*D)) (2*D-1)).edges := by
  let D : ℕ := 2^k
  let H := 2*D
  let n := D-3
  let c := looseCap H
  have size : 4≤D := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have dc : (D:ℤ)=(2:ℤ)^k := by simp [D]
  have clock : 4+2*n+1=H-1 := by dsimp [n,H]; omega
  have below {f : Edge} (vis : visible H f) (h : f∈(run (oneSide H c) (4+2*n+1)).edges) :
      f∈(run (axial H) (H-1)).edges := by
    rw [clock] at h
    exact ((standardFits H (H-1) (rearSym H)).edges _ vis).mp
      (((lowerPhase H (axialRear H) (H-1) (by omega)).edges _ vis).mpr h)
  change Shift.edges (origin D) (Axial.northLinks k)⊆(run (axial H) (H-1)).edges
  rintro e mem
  obtain ⟨f,inF,rfl⟩ := 𝒥.mp                mem
  obtain ⟨x,idx,edge⟩ := 𝒜.mp                  inF
  obtain ⟨ran,live⟩ := 𝒞.mp                 idx
  obtain ⟨lo,hi⟩ := 𝓖.mp              ran
  change Axial.north (2^k-3) x≠0 at live
  rw [Axial.northFormula,if_pos (by omega)] at live
  have link (b : ℤ) (dir : b=1 ∨ b= -1) :
      Shift.edge (origin D) (mkEdge (x,-4) (x+b,-3))∈(run (axial H) (H-1)).edges := by
    have h := northForwardLink (h:=H) (c:=c) (by dsimp [H]; omega) (by dsimp [c,looseCap]; omega)
      n (by dsimp [H,n]; omega) x (by omega) (by dsimp [n,c,looseCap,H]; omega) live b dir
    rw [Shift.edgeMk]
    have a : Shift.put (origin D) (x,-4)=(x,2+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [Shift.put,origin,n] <;> omega
    have B : Shift.put (origin D) (x+b,-3)=(x+b,3+2*(n:ℤ)) := by apply Prod.ext <;> dsimp [Shift.put,origin,n] <;> omega
    rw [a,B]; exact below (visibleMk.mpr (Or.inl (by dsimp [H,n]; omega))) h
  simp only [𝒩                ,𝒢                   ] at edge
  rcases edge with rfl|rfl
  · simpa only [sub_eq_add_neg] using link (-1) (Or.inr rfl)
  · exact link 1 (Or.inl rfl)

end ToothpickGrowth.Room.Frozen.Horizontal.Straight
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Forward
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary NorthEast

theorem cornerBound (H t : ℕ) (R : Finset Edge) {e : Edge}
    (m : e∈(run (lower H R) t).edges) :
    e∈(lower H R).walls ∨ ¬CornerReplay.visible (fun p => level t<p.1+p.2) e := by
  induction t with
  | zero => exact Or.inl m
  | succ t ih =>
    have inc := strictLevel t
    rcases 𝒦.mp                m with old|add
    · rcases ih old with stat|h
      · exact Or.inl stat
      · right; dsimp [CornerReplay.visible] at *; omega
    · right
      obtain ⟨p,q,rfl,a⟩ := offered (𝒞.mp                 (𝒞.mp                 add).1).1
      rw [CornerReplay.onMk]
      have bound:=a.prev.2.1
      have dest:=a.destBound.1.2.2
      change q.1+q.2≤level (t+1) at dest
      have unit:=a.head
      unfold heading at unit
      dsimp; omega

theorem axisOld {H : ℕ} {R : Finset Edge} (sym : Edges H R) (t : ℕ) {e : Edge}
    (m : e∈(run (standard H R) t).edges) (line : e.1.2=(H:ℤ) ∧ e.2.2=(H:ℤ)) :
    e∈(standard H R).walls := by
  induction t with
  | zero => exact m
  | succ t ih =>
    rcases 𝒦.mp                m with old|add
    · exact ih old
    · have raw := (𝒞.mp                 (𝒞.mp                 add).1).1
      rcases 𝒦.mp                raw with dyn|jet
      · obtain ⟨⟨p,u⟩,live,br⟩ := 𝒜.mp                  dyn
        obtain ⟨d,_,rfl⟩ := 𝒥.mp                br
        have off := noAxis (standardSym H sym) (by simp [NoAxis,standard]) (fun k => (jetFacts H k).1) t p u live
        rcases mk_cases p (p.1+d.1,p.2+d.2) with eq|eq <;> rw [eq] at line <;> dsimp at line <;> omega
      · exact ((jetFacts H _).1 _ jet line).elim

theorem oldAhead {D : ℕ} {R : Finset Edge} (sym : Edges (2*(D:ℤ)) R) (west : West R) {e : Edge}
    (m : e∈(run (standard (2*D) R) (2*D+2)).edges) (watch : CornerReplay.visible (ahead D) e) :
    e∈axialRoofs (2*D) := by
  let H := 2*D
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have s : Edges H R := castH ▸ sym
  have low {f : Edge} (below : visible H f) (past : f∈(run (standard H R) (H+2)).edges)
      (aheadF : CornerReplay.visible (ahead D) f) : f∈axialRoofs H := by
    have h := ((standardFits H _ s).edges _ below).mpr past
    have real := ((lowerPhase H R _ le_rfl).edges _ below).mp h
    rcases cornerBound H (H+2) R real with old|hull
    · rcases 𝒦.mp                old with back|roof
      · exact (awayRear west back aheadF).elim
      · exact (oldRoofs below).mpr roof
    · have count : level (H+2)=3*(D:ℤ)+2 := by dsimp [H,level]; omega
      rw [count] at hull
      dsimp [CornerReplay.visible,ahead] at hull aheadF; omega
  change e∈axialRoofs H
  by_cases side : visible H e
  · exact low side m watch
  · by_cases other : visible H (refl H e)
    · apply (roofsSym H e).mp
      apply low other ((runSym (standardSym H s) (H+2)).1 e |>.mpr m)
      rw [castH]; exact (flipCorner D e).mpr watch
    · have line : e.1.2=(H:ℤ) ∧ e.2.2=(H:ℤ) := by
        dsimp [visible,refl] at side other; split at other <;> dsimp [point] at other <;> omega
      rcases 𝒦.mp                (axisOld s _ m line) with rear|roof
      · exact (awayRear west rear watch).elim
      · exact roof

theorem noTipAhead {D : ℕ} {R : Finset Edge} (sym : Edges (2*(D:ℤ)) R)
    {p u : Point} (hit : (p,u)∈(run (standard (2*D) R) (2*D+2)).live) : ¬ahead D p := by
  let H := 2*D
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have s : Edges H R := castH ▸ sym
  have below {q v : Point} (low : q.2<(H:ℤ)) (m : (q,v)∈(run (standard H R) (H+2)).live) : ¬ahead D q := by
    have out := ((envelope H (H+2) R).live q v ((ordinaryLower s le_rfl low).mp m)).1.1.2.2
    dsimp [siteBound,H,ahead] at *; omega
  have off := noAxis (standardSym H s) (by simp [NoAxis,standard]) (fun k => (jetFacts H k).1) (H+2) p u hit
  by_cases side : p.2<(H:ℤ)
  · exact below side hit
  · have low : (point H p).2<(H:ℤ) := by dsimp [point]; omega
    have m := (runSym (standardSym H s) (H+2)).2 p u |>.mpr hit
    have neg := below low m
    rw [castH,flipAhead] at neg; exact neg

end ToothpickGrowth.Room.Frozen.Horizontal.Forward
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Forward
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary NorthEast
open ToothpickGrowth.Room.Oblique (vRank)

theorem startRoom (H : ℕ) (R : Finset Edge) (t : ℕ) (early : t<4) :
    run (standard H R) t=initial (standard H R) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance _ _ (run _ t)=_
    rw [ih (by omega)]
    have z : (standard H R).jetsAt (t+1)=∅ := by
      change unoriented (axialJets H (t+1))=∅; rw [axialJets,if_neg (by omega)]; simp [unoriented]
    simp [advance,accepted,free,offers,initial,show (standard H R).seeds=∅ from rfl,z,arrivals,vertices]

theorem vCanonical {D : ℕ} {e : Edge} (m : e∈vRear D) : mkEdge e.1 e.2=e := by
  obtain ⟨i,_,h⟩ := 𝒜.mp                  m
  dsimp only at h; split at h <;> simp only [𝒩                ,𝒢                   ] at h
  · rcases h with rfl|rfl|rfl|rfl <;> exact canon_mk _ _
  · rcases h with rfl|rfl <;> exact canon_mk _ _

theorem childSources (D : ℕ) (size : 0<D) (t : ℕ) :
    CornerReplay.sources (ahead D) (run (Shift.script (offset D) (standard D (vRear D))) t) := by
  rw [Shift.runImage]
  intro p u m _ _ _
  obtain ⟨⟨q,v⟩,live,eq⟩ := 𝒥.mp                m
  have p0 := congrArg Prod.fst eq
  change Shift.put (offset D) q=p at p0
  rw [←p0]
  have d := (Hull.activeDomain D true size t q v live)
  change Hull.vInside D q at d
  have a:=d.1
  dsimp [vRank] at a; dsimp [ahead,offset,Shift.put]; omega

theorem initialFit (k : ℕ) (size : 2≤2^k) (vee : Bool) :
    let D : ℕ := 2^k
    CornerReplay.Fits (ahead D) (run (standard (2*D) (Hull.rear (2*D) vee)) (2*D+2))
      (run (Shift.script (offset D) (standard D (vRear D))) 2) := by
  let D : ℕ := 2^k
  let H := 2*D
  let R := Hull.rear H vee
  let world := standard H R
  let small := standard D (vRear D)
  have sym : Edges (2*(D:ℤ)) R := by simpa [H] using (rearMirror H vee)
  have west : West R := rearLeft H vee
  change CornerReplay.Fits (ahead D) (run world (H+2)) (run (Shift.script (offset D) small) 2)
  rw [Shift.runImage,startRoom D (vRear D) 2 (by decide)]
  constructor
  · intro e vis
    change e∈(run world (H+2)).edges ↔ e∈Shift.edges (offset D) (vRear D∪axialRoofs D)
    constructor
    · intro past
      have roof := roofAhead (oldAhead sym west past vis) vis
      obtain ⟨f,m,eq⟩ := 𝒥.mp                roof
      exact 𝒥.mpr                ⟨f,𝒪                      _ m,eq⟩
    · intro localEdge
      obtain ⟨f,m,rfl⟩ := 𝒥.mp                localEdge
      rcases 𝒦.mp                m with wall|roof
      · have installed := backInstalled k size sym west wall
        have eq : Shift.edge (offset D) f=mkEdge (place D f.1) (place D f.2) := by
          calc Shift.edge (offset D) f = Shift.edge (offset D) (mkEdge f.1 f.2) := congrArg _ (vCanonical wall).symm
               _ = _ := Shift.edgeMk _ _ _
        rw [eq]; exact installed
      · exact wallsRemain world (H+2) (𝒪                      _ (roofShift D (𝒲                       _ roof)))
  · intro p u inside
    constructor
    · intro m; exact (noTipAhead sym m inside).elim
    · simp [Shift.state,Shift.edges,initial,small,standard]

/-- At the true dyadic midpoint the entire future forward program of either
rear geometry agrees, at every subsequent clock, with an isolated smaller
V-backed room. The relation compares oriented tips and all four corners of
each edge, including every possible opposite diagonal. -/
theorem reset (k : ℕ) (size : 2≤2^k) (vee : Bool) (n : ℕ) :
    let D : ℕ := 2^k
    CornerReplay.Fits (ahead D) (run (standard (2*D) (Hull.rear (2*D) vee)) (2*D+2+n))
      (Shift.state (offset D) (run (standard D (vRear D)) (2+n))) := by
  let D : ℕ := 2^k
  let H := 2*D
  let R := Hull.rear H vee
  let world := standard H R
  let small := standard D (vRear D)
  change CornerReplay.Fits (ahead D) (run world (H+2+n)) (Shift.state (offset D) (run small (2+n)))
  rw [←Shift.runImage]
  apply CornerReplay.run (H+2) 2 (initialFit k size vee)
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · intro i
    have clock : H+2+i+1=2*D+(2+i+1) := by dsimp [H]; omega
    rw [clock]; exact afterJets D _ (by omega)
  · exact fun t => sealedSources k t size vee
  · intro t; exact childSources D (by dsimp [D]; positivity) (2+t)

theorem forwardExtinct (k : ℕ) (size : 2≤2^k) (vee : Bool)
    (done : (run (standard (2^k) (vRear (2^k))) (2*2^k)).live=∅) {p u : Point}
    (inside : ahead (2^k) p) :
    (p,u)∉(run (standard (2*2^k) (Hull.rear (2*2^k) vee)) (4*2^k)).live := by
  intro m
  let D : ℕ := 2^k
  have fit := reset k size vee (2*D-2)
  have big : 2*D+2+(2*D-2)=4*D := by omega
  have small : 2+(2*D-2)=2*D := by dsimp [D]; omega
  have tip:=fit.live (p:=p) (u:=u) inside
  change ((p,u)∈(run _ (2*D+2+(2*D-2))).live ↔ (p,u)∈Shift.edges (offset D) (run (standard D (vRear D)) (2+(2*D-2))).live) at tip
  rw [big,small,done] at tip
  simpa [Shift.edges] using tip.mp m

end ToothpickGrowth.Room.Frozen.Horizontal.Forward
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Straight
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary Forward Backward

theorem railAt (k : ℕ) (kp : 2≤k) (i : ℕ) :
    let D : ℕ := 2^k
    Shift.edges (origin D) (Axial.northLinks k)⊆(run (axial (2*D)) (2*D+2+i)).edges := by
  let D : ℕ := 2^k
  have pos : 0<D := by dsimp [D]; positivity
  have clock : 2*D+2+i=2*D-1+(3+i) := by omega
  change _⊆(run (axial (2*D)) (2*D+2+i)).edges
  rw [clock]; exact (northRail k kp).trans (currentSubset _ _ _)

theorem physicalSurvival (k : ℕ) (kp : 2≤k) (i : ℕ) {p u : Point} :
    let D : ℕ := 2^k
    (p,u)∈(run (axial (2*D)) (2*D+2+i+1)).live → p.2<2*(D:ℤ) →
    Axial.survives k (Shift.pull (origin D) u) (Shift.pull (origin D) p) := by
  let D : ℕ := 2^k
  let o := origin D
  let H := 2*D
  let world := axial H
  let t := H+2+i
  change (p,u)∈(run world (t+1)).live → p.2<2*(D:ℤ) → _
  intro tip below
  have old:= (memArrivals.mp tip).1
  have fresh : p∉vertices (run world t).edges := old
  have clear : ¬Blocked (run world t).edges (mkEdge u p) := Backward.legal tip
  have rails : Shift.edges o (Axial.northLinks k)⊆(run world t).edges := railAt k kp i
  have inside := Hull.activeDomain H false (by dsimp [H,D]; positivity) (t+1) p u tip
  change sideInside _ p at inside
  change Axial.survives k (Shift.pull o u) (Shift.pull o p)
  refine ⟨?_,?_,?_,?_⟩
  · have left:=inside.2.2.1
    dsimp [o,origin,Shift.pull]; omega
  · dsimp [o,origin,Shift.pull]; omega
  · intro wall
    have old' := (Shift.occupied o (Axial.northLinks k) (Shift.pull o p)).mpr wall
    rw [Shift.putPull] at old'
    obtain ⟨e,m,ends⟩ := 𝒜.mp                  old'
    exact fresh (𝒜.mpr                  ⟨e,rails m,ends⟩)
  · rintro ⟨diag,cross⟩
    have eq : Shift.edge o (mkEdge (Shift.pull o u) (Shift.pull o p))=mkEdge u p := by simp
    apply clear; constructor
    · rw [←eq,Shift.diag]; exact diag
    · apply rails; rw [←eq,Shift.opposite]
      exact (Shift.memEdges _ _ _).mpr cross

def westCensus (D : ℕ) : Prop :=
  ∀ p u, (p,u)∈(run (axial (2*D)) (2*D+2)).live → p.2<2*(D:ℤ) →
    p=((D:ℤ)-1,2*(D:ℤ)-1) ∧ u=((D:ℤ),2*(D:ℤ)-1)

theorem lastWest (k : ℕ) (kp : 2≤k) (census : westCensus (2^k)) (n : ℕ) {p u : Point} :
    let D : ℕ := 2^k
    (p,u)∈(run (axial (2*D)) (2*D+2+n)).live → p.2<2*(D:ℤ) → ¬ahead D p → n≤D-2 := by
  let D : ℕ := 2^k
  let H := 2*D
  have size : 4≤D := 𝒰                    (by decide : 0<(2:ℕ)) kp
  change (p,u)∈(run (axial H) (H+2+n)).live → p.2<2*(D:ℤ) → ¬ahead D p → n≤D-2
  intro m below behind
  obtain ⟨f,g,path,_,_⟩ := trace k (by omega) false n m below behind
  have first := census (f 0) (g 0) (path.active 0 (by omega)) (path.below 0 (by omega))
  let v (i : ℕ) := Shift.pull (origin D) (f i)
  let d (i : ℕ) := f i-g i
  have castD : (D:ℤ)=(2:ℤ)^k := by simp [D]
  apply Axial.westRetirement k kp v d
  · simp only [v,first.1,Shift.pull,origin]; apply Prod.ext <;> dsimp <;> omega
  · simp only [d,first.1,first.2]; apply Prod.ext <;> dsimp <;> omega
  · exact path.turns
  · intro i lt
    have same:=path.linked i lt
    apply Prod.ext <;> dsimp [v,d,Shift.pull,origin] <;> rw [same] <;> omega
  · intro i lt
    have short := Mirror.shortRun (s:=axial H) (by simp [Mirror.ShortLive,axial]) (fun j => (jetFacts H j).2)
      (H+2+(i+1)) (f (i+1)) (g (i+1)) (path.active (i+1) (by omega))
    rw [path.linked i lt] at short
    dsimp [Adjacent,v,origin,Shift.pull] at *; omega
  · intro i lt
    have valid := physicalSurvival k kp i (path.active (i+1) (by omega)) (path.below (i+1) (by omega))
    rw [path.linked i lt] at valid
    exact valid

theorem closes (k : ℕ) (kp : 2≤k) (census : westCensus (2^k))
    (smallV : (run (standard (2^k) (vRear (2^k))) (2*2^k)).live=∅) :
    (run (axial (2*2^k)) (4*2^k)).live=∅ := by
  let D : ℕ := 2^k
  let H := 2*D
  have size : 4≤D := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have sym := standardSym H (rearSym H)
  have west {p u : Point} (hit : (p,u)∈(run (axial H) (4*D)).live) (below : p.2<(H:ℤ)) : False := by
    by_cases forward : ahead D p
    · exact forwardExtinct k (by omega) false smallV forward hit
    · have h : H+2+(2*D-2)=4*D := by dsimp [H]; omega
      rw [←h] at hit
      have b := lastWest k kp census (2*D-2) hit (by simpa [H,D] using below) forward
      change 2*D-2≤D-2 at b; omega
  apply 𝓁.mpr                                
  rintro ⟨p,u⟩ hit
  have off:=noAxis sym (by simp [NoAxis,standard]) (fun j => (jetFacts H j).1) (4*D) p u hit
  by_cases low : p.2<(H:ℤ)
  · exact west hit low
  · exact west (((runSym sym (4*D)).2 p u).mpr hit) (by dsimp [point]; omega)

end ToothpickGrowth.Room.Frozen.Horizontal.Straight
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

def chamber (D : ℕ) (p : Point) : Prop :=
  3*(D:ℤ)-4<p.2-p.1 ∧ 3*(D:ℤ)-4<4*(D:ℤ)-p.2-p.1 ∧ 2<p.1+p.2 ∧ 2<p.1+4*(D:ℤ)-p.2

def localPoint (D : ℕ) (p : Point) : Point := (-(D:ℤ)-p.1,2*(D:ℤ)-p.2)

theorem chamberIff (D : ℕ) (p : Point) : chamber D p ↔ VBack.pocket D (localPoint D p) := by
  simp only [chamber,VBack.pocket,VBack.near,VBack.far,localPoint,abs_eq_max_neg]; omega
theorem cornerFlip (D : ℕ) (e : Edge) :
    CornerReplay.visible (chamber D) (refl (2*(D:ℤ)) e) ↔ CornerReplay.visible (chamber D) e := by
  unfold refl; split <;> dsimp [CornerReplay.visible,chamber,point] <;> omega

theorem offStatic {D : ℕ} (size : 2≤D) {e : Edge} (wall : e∈(standard (2*D) (vRear (2*D))).walls) :
    ¬CornerReplay.visible (chamber D) e := by
  rcases 𝒦.mp                wall with back|roof
  · obtain ⟨j,_,h⟩ := 𝒜.mp                  back
    dsimp only at h; split at h <;> simp only [𝒩                ,𝒢                   ] at h
    · rcases h with rfl|rfl|rfl|rfl <;> rw [CornerReplay.onMk] <;> dsimp [chamber] <;> omega
    · rcases h with rfl|rfl <;> rw [CornerReplay.onMk] <;> dsimp [chamber] <;> omega
  · obtain ⟨j,idx,h⟩ := 𝒜.mp                  roof
    have bound := 𝒯.mp                idx
    simp only [𝒩                ,𝒢                   ] at h
    rcases h with rfl|rfl <;> rw [CornerReplay.onMk] <;> dsimp [chamber,sideLip] <;> omega

theorem cornerBound (H t : ℕ) (R : Finset Edge) {e : Edge} (m : e∈(run (lower H R) t).edges) :
    e∈(lower H R).walls ∨ ¬CornerReplay.visible (fun p => level t-6<p.2-p.1) e := by
  induction t with
  | zero => exact Or.inl m
  | succ t ih =>
    have inc := strictLevel t
    rcases 𝒦.mp                m with old|add
    · rcases ih old with stat|h
      · exact Or.inl stat
      · right; unfold CornerReplay.visible at *; omega
    · right
      obtain ⟨p,q,rfl,a⟩ := offered (𝒞.mp                 (𝒞.mp                 add).1).1
      rw [CornerReplay.onMk]
      have bound:=a.prev.2.2
      have dest:=a.destBound.2.2
      have unit:=a.head; unfold heading at unit
      dsimp; omega

theorem initialVacancy (D : ℕ) (size : 2≤D) {e : Edge} (watch : CornerReplay.visible (chamber D) e) :
    e∉(run (standard (2*D) (vRear (2*D))) (2*D+2)).edges := by
  intro hit
  let H := 2*D
  let R := vRear H
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have sy := standardSym H (vRearSym H)
  have low {f : Edge} (see : visible H f) (w : CornerReplay.visible (chamber D) f)
      (h : f∈(run (standard H R) (H+2)).edges) : False := by
    have lowerHit := ((lowerPhase H R (H+2) le_rfl).edges f see).mp (((standardFits H _ (vRearSym H)).edges f see).mpr h)
    rcases cornerBound H (H+2) R lowerHit with old|behind
    · apply offStatic size (e:=f) _ w
      rcases 𝒦.mp                old with back|roof
      · exact 𝒱                     _ back
      · exact 𝒪                      _ ((oldRoofs see).mpr roof)
    · have cap : level (H+2)-6=3*(D:ℤ)-4 := by dsimp [level,H]; omega
      rw [cap] at behind
      unfold CornerReplay.visible at behind w; dsimp only [chamber] at w; omega
  by_cases down : visible H e
  · exact low down watch hit
  · by_cases above : visible H (refl H e)
    · apply low above _ (((runSym sy (H+2)).1 e).mpr hit)
      rw [castH]; exact (cornerFlip D e).mpr watch
    · have line : e.1.2=(H:ℤ) ∧ e.2.2=(H:ℤ) := by
        dsimp [visible,refl] at down above; split at above <;> dsimp [point] at above <;> omega
      exact offStatic size (Forward.axisOld (vRearSym H) (H+2) hit line) watch

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
namespace DiamondPreludeFacts
end DiamondPreludeFacts
open DiamondPreludeFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal

def initialTips : Finset (Point×Point) :=
  {((-2,2),(-2,3)),((-2,-2),(-2,-3)),((-3,1),(-4,1)),((-3,-1),(-4,-1))}
def firstTips : Finset (Point×Point) := {((-1,1),(-2,2)),((-1,-1),(-2,-2))}
def firstNew : Finset Point := {(-1,1),(-1,-1),(-2,0)}
def secondNew : Finset Point := {(0,1),(0,-1),(-1,0)}
def cardinals : Finset Edge := firstTips.biUnion (fun r => branches r.1 r.2)

local instance (d : ℤ) (p : Point) : Decidable (VBack.pocket d p) := by
  unfold VBack.pocket; infer_instance
local instance (e : Edge) : Decidable (CornerReplay.visible (VBack.pocket 8) e) := by
  unfold CornerReplay.visible; infer_instance

theorem smallFacts :
    initialTips.biUnion (fun r => branches r.1 r.2)=oldCross ∧
    (∀ e∈oldCross, CornerReplay.visible (VBack.pocket 8) e) ∧
    (∀ e∈oldCross, oppDiag e∉oldCross) ∧
    vertices oldCross=initialTips.image Prod.fst∪firstNew ∧
    (∀ p∈firstNew, VBack.pocket 8 p) ∧
    (∀ p∈secondNew, VBack.pocket 8 p ∧ p∉vertices oldCross) ∧
    vertices cardinals=firstTips.image Prod.fst∪secondNew ∧
    (∀ e∈cardinals, isDiag e=false ∧ (e.1∈secondNew ∨ e.2∈secondNew)) ∧
    initialTips.image Prod.fst ∩ (vertices oldCross \ firstNew)=initialTips.image Prod.fst ∧
    firstNew∪secondNew=oldSites := by decide

theorem pocketMono {D : ℤ} (size : 8≤D) (p : Point) (h : VBack.pocket 8 p) : VBack.pocket D p :=
  ⟨h.1,lt_of_lt_of_le h.2 (by omega)⟩

theorem watchedDiags {D : ℤ} (size : 8≤D) {e : Edge} (m : e∈oldCross) :
    CornerReplay.visible (VBack.pocket D) e := by
  have w:=smallFacts.2.1 e m
  unfold CornerReplay.visible at w ⊢
  exact w.imp (pocketMono size _) (Or.imp (pocketMono size _) (Or.imp (pocketMono size _) (pocketMono size _)))

theorem vacantSite {I : Point→Prop} {S : Finset Edge} (empty : ∀ e, CornerReplay.visible I e → e∉S)
    {p : Point} (inside : I p) : p∉vertices S := by
  intro old; obtain ⟨e,m,ep⟩:=𝒜.mp                  old
  have whereAt : p=e.1 ∨ p=e.2 := by simpa using ep
  exact empty e (whereAt.elim (fun h => Or.inl (h ▸ inside)) (fun h => Or.inr (Or.inl (h ▸ inside)))) m

private def DiamondPreludeFacts.simpleArrivals (sites : Finset Point) (A : Finset Edge) : Finset (Point×Point) :=
  (sites.filter fun p => (neighbors A p).card=1).biUnion fun p => (neighbors A p).image fun u => (p,u)

theorem firstStep {D : ℤ} (size : 8≤D) {s : Script} {t : ℕ} {g : State}
    (tips : g.live=initialTips) (old : initialTips.image Prod.fst⊆vertices g.edges)
    (before : ∀ e, CornerReplay.visible (VBack.pocket D) e → e∉g.edges)
    (none : s.jetsAt t=∅) (pointsAllowed : ∀ p,s.allowed p=true) (edgeAllowed : ∀ e,s.allowsEdge e=true) :
    accepted s t g=oldCross ∧ (advance s t g).live=firstTips := by
  have raw : offers s t g=oldCross := by simp [offers,tips,none,smallFacts.1]
  have freeAll : free s t g=oldCross := by
    rw [free,raw]; apply 𝒿                        ; intro e m
    have w:=watchedDiags size m
    exact ⟨edgeAllowed _,before _ w,fun b => before _ ((CornerReplay.onOpp _ _).mpr w) b.2⟩
  have accept : accepted s t g=oldCross := by
    rw [accepted,freeAll]; apply 𝒿                        
    exact fun e m v => smallFacts.2.2.1 _ m v.2
  refine ⟨accept,?_⟩
  change arrivals s g.edges _=firstTips
  rw [accept]
  have fresh : vertices oldCross \ vertices g.edges=firstNew := by
    rw [smallFacts.2.2.2.1]
    ext p
    have empty (m : p∈firstNew) := vacantSite before (pocketMono size _ (smallFacts.2.2.2.2.1 _ m))
    simp only [𝓋               ,𝒦               ]; constructor
    · rintro ⟨a|b,c⟩
      · exact (c (old a)).elim
      · exact b
    · intro m; exact ⟨Or.inr m,empty m⟩
  have calcFirst : simpleArrivals firstNew oldCross=firstTips := by decide
  simpa [arrivals,fresh,pointsAllowed,simpleArrivals] using calcFirst

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.VNorthWest
namespace VNorthWestFacts
end VNorthWestFacts
open VNorthWestFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Sloping VNorth

private theorem VNorthWestFacts.noJet {H t : ℕ} {p q : Point} (age : 4≤t) (face : rank true q=top true (t+1)) :
    mkEdge p q∉(stream H).jetsAt (t+1) := by
  rw [lowerJets]; intro m
  unfold lowJets at m; split at m
  · have eq := 𝒢.mp                    m
    unfold lowEdge at eq
    rcases in_mk_edge eq with ⟨_,atQ⟩|⟨_,atQ⟩ <;> rw [atQ] at face <;> dsimp [rank,top,level] at face <;> omega
  · simp at m

theorem rawWest {H t : ℕ} {p q : Point} (age : 4≤t) (face : rank true q=top true (t+1)) :
    mkEdge p q∈offers (stream H) (t+1) (run (stream H) t) ↔
    (∃ u, (p,u)∈(run (stream H) t).live ∧ q-p∈stepDirs true t) := by
  rw [raw (w:=true) face,or_iff_left (noJet age face)]

private theorem VNorthWestFacts.vacant {H t : ℕ} {p : Point} (high : level t-6<p.2-p.1) (ahead : (p.1-1)/2<p.2)
    (size : p.2≤(H:ℤ)) (clear : 2<p.1+p.2) : p∉vertices (run (stream H) t).edges := by
  rintro m
  obtain ⟨e,hit,ep⟩ := 𝒜.mp                  m
  have ends : p=e.1 ∨ p=e.2 := by simpa using ep
  rcases (envelope H t _).history e hit with wall|old
  · have shape := wallEndpoints wall
    unfold backSite onLip at shape
    rcases ends with rfl|rfl <;> omega
  · have a:=old.1.2.2; have b:=old.2.2.2
    rcases ends with rfl|rfl <;> omega

theorem absorb {H : ℕ} {p : Point} (lo : 1≤p.2) (hi : p.2≤(H:ℤ)) (line : p.1+p.2=2) :
    p∈vertices (stream H).walls := by
  let i := (p.2-1).toNat
  have ii : (i:ℤ)=p.2-1 := by dsimp [i]; omega
  have pt : p=(1-(i:ℤ),(i:ℤ)+1) := Prod.ext (by omega) (by omega)
  have edge : mkEdge (1-(i:ℤ),(i:ℤ)) (1-(i:ℤ),(i:ℤ)+1)∈vRear H := by
    apply 𝒜.mpr                 
    refine ⟨i,𝒯.mpr                (by omega),?_⟩
    dsimp only; split <;> exact 𝒽                      ..
  rw [pt]; exact (bothVertices (F:=(stream H).walls) (𝒱                     _ edge)).2

theorem rawArrow {H t : ℕ} {p q : Point} (face : rank true q=top true (t+1))
    (off : mkEdge p q∈offers (stream H) (t+1) (run (stream H) t)) : Arrow H (vRear H) t p q := by
  obtain ⟨u,v,eq,arr⟩ := offered off
  rcases in_mk_edge eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact arr
  · have b := arr.prev.2.2
    dsimp [rank,top] at face; have g := strictLevel t; omega

theorem admitted {H t : ℕ} {p q : Point} (age : 4≤t) (early : t+1≤H+2)
    (face : rank true q=top true (t+1)) (near : 2<q.1+q.2)
    (off : mkEdge p q∈offers (stream H) (t+1) (run (stream H) t)) :
    q∉vertices (run (stream H) t).edges ∧ (stream H).allowed q=true ∧
      mkEdge p q∈accepted (stream H) (t+1) (run (stream H) t) := by
  have arr := rawArrow face off
  have limit := arr.destBound.1
  have g:=strictLevel t
  have line : q.2-q.1=level (t+1)-6 := face
  have y := limit.2.1; have x:=limit.1
  have fresh : q∉vertices (run (stream H) t).edges := by
    apply vacant <;> unfold level at * <;> omega
  refine ⟨fresh,by dsimp [stream,lower,oneSide,insideCap,looseCap]; simp only [decide_eq_true_eq]; omega,?_⟩
  rw [lowerAccepted]; apply 𝒞.mpr                
  refine ⟨off,rfl,fun m => fresh (bothVertices m).2,?_⟩
  rintro ⟨diag,cross⟩
  have steps := (tightMove (arrowRank arr true) face arr.head).2
  rw [diag_mk,𝒶               ,bne_iff_ne,bne_iff_ne] at diag
  have changeBy : q.1-p.1= -1 ∧ q.2-p.2=1 ∧ t%2=0 := by
    unfold stepDirs at steps; split at steps
    · rename_i even
      have e:=𝒢.mp                    steps
      have a:=congrArg Prod.fst e; have b:=congrArg Prod.snd e; dsimp [dx] at a b; omega
    · simp only [𝒩                ,𝒢                   ] at steps
      rcases steps with e|e <;> have a:=congrArg Prod.fst e <;> have b:=congrArg Prod.snd e <;>
        dsimp [dx] at a b <;> omega
  rw [opp_mk] at cross
  have missing : (p.1,q.2)∉vertices (run (stream H) t).edges := by
    apply vacant <;> dsimp <;> unfold level at * <;> omega
  exact missing (bothVertices cross).1

private theorem VNorthWestFacts.canon {H t : ℕ} {e : Edge} (m : e∈accepted (stream H) (t+1) (run (stream H) t)) :
    mkEdge e.1 e.2=e := by
  obtain ⟨p,v,rfl,_⟩ := offered (𝒞.mp                 (𝒞.mp                 m).1).1
  exact canon_mk _ _

theorem neighborsWest {H t : ℕ} {p q : Point} (age : 4≤t) (early : t+1≤H+2)
    (face : rank true q=top true (t+1)) (near : 2<q.1+q.2) :
    p∈neighbors (accepted (stream H) (t+1) (run (stream H) t)) q ↔
      p∈points (run (stream H) t) ∧ q-p∈stepDirs true t := by
  rw [neighbor_mk (fun _ e => canon e),mk_swap p q]
  have r := rawWest (H:=H) (p:=p) age face
  constructor
  · intro ok
    obtain ⟨u,m,step⟩ := r.mp (𝒞.mp                 (𝒞.mp                 ok).1).1
    exact ⟨point_mem.mpr ⟨u,m⟩,step⟩
  · rintro ⟨lit,step⟩
    obtain ⟨u,m⟩ := point_mem.mp lit
    exact (admitted age early face near (r.mpr ⟨u,m,step⟩)).2.2

theorem allInside (H t : ℕ) (early : 4+t≤H+2) (p u : Point)
    (face : rank true p=top true (4+t)) (hot : (p,u)∈(run (stream H) (4+t)).live) : 2<p.1+p.2 := by
  induction t generalizing p u with
  | zero =>
    have b := ((envelope H 4 _).live p u hot).1
    have l:=b.2.1; have r:=b.1.1
    dsimp [rank,top,level] at face; omega
  | succ t ih =>
    let n := 4+t
    change rank true p=top true (n+1) at face
    change (p,u)∈(run (stream H) (n+1)).live at hot
    obtain ⟨old,_,_,nb⟩ := memArrivals.mp hot
    have seg := (neighbor_mk (fun _ e => canon e) p u).mp nb
    rw [mk_swap u p] at seg
    obtain ⟨z,prev,way⟩ := (rawWest (H:=H) (by dsimp [n]; omega) face).mp
      (𝒞.mp                 (𝒞.mp                 seg).1).1
    have orig := ih (by omega) u z (starting face way) prev
    have carry : 2≤p.1+p.2 := by
      unfold stepDirs at way; split at way
      · have eq:=𝒢.mp                    way; have x:=congrArg Prod.fst eq; have y:=congrArg Prod.snd eq
        dsimp [dx] at x y; omega
      · simp only [𝒩                ,𝒢                   ] at way
        rcases way with e|e <;> have x:=congrArg Prod.fst e <;> have y:=congrArg Prod.snd e <;> dsimp [dx] at x y <;> omega
    by_contra! bad
    have on : p.1+p.2=2 := by omega
    have bound := (lowerTips H (vRear H) (n+1) p u hot).1.2.1
    have upper : p.2≤(H:ℤ) := by dsimp [n] at bound; omega
    have lower : 1≤p.2 := by dsimp [rank,top,level,n] at face; omega
    obtain ⟨e,w,h⟩ := 𝒜.mp                  (absorb lower upper on)
    exact old (𝒜.mpr                  ⟨e,wallsRemain _ _ w,h⟩)

end ToothpickGrowth.Room.Frozen.Horizontal.VNorthWest
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.VNorthWest
namespace VWestProfileFacts
end VWestProfileFacts
open VWestProfileFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Sloping VNorth

def val (H t : ℕ) (p : Point) : ZMod 2 := CensusBits.bit (p∈points (run (stream H) t))

def parents (H t : ℕ) (q : Point) :=
  ((stepDirs true t).image fun d => q-d).filter (·∈points (run (stream H) t))

theorem count {H t : ℕ} {q : Point} (age : 4≤t) (early : t+1≤H+2)
    (face : rank true q=top true (t+1)) (within : 2<q.1+q.2) :
    q∈points (run (stream H) (t+1)) ↔ (parents H t q).card=1 := by
  have star : neighbors (accepted (stream H) (t+1) (run (stream H) t)) q=parents H t q := by
    ext p; rw [neighborsWest age early face within]
    simp only [parents,𝒞                ,𝒥               ]
    exact ⟨fun ⟨m,s⟩ => ⟨⟨q-p,s,by abel⟩,m⟩,fun ⟨⟨b,h,e⟩,f⟩ => ⟨f,by rw [←e]; rw [sub_sub_cancel]; exact h⟩⟩
  rw [←star,point_mem]
  constructor
  · rintro ⟨u,m⟩; exact (memArrivals.mp m).2.2.1
  · intro one
    obtain ⟨u,mem⟩ := 𝓈.mp               (by omega : 0<(neighbors (accepted (stream H) (t+1) (run (stream H) t)) q).card)
    obtain ⟨p,move⟩ := (neighborsWest age early face within).mp mem
    obtain ⟨v,live⟩ := point_mem.mp p
    have raw := (rawWest (H:=H) age face).mpr ⟨v,live,move⟩
    have goods := admitted age early face within raw
    exact ⟨u,memArrivals.mpr ⟨goods.1,goods.2.1,one,mem⟩⟩

private theorem VWestProfileFacts.bitEq {P Q : Prop} [Decidable P] [Decidable Q] (h : P↔Q) :
    CensusBits.bit P=CensusBits.bit Q := by
  by_cases a : P
  · simp [CensusBits.bit,a,h.mp a]
  · simp [CensusBits.bit,a,mt h.mpr a]

theorem forward {H t : ℕ} {q : Point} (age : 4≤t) (early : t+1≤H+2)
    (face : rank true q=top true (t+1)) (within : 2<q.1+q.2) (ev : t%2=0) :
    val H (t+1) q=val H t (q-(-1,1)) := by
  have c := count (H:=H) age early face within
  have shape : parents H t q=({q-(-1,1)}:Finset Point).filter (·∈points (run (stream H) t)) := by
    simp [parents,stepDirs,dx,ev]
  rw [shape] at c
  exact (bitEq c).trans (CensusBits.single _ _)

theorem fork {H t : ℕ} {q : Point} (age : 4≤t) (early : t+1≤H+2)
    (face : rank true q=top true (t+1)) (within : 2<q.1+q.2) (odd : t%2≠0) :
    val H (t+1) q=val H t (q-(0,1))+val H t (q-(-1,0)) := by
  have c := count (H:=H) age early face within
  have shape : parents H t q=({q-(0,1),q-(-1,0)}:Finset Point).filter (·∈points (run (stream H) t)) := by
    simp [parents,stepDirs,dx,odd,𝓪               ]
  rw [shape] at c
  have sep : q-(0,1)≠q-(-1,0) := by intro h; have h':=congrArg Prod.fst h; dsimp at h'; omega
  exact (bitEq c).trans (CensusBits.plain _ _ sep _)

theorem physical {H : ℕ} (size : 2≤H) (n : ℕ) (early : 4+n≤H+2) (q : Point)
    (face : rank true q=top true (4+n)) :
    val H (4+n) q=Diamond.slantFront (looseCap H) n (q.1+q.2-6) := by
  induction n generalizing q with
  | zero =>
    change val H 4 q=(if 1<looseCap H ∧ q.1+q.2-6= -1 then 1 else 0)
    have f : q.2-q.1= -1 := by simpa [rank,top,level] using face
    by_cases hit : q=(3,2)
    · subst q; have fl := first size (x:=3)
      change val H 4 (3,2)=_ at fl
      simpa [looseCap,show (1:ℤ)<8*(H:ℤ)+20 by omega] using fl
    · have ab : ¬(1<looseCap H ∧ q.1+q.2-6= -1) := by
        rintro ⟨_,a⟩; apply hit; apply Prod.ext <;> dsimp <;> omega
      have no : q∉points (run (stream H) 4) := by
        rintro m
        obtain ⟨u,hot⟩ := point_mem.mp m
        have s:=((envelope H 4 _).live q u hot).1
        have l:=s.2.1; have r:=s.1.1
        apply hit; apply Prod.ext <;> dsimp <;> omega
      simp [val,CensusBits.bit,no,ab]
  | succ n ih =>
    let t := 4+n
    change rank true q=top true (t+1) at face
    change val H (t+1) q=Diamond.slantFront _ (n+1) _
    have far : Diamond.supportSum (n+1)<looseCap H := by dsimp [Diamond.supportSum,looseCap]; omega
    rw [Diamond.slantFront]
    by_cases within : 2<q.1+q.2
    · rw [if_pos ⟨far,by omega⟩]
      by_cases ev : n%2=0
      · rw [if_pos ev,forward (by dsimp [t]; omega) (by dsimp [t]; omega) face within (by dsimp [t]; omega)]
        have move : (-1,1)∈stepDirs true t := by simp [stepDirs,dx,t,show (4+n)%2=0 by omega]
        have prev := starting (p:=q-(-1,1)) face (by simpa using move)
        rw [ih (by omega) _ prev]
        congr 1; dsimp; omega
      · rw [if_neg ev,fork (by dsimp [t]; omega) (by dsimp [t]; omega) face within (by dsimp [t]; omega)]
        have a : (0,1)∈stepDirs true t := by simp [stepDirs,dx,t,show (4+n)%2≠0 by omega]
        have b : (-1,0)∈stepDirs true t := by simp [stepDirs,dx,t,show (4+n)%2≠0 by omega]
        have pa := starting (p:=q-(0,1)) face (by simpa using a)
        have pb := starting (p:=q-(-1,0)) face (by simpa using b)
        rw [ih (by omega) _ pa,ih (by omega) _ pb]
        congr 2 <;> dsimp <;> omega
    · rw [if_neg (by omega)]
      have no : q∉points (run (stream H) (t+1)) := by
        rintro m; obtain ⟨u,hot⟩ := point_mem.mp m
        exact within (allInside H (n+1) early q u face hot)
      simp [val,CensusBits.bit,no]

theorem signedWave {H : ℕ} (size : 2≤H) (n : ℕ) (early : 4+n≤H+2) (q : Point)
    (face : rank true q=top true (4+n)) :
    val H (4+n) q=Diamond.halfLine (n/2) (q.1+q.2-6) := by
  rw [physical size n early q face,Diamond.slantClosed,if_pos]
  dsimp [Diamond.supportSum,looseCap]; omega

end ToothpickGrowth.Room.Frozen.Horizontal.VNorthWest
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VSeparation
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Sloping VNorth VNorthWest

def z (p : Point) : ℤ := p.1+p.2-6

theorem bits {H n : ℕ} (large : 2≤H) (early : 4+n≤H+2) {p : Point}
    (face : rank true p=top true (4+n)) :
    p∈points (run (stream H) (4+n)) ↔ Diamond.halfLine (n/2) (z p)≠0 := by
  unfold z
  rw [←signedWave large n early p face]
  by_cases m : p∈points (run (stream H) (4+n)) <;> simp [val,CensusBits.bit,m]

theorem previous (k : ℕ) (kp : 2≤k) {p : Point} :
    let D : ℕ := 2*2^k
    p.2-p.1=3*(D:ℤ)-5 →
    (p∈points (run (stream (2*D)) (2*D+1)) ↔
      (-3≤z p ∧ z p≤(D:ℤ)-7 ∧ z p%2=1) ∨ z p=(D:ℤ)-3) := by
  let D : ℕ := 2*2^k
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  change p.2-p.1=3*(D:ℤ)-5 → _
  intro f
  have clock : 4+(2*D-3)=2*D+1 := by omega
  have face : rank true p=top true (4+(2*D-3)) := by rw [clock]; dsimp [rank,top,level]; omega
  have h:=bits (H:=2*D) (by omega) (n:=2*D-3) (by omega) face
  rw [clock,show (2*D-3)/2=2*2^k-2 by dsimp [D]; omega,VBack.elbowProfile k kp] at h
  simpa [D] using h

theorem last (k : ℕ) (kp : 2≤k) {p : Point} :
    let D : ℕ := 2^k
    p.2-p.1=3*(D:ℤ)-4 →
    (p∈points (run (stream (2*D)) (2*D+2)) ↔
      z p=(D:ℤ)-6 ∨ z p=(D:ℤ)-4 ∨ z p=(D:ℤ)-2) := by
  let D : ℕ := 2^k
  have size : 4≤D := 𝒰                    (by decide : 0<(2:ℕ)) kp
  change p.2-p.1=3*(D:ℤ)-4 → _
  intro f
  have clock : 4+(2*D-2)=2*D+2 := by omega
  have face : rank true p=top true (4+(2*D-2)) := by rw [clock]; dsimp [rank,top,level]; omega
  have h:=bits (H:=2*D) (by omega) (n:=2*D-2) (by omega) face
  rw [clock] at h
  have wave:=Diamond.resetTriple k kp (z p)
  change Diamond.slantFront (4*(D:ℤ)-2) (2*D-2) (z p)≠0 ↔ _ at wave
  rw [Diamond.slantClosed,if_pos (by dsimp [Diamond.supportSum]; omega)] at wave
  exact h.trans wave

/-- Every point strictly below the mirror on the final northwest support
has one of just two locations. Single incoming directions are distinguished
by the penultimate signed Pascal row; every other point has no record. -/
theorem oriented (k : ℕ) (kp : 2≤k) (p u : Point) :
    let D : ℕ := 2*2^k
    p.2<2*(D:ℤ) → p.2-p.1=3*(D:ℤ)-4 →
    ((p,u)∈(run (standard (2*D) (vRear (2*D))) (2*D+2)).live ↔
      (p=(-(D:ℤ)+2,2*(D:ℤ)-2) ∧ u=p-(0,1)) ∨
      (p=(-(D:ℤ)+3,2*(D:ℤ)-1) ∧ u=p-(-1,0))) := by
  let D : ℕ := 2*2^k
  let H := 2*D
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  have dy : D=2^(k+1) := by simp [D,pow_succ,𝓒           ]
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  change p.2<2*(D:ℤ) → p.2-p.1=3*(D:ℤ)-4 → _
  intro low face
  rw [ordinaryLower (vRearSym H) le_rfl (by omega : p.2<(H:ℤ))]
  have locations : p∈points (run (stream H) (H+2)) ↔
      p=(-(D:ℤ)+2,2*(D:ℤ)-2) ∨ p=(-(D:ℤ)+3,2*(D:ℤ)-1) := by
    have f := last (k+1) (by omega) (p:=p)
    rw [←dy] at f
    rw [f face]; dsimp [z]
    constructor
    · rintro (a|a|a)
      · left; apply Prod.ext <;> dsimp <;> omega
      · right; apply Prod.ext <;> dsimp <;> omega
      · omega
    · rintro (rfl|rfl) <;> dsimp <;> omega
  have dir {v : Point} (m : (p,v)∈(run (stream H) (H+2)).live) :
      (p=(-(D:ℤ)+2,2*(D:ℤ)-2) ∧ v=p-(0,1)) ∨
      (p=(-(D:ℤ)+3,2*(D:ℤ)-1) ∧ v=p-(-1,0)) := by
    have loc := locations.mp (point_mem.mpr ⟨v,m⟩)
    have nb := (memArrivals.mp m).2.2.2
    have topF : rank true p=top true (H+1+1) := by dsimp [rank,top,level,H]; omega
    have within : 2<p.1+p.2 := by rcases loc with a|a <;> rw [a] <;> dsimp <;> omega
    obtain ⟨old,step⟩ := (neighborsWest (H:=H) (t:=H+1) (by omega) (by omega) topF within).mp nb
    have options : p-v=(-1,0) ∨ p-v=(0,1) := by simpa [stepDirs,dx,H,show (2*D+1)%2≠0 by omega] using step
    have prevLine : v.2-v.1=3*(D:ℤ)-5 := by
      rcases options with a|a
      all_goals
        have x:=congrArg Prod.fst a
        have y:=congrArg Prod.snd a
        dsimp at x y; omega
    have prior := (previous k kp (p:=v) prevLine).mp old
    change (-3≤z v ∧ z v≤(D:ℤ)-7 ∧ z v%2=1) ∨ z v=(D:ℤ)-3 at prior
    dsimp [z] at prior
    rcases loc with a|a
    · left; refine ⟨a,?_⟩
      rcases options with s|s
      · rw [a] at s; have x:=congrArg Prod.fst s; have y:=congrArg Prod.snd s; dsimp at x y; omega
      · rw [←s]; abel
    · right; refine ⟨a,?_⟩
      rcases options with s|s
      · rw [←s]; abel
      · rw [a] at s; have x:=congrArg Prod.fst s; have y:=congrArg Prod.snd s; dsimp at x y; omega
  constructor
  · exact dir
  · intro h
    have loc := h.imp And.left And.left
    obtain ⟨v,m⟩ := point_mem.mp (locations.mpr loc)
    have received := dir m
    have a : v=u := by
      rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases received with ⟨c,d⟩|⟨c,d⟩
      all_goals first | exact d.trans b.symm | have q := congrArg Prod.fst (a.symm.trans c); dsimp at q; omega
    rwa [←a]

end ToothpickGrowth.Room.Frozen.Horizontal.VSeparation
end

section
namespace ToothpickGrowth.Room.Frozen.Inversion
namespace InversionFacts
end InversionFacts
open InversionFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Lattice half-turn. A canonical undirected edge reverses its endpoint
order, while the ordered site and incoming neighbor retain their roles. -/
def point (o p : Point) : Point := (o.1-p.1,o.2-p.2)
def edge (o : Point) (e : Edge) : Edge := (point o e.2,point o e.1)
def record (o : Point) (e : Point×Point) := (point o e.1,point o e.2)
def edges (o : Point) (S : Finset Edge) := S.image (edge o)
def records (o : Point) (S : Finset (Point×Point)) := S.image (record o)
@[simp] theorem point2 (o p : Point) : point o (point o p)=p := by apply Prod.ext <;> dsimp [point] <;> omega
@[simp] theorem edge2 (o : Point) (e : Edge) : edge o (edge o e)=e := by simp [edge]
@[simp] theorem record2 (o : Point) (e : Point×Point) : record o (record o e)=e := by simp [record]
@[simp] theorem pointInj {o p q : Point} : point o p=point o q ↔ p=q :=
  ⟨fun h => by simpa using congrArg (point o) h,congrArg _⟩
@[simp] theorem edgeInj {o : Point} {e f : Edge} : edge o e=edge o f ↔ e=f :=
  ⟨fun h => by simpa using congrArg (edge o) h,congrArg _⟩
@[simp] theorem recInj {o : Point} {e f : Edge} : record o e=record o f ↔ e=f :=
  ⟨fun h => by simpa using congrArg (record o) h,congrArg _⟩
@[simp] theorem memEdges (o : Point) (e : Edge) (S : Finset Edge) : edge o e∈edges o S ↔ e∈S := by simp [edges]
@[simp] theorem memRecords (o : Point) (e : Edge) (S : Finset Edge) : record o e∈records o S ↔ e∈S := by simp [records]
@[simp] theorem onMk (o p q : Point) : edge o (mkEdge p q)=mkEdge (point o p) (point o q) := by
  obtain ⟨a,b⟩ := p; obtain ⟨c,d⟩ := q
  by_cases x : a=c
  · subst c
    by_cases y : b=d
    · subst d; simp [edge,mkEdge,ptLe,point]
    · by_cases lt : b<d <;> simp [edge,mkEdge,ptLe,point,lt,y,le_of_lt,show d≤b ↔ ¬b<d by omega] <;>
        (try split_ifs) <;> (try simp_all) <;> omega
  · by_cases lt : a<c
    · have rev : ¬o.1-a<o.1-c := by omega
      simp [edge,mkEdge,ptLe,point,x,lt,rev]
    · have rev : o.1-a<o.1-c := by omega
      simp [edge,mkEdge,ptLe,point,x,lt,rev]
@[simp] theorem opposite (o : Point) (e : Edge) : oppDiag (edge o e)=edge o (oppDiag e) := by
  change mkEdge _ _=edge o (mkEdge _ _)
  rw [onMk]; exact mk_swap _ _
@[simp] theorem diagonal (o : Point) (e : Edge) : isDiag (edge o e)=isDiag e := by
  apply 𝓀.mpr              ; simp [isDiag,edge,point,ne_comm]
theorem stars (o : Point) (S : Finset Edge) (p u : Point) :
    point o u∈neighbors (edges o S) (point o p) ↔ u∈neighbors S p := by
  rw [neighbor_iff,neighbor_iff]
  have ends (e : Edge) : ((edge o e).1=point o p ∧ (edge o e).2=point o u ∨
      (edge o e).1=point o u ∧ (edge o e).2=point o p) ↔ (e.1=p ∧ e.2=u ∨ e.1=u ∧ e.2=p) := by
    simp only [edge,pointInj]; tauto
  constructor
  · rintro ⟨e,m,i⟩; obtain ⟨f,h,rfl⟩ := 𝒥.mp                m; exact ⟨f,h,(ends f).mp i⟩
  · rintro ⟨f,h,i⟩; exact ⟨_,𝒲                       _ h,(ends f).mpr i⟩
theorem starImage (o : Point) (S : Finset Edge) (p : Point) :
    neighbors (edges o S) (point o p)=(neighbors S p).image (point o) := by
  ext u
  obtain ⟨u,rfl⟩ : ∃q,point o q=u := ⟨point o u,point2 _ _⟩
  simp [stars,𝒥               ]
theorem seen (o : Point) (S : Finset Edge) (p : Point) : point o p∈vertices (edges o S) ↔ p∈vertices S := by
  rw [vertex_iff,vertex_iff,starImage]
  exact ⟨fun ⟨_,m⟩ => (𝒥.mp                m).imp (fun _ => And.left),fun ⟨u,m⟩ => ⟨_,𝒲                       _ m⟩⟩
theorem count (o : Point) (S : Finset Edge) (p : Point) :
    (neighbors (edges o S) (point o p)).card=(neighbors S p).card := by
  rw [starImage,𝒹                             ]; exact fun _ _ h => pointInj.mp h

private theorem InversionFacts.heading {d b : Point} : -b∈branchDirs (-d) ↔ b∈branchDirs d := by
  rcases d with ⟨x,y⟩; rcases b with ⟨r,s⟩
  by_cases hx : x=0 <;> by_cases hy : y=0 <;>
    simp [branchDirs,hx,hy,Prod.mk.injEq] <;> omega
theorem branchOne {o : Point} {e : Edge} {p u : Point} (m : e∈branches p u) :
    edge o e∈branches (point o p) (point o u) := by
  obtain ⟨b,h,rfl⟩ := 𝒥.mp                m
  apply 𝒥.mpr               ; refine ⟨-b,𝒬.mpr                 ?_,?_⟩
  · have eq : ((point o p).1-(point o u).1,(point o p).2-(point o u).2)= -(p-u) := by apply Prod.ext <;> dsimp [point] <;> omega
    rw [eq]; exact heading.mpr (𝒬.mp                 h)
  · rw [onMk]; congr 1; apply Prod.ext <;> dsimp [point] <;> omega
theorem branch {o : Point} {e : Edge} {p u : Point} :
    edge o e∈branches (point o p) (point o u) ↔ e∈branches p u :=
  ⟨fun h => by simpa using branchOne (o:=o) h,branchOne⟩

def script (o : Point) (s : Script) : Script where
  walls := edges o s.walls
  jetsAt t := edges o (s.jetsAt t)
  seeds := records o s.seeds
  allowed p := s.allowed (point o p)
  allowsEdge e := s.allowsEdge (edge o e)
def state (o : Point) (z : State) : State := ⟨edges o z.edges,records o z.live⟩
theorem raw (o : Point) (s : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈offers (script o s) t (state o z) ↔ e∈offers s t z := by
  simp only [offers,𝒦               ,𝒜                 ,script,state,memEdges]
  apply or_congr_left
  constructor
  · rintro ⟨r,m,b⟩; obtain ⟨v,h,rfl⟩ := 𝒥.mp                m; exact ⟨v,h,branch.mp b⟩
  · rintro ⟨v,h,b⟩; exact ⟨record o v,(memRecords _ _ _).mpr h,branch.mpr b⟩
theorem freeEq (o : Point) (s : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈free (script o s) t (state o z) ↔ e∈free s t z := by
  unfold free; rw [𝒞                ,𝒞                ,raw]
  simp only [script,edge2,state,memEdges,opposite,diagonal]
theorem acceptEq (o : Point) (s : Script) (t : ℕ) (z : State) (e : Edge) :
    edge o e∈accepted (script o s) t (state o z) ↔ e∈accepted s t z := by
  simp only [accepted,𝒞                ,freeEq,opposite,diagonal]
theorem addImage (o : Point) (s : Script) (t : ℕ) (z : State) :
    accepted (script o s) t (state o z)=edges o (accepted s t z) := by
  ext e; obtain ⟨e,rfl⟩ : ∃f,edge o f=e := ⟨edge o e,edge2 _ _⟩
  rw [memEdges,acceptEq]
theorem runImage (o : Point) (s : Script) (t : ℕ) : run (script o s) t=state o (run s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    let z := run s t
    let A := accepted s (t+1) z
    change State.mk (edges o z.edges∪accepted _ _ _) (arrivals _ (edges o z.edges) (accepted _ _ _))=
      State.mk (edges o (z.edges∪A)) (records o (arrivals s z.edges A))
    rw [addImage,State.mk.injEq]
    constructor
    · simp [edges,A,z,𝓊                 ]
    · ext e
      obtain ⟨⟨p,u⟩,rfl⟩ : ∃f,record o f=e := ⟨record o e,record2 _ _⟩
      rw [memRecords]
      change (point o p,point o u)∈arrivals (script o s) (edges o z.edges) (edges o A) ↔ _
      rw [memArrivals,memArrivals,seen,count,stars]; simp [script]

end ToothpickGrowth.Room.Frozen.Inversion
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VSeparation
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Sloping VNorth VNorthWest

theorem edgeBelow {H t : ℕ} {R : Finset Edge} (sym : Edges H R) (early : t≤H+2)
    {e : Edge} (side : visible H e) :
    e∈(run (lower H R) t).edges ↔ e∈(run (standard H R) t).edges :=
  ((lowerPhase H R t early).edges _ side).symm.trans ((standardFits H t sym).edges _ side)

theorem nextLowerLink {H t : ℕ} (age : 4≤t) (early : t+1≤H+2) {p q : Point}
    (face : rank true q=top true (t+1)) (near : 2<q.1+q.2)
    (lit : p∈points (run (stream H) t)) (move : q-p∈stepDirs true t)
    (side : p.2<(H:ℤ)) : mkEdge p q∈(run (standard H (vRear H)) (t+1)).edges := by
  apply (edgeBelow (vRearSym H) early (visibleMk.mpr (Or.inl side))).mp
  apply 𝒪                     
  obtain ⟨u,m⟩ := point_mem.mp lit
  exact (admitted age early face near ((rawWest age face).mpr ⟨u,m,move⟩)).2.2

/-- Below the mirror every required elbow, with the single jump gap
deleted, is already occupied in the true V-room by contact. -/
theorem elbows (k : ℕ) (kp : 2≤k) {p : Point} :
    let D : ℕ := 2*2^k
    p.2<2*(D:ℤ) → 2<p.1+p.2 → p.2-p.1=3*(D:ℤ)-5 → p.2≠2*(D:ℤ)-2 →
    p∈vertices (run (standard (2*D) (vRear (2*D))) (2*D+2)).edges := by
  let D : ℕ := 2*2^k
  let H := 2*D
  let s := standard H (vRear H)
  change p.2<2*(D:ℤ) → 2<p.1+p.2 → p.2-p.1=3*(D:ℤ)-5 → p.2≠2*(D:ℤ)-2 → _
  intro low within face gap
  have parity : (D:ℤ)%2=0 := by dsimp [D]; omega
  have prev := previous k kp (p:=p) face
  have lit : p∈points (run (stream H) (H+1)) := by
    apply prev.mpr; change (-3≤z p ∧ z p≤(D:ℤ)-7 ∧ z p%2=1) ∨ z p=(D:ℤ)-3
    dsimp [z]; omega
  obtain ⟨u,m⟩ := point_mem.mp lit
  have real : (p,u)∈(run s (H+1)).live := (ordinaryLower (vRearSym H) (by omega) (by dsimp [H]; omega)).mpr m
  obtain ⟨e,old,mem⟩ := 𝒜.mp                  (liveOld (s:=s) rfl real)
  exact 𝒜.mpr                  ⟨e,𝒱                     _ old,mem⟩

/-- The contact row is entirely occupied, even where a pair of hits
cancels the only possible active record. Includes the mirror endpoint. -/
theorem separatingRow (k : ℕ) (kp : 2≤k) {q : Point} :
    let D : ℕ := 2*2^k
    q.2≤2*(D:ℤ) → 2<q.1+q.2 → q.2-q.1=3*(D:ℤ)-4 →
    q∈vertices (run (standard (2*D) (vRear (2*D))) (2*D+2)).edges := by
  let D : ℕ := 2*2^k
  let H := 2*D
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have parity : (D:ℤ)%2=0 := by dsimp [D]; omega
  change q.2≤2*(D:ℤ) → 2<q.1+q.2 → q.2-q.1=3*(D:ℤ)-4 → _
  intro low within line
  have face : rank true q=top true (H+1+1) := by dsimp [rank,top,level,H]; omega
  let a := q-(0,1)
  let b := q-(-1,0)
  have pa := previous k kp (p:=a) (by change a.2-a.1=3*(D:ℤ)-5; dsimp [a]; omega)
  have pb := previous k kp (p:=b) (by change b.2-b.1=3*(D:ℤ)-5; dsimp [b]; omega)
  have lit : a∈points (run (stream H) (H+1)) ∨ b∈points (run (stream H) (H+1)) := by
    apply Or.imp pa.mpr pb.mpr
    change ((-3≤z a ∧ z a≤(D:ℤ)-7 ∧ z a%2=1) ∨ z a=(D:ℤ)-3) ∨
      ((-3≤z b ∧ z b≤(D:ℤ)-7 ∧ z b%2=1) ∨ z b=(D:ℤ)-3)
    dsimp [z,a,b]; omega
  have short {p : Point} (m : p∈points (run (stream H) (H+1))) (way : q-p∈stepDirs true (H+1)) :
      q∈vertices (run (standard H (vRear H)) (H+2)).edges := by
    obtain ⟨u,hot⟩ := point_mem.mp m
    have bound := ((envelope H (H+1) _).live _ _ hot).1.1.2.1
    have link := nextLowerLink (H:=H) (t:=H+1) (by dsimp [H]; omega) (by omega) face within m way (by omega)
    exact (bothVertices link).2
  have odd : (H+1)%2≠0 := by dsimp [H]; omega
  rcases lit with left|right
  · apply short left
    simp [stepDirs,dx,odd,a]
  · apply short right
    simp [stepDirs,dx,odd,b]

end ToothpickGrowth.Room.Frozen.Horizontal.VSeparation
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary VSeparation

theorem local2 (D : ℕ) (p : Point) : localPoint D (localPoint D p)=p := by
  apply Prod.ext <;> dsimp [localPoint] <;> omega

theorem reflectLocal (D : ℕ) (p : Point) :
    localPoint D (point (2*(D:ℤ)) p)=((localPoint D p).1,-(localPoint D p).2) := by
  apply Prod.ext <;> dsimp [localPoint,point] <;> omega

theorem installedFlip (D : ℕ) (p : Point) :
    VBack.installed D (localPoint D (point (2*(D:ℤ)) p)) ↔ VBack.installed D (localPoint D p) := by
  rw [reflectLocal]; simp [VBack.installed,VBack.near,VBack.far]

/-- Every off-mirror vertex in the geometric separator is already
occupied at contact, within the transverse span where an interior site can
be reached. The original far wall and both new near layers are included. -/
theorem installedOld (k : ℕ) (kp : 2≤k) {p : Point} :
    let D : ℕ := 2*2^k
    0<p.2 → p.2<4*(D:ℤ) → p.2≠2*(D:ℤ) → VBack.installed D (localPoint D p) →
    p∈vertices (run (standard (2*D) (vRear (2*D))) (2*D+2)).edges := by
  let D : ℕ := 2*2^k
  let H := 2*D
  let s := standard H (vRear H)
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have below {p : Point} (pos : 0<p.2) (down : p.2<(H:ℤ)) (f : VBack.installed D (localPoint D p)) :
      p∈vertices (run s (H+2)).edges := by
    have y : 0≤(localPoint D p).2 := by dsimp [localPoint]; omega
    simp only [VBack.installed,VBack.near,VBack.far,abs_of_nonneg y] at f
    dsimp only [localPoint] at f
    rcases f with far|atRow|elbow
    · have fixed := Hull.vRearSite (H:=H) (p:=p) (by omega)
        (by dsimp [ToothpickGrowth.Room.Oblique.vRank,H]; omega)
      obtain ⟨e,m,ends⟩ := 𝒜.mp                  fixed
      exact 𝒜.mpr                  ⟨e,wallsRemain s _ (𝒱                     _ m),ends⟩
    · apply separatingRow k kp
      all_goals change _; first | exact le_of_lt (castH ▸ down) | omega
    · apply elbows k kp
      all_goals first | exact castH ▸ down | omega
  change 0<p.2 → p.2<4*(D:ℤ) → p.2≠2*(D:ℤ) → VBack.installed D (localPoint D p) → _
  intro pos top off built
  by_cases low : p.2<(H:ℤ)
  · exact below pos low built
  · have flip : VBack.installed D (localPoint D (point H p)) := by rw [castH,installedFlip]; exact built
    have exists' := below (p:=point H p) (by dsimp [point]; omega) (by dsimp [point]; omega) flip
    exact (vertex (runSym (standardSym H (vRearSym H)) (H+2)).1 p).mp exists'

def sealsAt (D : ℕ) (S : Finset Edge) : Prop :=
  ∀ a b, mkEdge a b∈VBack.seals → mkEdge (localPoint D a) (localPoint D b)∈S

theorem retains (k : ℕ) (kp : 2≤k) (n : ℕ) {p q : Point} :
    let D : ℕ := 2*2^k
    let H := 2*D
    let s := standard H (vRear H)
    sealsAt D (run s (H+2+n)).edges →
    (q,p)∈(run s (H+2+n+1)).live → chamber D p → chamber D q := by
  let D : ℕ := 2*2^k
  let H := 2*D
  let s := standard H (vRear H)
  let t := H+2+n
  change sealsAt D (run s t).edges → (q,p)∈(run s (t+1)).live → chamber D p → chamber D q
  intro seals tip inside
  by_contra out
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have span := Hull.roofBound H true (by dsimp [H,D]; positivity) (t+1) tip
  have sy := standardSym H (vRearSym H)
  have off := noAxis sy (by simp [NoAxis,standard]) (fun j => (jetFacts H j).1) (t+1) q p tip
  have adj := Mirror.shortRun (s:=s) (by simp [s,Mirror.ShortLive,standard]) (fun j => (jetFacts H j).2) (t+1) q p tip
  have loc : Adjacent (localPoint D q) (localPoint D p) := by dsimp [Adjacent,localPoint] at *; omega
  rcases VBack.isolated D (localPoint D q) (localPoint D p) (mt (chamberIff D q).mpr out) ((chamberIff D p).mp inside) loc with past|block
  · have old := installedOld k kp (p:=q) span.1 (by omega) (by omega) past
    obtain ⟨e,m,ends⟩ := 𝒜.mp                  old
    exact (memArrivals.mp tip).1 (𝒜.mpr                  ⟨e,Forward.currentSubset s (H+2) n m,ends⟩)
  · have diag:=block.1; have cross:=block.2
    apply Backward.legal tip
    constructor
    · rw [diag_mk] at diag ⊢; simp [localPoint] at diag ⊢; omega
    · rw [opp_mk] at cross ⊢
      have installedEdge := seals _ _ cross
      change mkEdge (localPoint D ((localPoint D q).1,(localPoint D p).2))
        (localPoint D ((localPoint D p).1,(localPoint D q).2))∈_ at installedEdge
      have a : localPoint D ((localPoint D q).1,(localPoint D p).2)=(q.1,p.2) := by apply Prod.ext <;> dsimp [localPoint] <;> omega
      have b : localPoint D ((localPoint D p).1,(localPoint D q).2)=(p.1,q.2) := by apply Prod.ext <;> dsimp [localPoint] <;> omega
      rw [a,b,mk_swap] at installedEdge; exact installedEdge

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal

def centre (D : ℕ) : Point := (-(D:ℤ),2*(D:ℤ))
def outer (D : ℕ) := standard (2*D) (vRear (2*D))
def localRoom (D : ℕ) := Inversion.script (centre D) (outer D)

def rearCensus (D : ℕ) : Prop :=
  ∀ p u, (p,u)∈(run (outer D) (2*D+2)).live → p.2<2*(D:ℤ) → p.2-p.1=3*(D:ℤ)-4

theorem recordIff (D t : ℕ) (p u : Point) :
    (p,u)∈(run (localRoom D) t).live ↔
      (localPoint D p,localPoint D u)∈(run (outer D) t).live := by
  rw [localRoom,Inversion.runImage]
  have rel:=Inversion.memRecords (centre D) (Inversion.record (centre D) (p,u)) (run (outer D) t).live
  rw [Inversion.record2] at rel; exact rel

theorem edgeIff (D t : ℕ) (e : Edge) :
    e∈(run (localRoom D) t).edges ↔ Inversion.edge (centre D) e∈(run (outer D) t).edges := by
  rw [localRoom,Inversion.runImage]
  have eq:=Inversion.memEdges (centre D) (Inversion.edge (centre D) e) (run (outer D) t).edges
  rw [Inversion.edge2] at eq; exact eq

theorem watchIff (D : ℕ) (e : Edge) :
    CornerReplay.visible (VBack.pocket D) e ↔ CornerReplay.visible (chamber D) (Inversion.edge (centre D) e) := by
  unfold CornerReplay.visible
  have eq (p) : chamber D (Inversion.point (centre D) p) ↔ VBack.pocket D p := by
    rw [chamberIff]; change VBack.pocket D (localPoint D (localPoint D p)) ↔ _; rw [local2]
  change _ ↔ chamber D (Inversion.point (centre D) e.2) ∨ chamber D (Inversion.point (centre D) e.1) ∨
    chamber D (Inversion.point (centre D) (e.2.1,e.1.2)) ∨ chamber D (Inversion.point (centre D) (e.1.1,e.2.2))
  simp only [eq]; tauto

theorem warmVacancy (D : ℕ) (size : 2≤D) {e : Edge} (visible : CornerReplay.visible (VBack.pocket D) e) :
    e∉(run (localRoom D) (2*D+2)).edges := by
  rw [edgeIff]; exact initialVacancy D size ((watchIff D e).mp visible)

set_option maxHeartbeats 900000 in
theorem launchTips (k : ℕ) (kp : 2≤k) (covered : rearCensus (2*2^k)) :
    let D : ℕ := 2*2^k
    (run (localRoom D) (2*D+2)).live=initialTips := by
  let D : ℕ := 2*2^k
  let H := 2*D
  let t := H+2
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have sy:=standardSym H (vRearSym H)
  have low (p u : Point) (down : p.2<(H:ℤ)) :
      (p,u)∈(run (outer D) t).live ↔
        (p=(-(D:ℤ)+2,2*(D:ℤ)-2) ∧ u=p-(0,1)) ∨ (p=(-(D:ℤ)+3,2*(D:ℤ)-1) ∧ u=p-(-1,0)) := by
    have form := VSeparation.oriented k kp p u (castH ▸ down)
    constructor
    · intro m; exact (form (covered _ _ m (castH ▸ down))).mp m
    · intro h
      apply (form _).mpr h
      change p.2-p.1=3*(D:ℤ)-4
      rcases h with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] <;> dsimp <;> omega
  change (run (localRoom D) t).live=_
  ext ⟨p,u⟩
  rw [recordIff]
  let a := localPoint D p
  let b := localPoint D u
  change (a,b)∈(run (outer D) t).live ↔ _
  by_cases first : a.2<(H:ℤ)
  · rw [low _ _ first]
    simp only [initialTips,𝒩                ,𝒢                   ,Prod.mk.injEq,Prod.ext_iff]
    dsimp [a,b,localPoint] at first ⊢; omega
  · by_cases line : a.2=(H:ℤ)
    · have no := noAxis sy (by simp [NoAxis,standard]) (fun j => (jetFacts H j).1) t
      have bad : (a,b)∉(run (outer D) t).live := fun m => no _ _ m line
      rw [iff_false_left bad]
      simp only [initialTips,𝒩                ,𝒢                   ,Prod.mk.injEq,Prod.ext_iff]
      dsimp [a,localPoint] at line; omega
    · have mirror : (point H a,point H b)∈(run (outer D) t).live ↔ (a,b)∈(run (outer D) t).live := (runSym sy t).2 a b
      rw [←mirror]
      rw [low _ _ (by dsimp [point]; omega)]
      simp only [initialTips,𝒩                ,𝒢                   ,Prod.mk.injEq,Prod.ext_iff]
      dsimp [a,b,localPoint,point] at first line ⊢; omega

theorem firstTick (k : ℕ) (kp : 2≤k) (covered : rearCensus (2*2^k)) :
    let D : ℕ := 2*2^k
    let s := localRoom D
    let t := 2*D+2
    (run s (t+1)).edges=(run s t).edges∪oldCross ∧ (run s (t+1)).live=firstTips := by
  let D : ℕ := 2*2^k
  let s := localRoom D
  let t := 2*D+2
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  have seed := launchTips k kp covered
  change (run s t).live=initialTips at seed
  have occupied : initialTips.image Prod.fst⊆vertices (run s t).edges := by
    intro p m
    obtain ⟨⟨w,u⟩,h,rfl⟩:=𝒥.mp                m
    rw [←seed] at h
    exact liveOld (s:=s) (by simp [s,localRoom,Inversion.script,Inversion.records,outer,standard]) h
  have none : s.jetsAt (t+1)=∅ := by
    change Inversion.edges _ (unoriented (axialJets (2*D) (t+1)))=∅
    rw [axialJets,if_neg (by dsimp [t]; omega)]; simp [unoriented,Inversion.edges]
  have proof := firstStep (D:=(D:ℤ)) (by exact_mod_cast size) seed occupied (fun _ => warmVacancy D (by omega)) none
    (fun _ => rfl) (fun _ => rfl)
  change (run s t).edges∪accepted s (t+1) (run s t)=(run s t).edges∪oldCross ∧ _
  exact ⟨congrArg _ proof.1,proof.2⟩

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal

def noJetsTouch (K : Point→Prop) (J : Finset Edge) : Prop :=
  ∀ e∈J, ¬K e.1 ∧ ¬K e.2

structure SecondFacts (D : ℤ) (K : Point→Prop) (z : State) : Prop where
  diagonals {e : Edge} (diag : isDiag e=true) (watch : CornerReplay.visible (VBack.pocket D) e) :
    e∈z.edges ↔ e∈oldCross
  visited {p : Point} (inside : VBack.pocket D p) : p∈vertices z.edges ↔ p∈oldSites
  tips {p u : Point} (behind : K p) : (p,u)∈z.live ↔ (p,u)∈diamondSeeds

theorem secondStep {D : ℤ} (size : 8≤D) (K : Point→Prop) {s : Script} {t : ℕ} {g : State}
    (history : Finset Edge) (past : g.edges=history∪oldCross) (live : g.live=firstTips)
    (before : ∀ e, CornerReplay.visible (VBack.pocket D) e → e∉history)
    (none : noJetsTouch K (s.jetsAt t)) (periph : ∀ p,VBack.pocket D p → K p)
    (straight : ∀ e∈s.jetsAt t,isDiag e=false)
    (allow : ∀ p,s.allowed p=true) (freeEdge : ∀ e,s.allowsEdge e=true) :
    SecondFacts D K (advance s t g) := by
  let A := accepted s t g
  have total : offers s t g=cardinals∪s.jetsAt t := by rw [offers,live]; rfl
  have inside2 := smallFacts.2.2.2.2.2.1
  have cardSite := smallFacts.2.2.2.2.2.2.1
  have cards := smallFacts.2.2.2.2.2.2.2.1
  have secondFresh {p : Point} (m : p∈secondNew) : p∉vertices g.edges := by
    rw [past]; simp only [vertices,𝒾                   ,𝒦               ,not_or]
    exact ⟨vacantSite before (pocketMono size _ (inside2 p m).1),(inside2 p m).2⟩
  have installed : cardinals⊆A := by
    intro e m
    obtain ⟨d,whereAt⟩ := cards e m
    have absent : e∉g.edges := by
      intro h
      rcases whereAt with one|two
      · exact secondFresh one (𝒜.mpr                  ⟨e,h,𝒽                      ..⟩)
      · exact secondFresh two (𝒜.mpr                  ⟨e,h,𝓏                        (𝓍                         _)⟩)
    apply 𝒞.mpr                ; constructor
    · apply 𝒞.mpr                
      exact ⟨total ▸ 𝒱                     _ m,freeEdge e,absent,by simp [d]⟩
    · simp [d]
  have only {e} (m : e∈A) : e∈cardinals ∨ e∈s.jetsAt t := by
    have offered := (𝒞.mp                 (𝒞.mp                 m).1).1
    rwa [total,𝒦               ] at offered
  have stars {p : Point} (inside : K p) : neighbors A p=neighbors cardinals p := by
    ext u; rw [neighbor_iff,neighbor_iff]
    constructor
    · rintro ⟨e,h,ends⟩
      rcases only h with m|j
      · exact ⟨e,m,ends⟩
      · obtain ⟨left,right⟩ := none e j
        rcases ends with ⟨eq,_⟩|⟨_,eq⟩
        · exact (left (eq ▸ inside)).elim
        · exact (right (eq ▸ inside)).elim
    · rintro ⟨e,m,ends⟩; exact ⟨e,installed m,ends⟩
  have oldTips : firstTips.image Prod.fst⊆vertices g.edges := by
    have finite : firstTips.image Prod.fst⊆vertices oldCross := by decide
    rw [past]; simp only [vertices,𝒾                   ]; exact finite.trans 𝓅                        
  have newSites : vertices cardinals \ vertices g.edges=secondNew := by
    rw [cardSite]; ext p
    simp only [𝓋               ,𝒦               ]
    exact ⟨fun ⟨h,v⟩ => h.elim (fun a => (v (oldTips a)).elim) id,fun m => ⟨Or.inr m,secondFresh m⟩⟩
  have computed : arrivals s g.edges cardinals=diamondSeeds := by
    have stub : ((secondNew.filter fun p => (neighbors cardinals p).card=1).biUnion
      fun p => (neighbors cardinals p).image fun u => (p,u))=diamondSeeds := by decide
    simpa [arrivals,newSites,allow] using stub
  constructor
  · intro e d watch
    change e∈g.edges∪A ↔ _
    have noAdd : e∉A := fun h => (only h).elim (fun c => by have x:=(cards e c).1; simp_all)
      (fun j => by have x:=straight e j; simp_all)
    simp [past,before e watch,noAdd]
  · intro p inside
    change p∈vertices (g.edges∪A) ↔ _
    have real : p∈vertices A ↔ p∈vertices cardinals := by rw [vertex_iff,vertex_iff,stars (periph p inside)]
    have start := vacantSite before inside
    have oldSeed : p∉initialTips.image Prod.fst := by
      have all : ∀ p∈initialTips.image Prod.fst,VBack.near p= -4 := by decide
      exact fun m => (ne_of_gt inside.1) (all p m)
    have small : firstTips.image Prod.fst⊆firstNew := by decide
    have six : firstNew∪secondNew=oldSites := by decide
    rw [←six,past]
    simp only [vertices,𝒾                   ,𝒦               ] at real start ⊢
    rw [real]; change (p∈vertices history ∨ p∈vertices oldCross) ∨ p∈vertices cardinals ↔ _
    rw [smallFacts.2.2.2.1,cardSite]; simp only [𝒦               ]
    have s := @small p; tauto
  · intro p u behind
    change (p,u)∈arrivals s g.edges A ↔ _
    rw [←computed,memArrivals,memArrivals,stars behind]

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal Forward

def behind (D : ℕ) (p : Point) := ¬ahead D (localPoint D p)

theorem farLeft {D : ℕ} {p : Point} (inside : VBack.pocket D p) : -4<p.1 := by
  have b:=inside.1
  dsimp [VBack.near] at b; have pos:=abs_nonneg p.2; omega

theorem aheadX {D : ℕ} {p : Point} (inside : ahead D (localPoint D p)) : p.1 < -2*(D:ℤ)-2 := by
  dsimp [ahead,localPoint] at inside; omega

theorem behindPocket {D : ℕ} (size : 2≤D) {p : Point} (inside : VBack.pocket D p) : behind D p := by
  intro outside; have b:=aheadX outside; have a:=farLeft inside; omega

theorem nozzleAhead {D n : ℕ} {u p : Point} (j : (u,p)∈axialJets (2*D) (2*D+2+n+1)) :
    ahead D u ∧ ahead D p := by
  unfold axialJets at j; split at j
  next cond =>
    simp only [𝒩                ,𝒢                   ,Prod.mk.injEq] at j
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [ahead] <;> omega
  next => simp at j

theorem jetEnds {D n : ℕ} {e : Edge} (j : e∈(localRoom D).jetsAt (2*D+2+n+1)) :
    (¬behind D e.1 ∧ ¬behind D e.2) ∧ isDiag e=false := by
  obtain ⟨f,h,rfl⟩ := 𝒥.mp                j
  obtain ⟨⟨u,p⟩,m,rfl⟩ := 𝒥.mp                h
  change (¬behind D (Inversion.edge (centre D) (mkEdge u p)).1 ∧ ¬behind D (Inversion.edge (centre D) (mkEdge u p)).2) ∧ _
  have both:=nozzleAhead m
  have one (q) : localPoint D (Inversion.point (centre D) q)=q := local2 D q
  constructor
  · unfold behind; rcases mk_cases u p with eq|eq <;> rw [eq] <;> simp [Inversion.edge,one,both]
  · rw [Inversion.diagonal,diag_mk]
    unfold axialJets at m; split at m
    next cond => simp only [𝒩                ,𝒢                   ,Prod.mk.injEq] at m
                 rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    next => simp at m

theorem jetOff {D n : ℕ} (size : 2≤D) {e : Edge} (j : e∈(localRoom D).jetsAt (2*D+2+n+1)) :
    ¬CornerReplay.visible (VBack.pocket D) e := by
  have ends:=(jetEnds j).1
  have left:=aheadX (not_not.mp ends.1); have right:=aheadX (not_not.mp ends.2)
  rintro (a|b|c|d)
  all_goals first | have f:=farLeft a; omega | have f:=farLeft b; omega |
    have f:=farLeft c; dsimp at f; omega | have f:=farLeft d; dsimp at f; omega

theorem localShort (D t : ℕ) {p u : Point} (m : (p,u)∈(run (localRoom D) t).live) : Adjacent p u := by
  have w := (recordIff D t p u).mp m
  have b:=Mirror.shortRun (s:=outer D) (by simp [outer,standard,Mirror.ShortLive]) (fun j => (jetFacts (2*D) j).2) t _ _ w
  dsimp [Adjacent,localPoint] at *; omega

theorem sourceBehind {D t : ℕ} (size : 2≤D) {p u : Point} {e : Edge} (tip : (p,u)∈(run (localRoom D) t).live)
    (branch : e∈branches p u) (see : CornerReplay.visible (VBack.pocket D) e) : behind D p := by
  intro far
  have bad:=aheadX far
  obtain ⟨b,dir,rfl⟩ := 𝒥.mp                branch
  have unit:=direction_bounds (localShort D t tip) (𝒬.mp                 dir)
  rw [CornerReplay.onMk] at see
  rcases see with a|b|c|d
  all_goals first | have f:=farLeft a; omega | have f:=farLeft b; dsimp at f; omega |
    have f:=farLeft c; dsimp at f; omega | have f:=farLeft d; dsimp at f; omega

theorem resetData (k : ℕ) (kp : 2≤k) (covered : rearCensus (2*2^k)) :
    let D : ℕ := 2*2^k
    SecondFacts D (behind D) (run (localRoom D) (2*D+4)) := by
  let D : ℕ := 2*2^k
  let s := localRoom D
  let t := 2*D+2
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  obtain ⟨edges,tips⟩ := firstTick k kp covered
  change SecondFacts (D:ℤ) (behind D) (advance s (t+1+1) (run s (t+1)))
  apply secondStep (by exact_mod_cast size) _ (run s t).edges edges tips
  · exact fun _ => warmVacancy D (by omega)
  · exact fun _ m => (jetEnds (n:=1) m).1
  · exact fun _ => behindPocket (by omega)
  · exact fun _ m => (jetEnds (n:=1) m).2
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem permanentSeals (k : ℕ) (kp : 2≤k) (covered : rearCensus (2*2^k)) (n : ℕ) :
    let D : ℕ := 2*2^k
    sealsAt D (run (outer D) (2*D+3+n)).edges := by
  let D : ℕ := 2*2^k
  let t := 2*D+2
  change sealsAt D (run (outer D) (t+1+n)).edges
  intro a b wall
  have safe : VBack.seals⊆oldCross := by decide
  have first := (firstTick k kp covered).1
  have added : mkEdge a b∈(run (localRoom D) (t+1)).edges := by
    change (run (localRoom D) (t+1)).edges=(run (localRoom D) t).edges∪oldCross at first
    rw [first]; exact 𝒪                      _ (safe wall)
  have real := (edgeIff D (t+1) _).mp added
  rw [Inversion.onMk] at real
  exact currentSubset (outer D) (t+1) n real

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
namespace VDiamondReplayFacts
end VDiamondReplayFacts
open VDiamondReplayFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal Forward Backward

theorem outsideParent (k n : ℕ) (size : 2≤2^k) {q p : Point} :
    let D : ℕ := 2^k
    let H := 2*D
    (q,p)∈(run (outer D) (H+2+n+1)).live → ¬ahead D q →
    ∃ u, (p,u)∈(run (outer D) (H+2+n)).live ∧ ¬ahead D p := by
  let D : ℕ := 2^k
  let H := 2*D
  let t := H+2+n
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  have sym:=standardSym H (vRearSym H)
  change (q,p)∈(run (outer D) (t+1)).live → ¬ahead D q → _
  intro m out
  have lower {q p : Point} (hot : (q,p)∈(run (outer D) (t+1)).live) (below : q.2<(H:ℤ)) (outside : ¬ahead D q) :
      ∃ u, (p,u)∈(run (outer D) t).live ∧ ¬ahead D p := by
    obtain ⟨u,h,_,_,back⟩ := previousOutside k n size true hot below outside
    exact ⟨u,h,back⟩
  by_cases low : q.2<(H:ℤ)
  · exact lower m low out
  · have off:=noAxis sym (by simp [NoAxis,standard]) (fun i => (jetFacts H i).1) (t+1) q p m
    have r:=(runSym sym (t+1)).2 q p |>.mpr m
    have oq : ¬ahead D (point H q) := by rw [castH,flipAhead]; exact out
    obtain ⟨u,h,op⟩ := lower r (by dsimp [point]; omega) oq
    have real := (runSym sym t).2 (point H p) u |>.mpr h
    rw [point2] at real
    rw [castH,flipAhead] at op
    exact ⟨point H u,real,op⟩

private theorem VDiamondReplayFacts.seedsIn {D : ℤ} (size : 8≤D) {p u : Point} (m : (p,u)∈diamondSeeds) : VBack.pocket D p := by
  have base : ∀ z∈diamondSeeds,VBack.pocket 8 z.1 := by
    unfold diamondSeeds; simp [VBack.pocket,VBack.near,VBack.far]
  exact pocketMono size _ (base (p,u) m)

theorem behindLives (k : ℕ) (kp : 2≤k) (covered : rearCensus (2*2^k)) (n : ℕ) {p u : Point} :
    let D : ℕ := 2*2^k
    (p,u)∈(run (localRoom D) (2*D+4+n)).live → behind D p → VBack.pocket D p := by
  let D : ℕ := 2*2^k
  let H := 2*D
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  have eq : 2^(k+1)=D := by simp [D,pow_succ,𝓒           ]
  change (p,u)∈(run (localRoom D) (H+4+n)).live → behind D p → VBack.pocket D p
  intro hot out
  induction n generalizing p u with
  | zero =>
    exact seedsIn (by exact_mod_cast size) (((resetData k kp covered).tips out).mp hot)
  | succ n ih =>
    have real := (recordIff D (H+4+(n+1)) p u).mp hot
    have poss:=outsideParent (k+1) (2+n) (by omega : 2≤2^(k+1)) (q:=localPoint D p) (p:=localPoint D u)
    dsimp only at poss
    rw [eq] at poss
    have c : 2*D+2+(2+n)=H+4+n := by dsimp [H]; omega
    rw [c] at poss
    obtain ⟨w,prev,behindU⟩:=poss real out
    have old : (u,localPoint D w)∈(run (localRoom D) (H+4+n)).live := by rw [recordIff,local2]; exact prev
    have interior:=ih old behindU
    have inside : chamber D (localPoint D u) :=
      (chamberIff D (localPoint D u)).mpr (by rwa [local2])
    have sealClock : 2*D+3+(1+n)=H+4+n := by dsimp [H]; omega
    have seals := permanentSeals k kp covered (1+n)
    change sealsAt D (run (outer D) (2*D+3+(1+n))).edges at seals
    rw [sealClock] at seals
    have keep:=retains k kp (2+n) (p:=localPoint D u) (q:=localPoint D p)
    change sealsAt D (run (outer D) (2*D+2+(2+n))).edges →
      (localPoint D p,localPoint D u)∈(run (outer D) (2*D+2+(2+n)+1)).live →
      chamber D (localPoint D u) → chamber D (localPoint D p) at keep
    simp only [c] at keep
    have current : H+4+(n+1)=H+4+n+1 := by omega
    rw [current] at real
    have result := (chamberIff D (localPoint D p)).mp (keep seals real inside)
    rwa [local2] at result

theorem localDiamond {D : ℤ} (size : 8≤D) (n : ℕ) {p u : Point} (tip : (p,u)∈(run (diamond D) n).live) : VBack.pocket D p := by
  cases n with
  | zero => exact seedsIn size tip
  | succ n =>
    have h:=diamondRecords tip
    dsimp [VBack.pocket,VBack.near,VBack.far]; simp only [abs_eq_max_neg]; omega

theorem initialFit {D : ℕ} (size : 8≤D) (facts : SecondFacts D (behind D) (run (localRoom D) (2*D+4))) :
    DiagonalReplay.Fits (VBack.pocket D) (localRoom D) (diamond D) (run (localRoom D) (2*D+4)) (run (diamond D) 0) := by
  constructor
  · intro e diag see; exact facts.diagonals diag see
  · intro p inside
    change (true=true ∧ p∉vertices (run _ _).edges) ↔ ((diamond D).allowed p=true ∧ p∉vertices oldCross)
    rw [facts.visited inside]
    have bounds : -4<p.1+p.2 ∧ p.1+p.2<(D:ℤ)-2 ∧ -4<p.1-p.2 ∧ p.1-p.2<(D:ℤ)-2 := by
      dsimp [VBack.pocket,VBack.near,VBack.far] at inside; simp only [abs_eq_max_neg] at inside; omega
    have quiet (h : p∉oldSites) : p∉vertices oldCross := by
      rw [smallFacts.2.2.2.1]
      have exc : p∉initialTips.image Prod.fst := by
        have all : ∀ q∈initialTips.image Prod.fst,VBack.near q= -4 := by decide
        exact fun m => (ne_of_gt inside.1) (all _ m)
      have sub : firstNew⊆oldSites := by decide
      simp [exc]; exact fun m => h (sub m)
    simp [diamond,allowedDiamond,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2]; exact quiet
  · intro p u inside; exact facts.tips (behindPocket (by omega) inside)

theorem replay (k : ℕ) (kp : 2≤k) (covered : rearCensus (2*2^k)) (n : ℕ) :
    let D : ℕ := 2*2^k
    DiagonalReplay.Fits (VBack.pocket D) (localRoom D) (diamond D)
      (run (localRoom D) (2*D+4+n)) (run (diamond D) n) := by
  let D : ℕ := 2*2^k
  let s := localRoom D
  let T := 2*D+4
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  change DiagonalReplay.Fits (VBack.pocket D) s (diamond D) (run s (T+n)) (run (diamond D) n)
  induction n with
  | zero => exact initialFit size (resetData k kp covered)
  | succ n ih =>
    apply DiagonalReplay.step ih
    · intro e watch
      change e∈(localRoom D).jetsAt (T+n+1) ↔ e∈(∅:Finset Edge)
      have c : T+n+1=2*D+2+(n+2)+1 := by dsimp [T]; omega
      rw [c]; simp only [𝒴                  ,iff_false]; exact fun j => jetOff (by omega) j watch
    · exact fun _ _ => rfl
    · intro p u hot e b w
      exact behindLives k kp covered n hot (sourceBehind (by omega) hot b w)
    · intro p u hot _ _ _
      exact localDiamond (by exact_mod_cast size) n hot

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 ToothpickGrowth.DiamondPortal Forward

/-- The all-width V-room induction step uses its midpoint census, the
smaller forward V-room, and the isolated two-seed diamond's lifetime. -/
theorem closes (k : ℕ) (kp : 2≤k) (covered : rearCensus (2*2^k)) :
    let D : ℕ := 2*2^k
    (run (standard D (vRear D)) (2*D)).live=∅ →
    (run (diamond D) (2*D-4)).live=∅ →
    (run (outer D) (4*D)).live=∅ := by
  let D : ℕ := 2*2^k
  have d : 4≤(2:ℕ)^k := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 8≤D := by dsimp [D]; omega
  have eq : 2^(k+1)=D := by simp [D,pow_succ,𝓒           ]
  change (run (standard D (vRear D)) (2*D)).live=∅ → (run (diamond D) (2*D-4)).live=∅ → _
  intro smaller diamondDone
  apply 𝓁.mpr                                
  rintro ⟨p,u⟩ actual
  by_cases aheadP : ahead D p
  · have cut := forwardExtinct (k+1) (by omega) true (p:=p) (u:=u)
    rw [eq] at cut
    exact cut smaller aheadP actual
  · let P := localPoint D p
    let U := localPoint D u
    have clock : 2*D+4+(2*D-4)=4*D := by omega
    have localHot : (P,U)∈(run (localRoom D) (2*D+4+(2*D-4))).live := by
      rw [clock,recordIff]; simpa [P,U,local2] using actual
    have behindP : behind D P := by unfold behind P; rwa [local2]
    have inside := behindLives k kp covered (2*D-4) localHot behindP
    have copy := (replay k kp covered (2*D-4)).tips (u:=U) inside |>.mp localHot
    rw [diamondDone] at copy; exact 𝒴                   _ copy

end ToothpickGrowth.Room.Frozen.Horizontal.VDiamond
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary Staircase ToothpickGrowth.DiamondPortal
def northwestHull (D : ℕ) : Prop := ∀ p u, (p,u)∈(run (VDiamond.outer D) (2*D+2)).live →
  p.2<2*(D:ℤ) → 3<score true p → onHull (2*D-2) (p.2-2,p.1-4)
theorem physicalNorthwest (D : ℕ) (size : 2≤D)
    (loose : ∀ z v, (z,v)∈(run (diamond (looseCap (2*D))) (2*D-2)).live → onHull (2*D-2) z) :
    northwestHull D := by
  intro p u hot below west
  let H:=2*D
  let j:=H-2
  have atT : 4+j=2*D+2 := by dsimp [j,H]; omega
  have y : p.2<(H:ℤ) := by dsimp [H]; omega
  have single : (p,u)∈(run (realStream H true) (4+j)).live := by
    rw [atT]; exact (ordinaryLower (vRearSym H) (by dsimp [H]; omega) y).mp hot
  exact loose _ _ (Northwest.northwestRecord H j (by dsimp [H]; omega) (by dsimp [j,H]; omega) y west single)

end ToothpickGrowth.Room.Frozen.Horizontal
end

section
namespace ToothpickGrowth.Room.Frozen
def axialV (H : ℕ) : Script where
  walls := vRear H ∪ axialRoofs H
  jetsAt t := unoriented (axialJets H t)
end ToothpickGrowth.Room.Frozen
end

section

namespace ToothpickGrowth.Room.Frozen.CapIndex
open OMA.S_oeis_a194433

/-- Finite-domain codes used only to index previously occupied vertices and
edges. Out-of-domain queries fail, and every insertion is checked. -/
structure Code (α : Type) where
  valid : α → Bool
  index : α → ℕ
  injective : ∀ x y, valid x=true → valid y=true → index x=index y → x=y

def Code.lookup {α} (c : Code α) (bits : ℕ) (p : α) : Bool :=
  c.valid p && bits.testBit (c.index p)

def Code.pack {α} (c : Code α) : List α → ℕ
  | [] => 0
  | a::r => (1 <<< c.index a) ||| c.pack r

def Fits {α} (c : Code α) (s : Finset α) (b : ℕ) := ∀ p, p∈s ↔ c.lookup b p=true

theorem packRep {α} [DecidableEq α] (c : Code α) (l : List α) (valid : l.all c.valid=true) :
    Fits c l.toFinset (c.pack l) := by
  induction l with
  | nil => intro p; simp [Code.pack,Code.lookup]
  | cons x xs ih =>
    simp only [𝓷            ,𝒶               ] at valid
    obtain ⟨xok,rest⟩:=valid
    intro p
    have step:=ih rest p
    simp only [𝓱                 ,𝒩                ,Code.pack,Code.lookup,𝓙             ,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,𝒶               ,
      𝓌              ] at step ⊢
    constructor
    · rintro (rfl|prior)
      · exact ⟨xok,Or.inl rfl⟩
      · obtain ⟨v,h⟩:=step.mp prior; exact ⟨v,Or.inr h⟩
    · rintro ⟨pv,eq|yes⟩
      · left; exact c.injective _ _ pv xok eq.symm
      · right; exact step.mpr ⟨pv,yes⟩

theorem addRep {α} [DecidableEq α] {c : Code α} {s q : Finset α} {b mask : ℕ}
    (old : Fits c s b) (new : Fits c q mask) : Fits c (s∪q) (b ||| mask) := by
  intro p; rw [𝒦               ,old p,new p]; simp only [Code.lookup,𝓙             ,𝒶               ,𝓌              ]; tauto

def pointOK (p : Point) : Bool := decide (-40≤p.1 ∧ p.1<88 ∧ -2≤p.2 ∧ p.2<98)
def pointIndex (p : Point) : ℕ := (p.1+40).toNat+128*(p.2+2).toNat

def pt : Code Point where
  valid := pointOK
  index := pointIndex
  injective := by
    intro p q a b equal
    simp only [pointOK,decide_eq_true_eq] at a b
    dsimp [pointIndex] at equal
    apply Prod.ext <;> omega

def edgeOK (e : Edge) : Bool :=
  pointOK e.1 && pointOK e.2 && decide
    ((e.2.1=e.1.1 ∧ e.2.2=e.1.2+1) ∨
     (e.2.1=e.1.1+1 ∧ e.1.2-1≤e.2.2 ∧ e.2.2≤e.1.2+1))

def edgeIndex (e : Edge) : ℕ := 4*pointIndex e.1+
  (if e.2.1=e.1.1 then 0 else (e.2.2-e.1.2+2).toNat)

def ed : Code Edge where
  valid := edgeOK
  index := edgeIndex
  injective := by
    intro p q pOK qOK same
    simp only [edgeOK,𝒶               ,decide_eq_true_eq] at pOK qOK
    dsimp [edgeIndex] at same
    split at same <;> split at same
    all_goals
      have first : p.1=q.1 := pt.injective _ _ pOK.1.1 qOK.1.1 (by change pointIndex p.1=pointIndex q.1; omega)
      have xx:=congrArg Prod.fst first
      have yy:=congrArg Prod.snd first
      apply Prod.ext first; apply Prod.ext <;> omega

def ends (es : List Edge) := es.flatMap fun e=>[e.1,e.2]

theorem endsSet (es : List Edge) : (ends es).toFinset=vertices es.toFinset := by
  ext p; simp [ends,vertices]

structure At (z : State) (walls sites : ℕ) (tips : Finset (Point×Point)) : Prop where
  edges : Fits ed z.edges walls
  seen : Fits pt (vertices z.edges) sites
  live : z.live=tips

theorem start (s : Script) (w : List Edge) (a b : ℕ) (shape : s.walls=w.toFinset)
    (ok : w.all ed.valid=true) (pts : (ends w).all pt.valid=true)
    (a0 : ed.pack w=a) (b0 : pt.pack (ends w)=b) : At (run s 0) a b s.seeds := by
  refine ⟨?_,?_,rfl⟩
  · change Fits ed s.walls a; rw [shape,←a0]; exact packRep ed _ ok
  · change Fits pt (vertices s.walls) b; rw [shape,←endsSet,←b0]; exact packRep pt _ pts

def fastAdd (b : ℕ) (tips : Finset (Point×Point)) (jets : Finset Edge) : Finset Edge :=
  let raw := tips.biUnion (fun v=>branches v.1 v.2) ∪ jets
  let good := raw.filter fun e=>ed.lookup b e=false ∧ ¬(isDiag e=true ∧ ed.lookup b (oppDiag e)=true)
  good.filter fun e=>¬(isDiag e=true ∧ oppDiag e∈good)

theorem addExact {s : Script} {z : State} {a b n live} (fits : At z a b live)
    (noCuts : ∀ e, s.allowsEdge e=true) : accepted s n z=fastAdd a live (s.jetsAt n) := by
  have source : offers s n z=live.biUnion (fun v=>branches v.1 v.2)∪s.jetsAt n := by simp [offers,fits.live]
  have eq : free s n z=(live.biUnion (fun v=>branches v.1 v.2)∪s.jetsAt n).filter
      (fun e=>ed.lookup a e=false ∧ ¬(isDiag e=true ∧ ed.lookup a (oppDiag e)=true)) := by
    unfold free; rw [source]; ext e; simp [noCuts,fits.edges e,fits.edges (oppDiag e)]
  unfold accepted fastAdd; rw [eq]

/-- Canonical directed wall list before forgetting order. -/
def rearLines (h : ℕ) (v : Bool) : List Edge :=
  (𝓎          h).flatMap fun (j : ℕ)=>
    let y:ℤ:=j
    if v then
      let p : Point:=(1-y,y)
      let q : Point:=(1-y,y+1)
      let r : Point:=(-y,y+1)
      let f : Point→Point := fun u=>(u.1,2*(h:ℤ)-u.2)
      if j+1<h then [mkEdge p q,mkEdge q r,mkEdge (f p) (f q),mkEdge (f q) (f r)]
      else [mkEdge p q,mkEdge (f p) (f q)]
    else [mkEdge (0,2*y+1) (1,2*y),mkEdge (0,2*y+1) (1,2*y+1+1)]

def roofLines (h : ℕ) : List Edge :=
  (𝓎          (2*h)).flatMap fun i=>
    [mkEdge (sideLip h false i) (sideLip h false (i+1)),
     mkEdge (sideLip h true i) (sideLip h true (i+1))]

def lines (h : ℕ) (v : Bool) := rearLines h v ++ roofLines h

theorem linesEq (h : ℕ) (v : Bool) :
    (lines h v).toFinset=(if v then vRear h else axialRear h)∪axialRoofs h := by
  have rear : (rearLines h v).toFinset=(if v then vRear h else axialRear h) := by
    cases v with
    | false =>
      ext e; simp [rearLines,axialRear]
    | true =>
      ext e; simp only [rearLines,𝓸           ,if_true,𝒬                ,𝓔               ,𝓳             ,vRear,𝒜                 ,𝒯               ]
      constructor <;> rintro ⟨i,small,cases⟩ <;> refine ⟨i,small,?_⟩ <;> by_cases v : i+1<h <;> simpa only [v,if_true,if_false,𝓚            ,𝓓               ,or_false,𝒩                ,𝒢                   ] using cases
  have roof : (roofLines h).toFinset=axialRoofs h := by ext e; simp [roofLines,axialRoofs]
  simpa only [lines,𝓲                   ,roof,rear]

open OMA.R_oeis_a194433_R1

def jetsList (h : ℕ) (P : Point→Bool) (n : ℕ) : List Edge :=
  if 4≤n ∧ n≤2*h ∧ n%2=0 then
    let y : ℤ := (n:ℤ)/2-1
    let x : ℤ := (n:ℤ)-1
    let pairs : List Edge := [((x,y),(x,y+1)),((x,2*(h:ℤ)-y),(x,2*(h:ℤ)-y-1))]
    (pairs.filter (fun a=>P a.1)).map (fun a=>mkEdge a.1 a.2)
  else []

theorem jetsExact (h : ℕ) (P : Point→Bool) (n : ℕ) :
    (jetsList h P n).toFinset=(withCuts (∅ : Finset Edge) (axialJets h) P).jetsAt n := by
  ext e; unfold jetsList; change _ ↔ e∈unoriented ((axialJets h n).filter _)
  unfold axialJets; split <;> simp [unoriented]

def proposals (tips jets : List Edge) := (tips.flatMap fun v=>
  (branchDirs (v.1.1-v.2.1,v.1.2-v.2.2)).map (fun b=>mkEdge v.1 (v.1.1+b.1,v.1.2+b.2))) ++ jets

theorem rawExact (tips jets : List Edge) :
    (proposals tips jets).toFinset=tips.toFinset.biUnion (fun v=>branches v.1 v.2)∪jets.toFinset := by
  ext e; simp [proposals,branches]

def entries (walls : ℕ) (raw : List Edge) := raw.filter fun e=>
  !ed.lookup walls e && !(isDiag e && ed.lookup walls (oppDiag e))

def incoming (fs : List Edge) :=
  let f:=ed.pack fs
  (fs.filter fun e=> !(isDiag e && ed.lookup f (oppDiag e))).eraseDups

theorem addListExact (w : ℕ) (tips jets : List Edge)
    (bounded : (entries w (proposals tips jets)).all ed.valid=true) :
    (incoming (entries w (proposals tips jets))).toFinset=fastAdd w tips.toFinset jets.toFinset := by
  let raw:=proposals tips jets
  let fs:=entries w raw
  change fs.all ed.valid=true at bounded
  have filters : fs.toFinset=(tips.toFinset.biUnion (fun v=>branches v.1 v.2)∪jets.toFinset).filter
      (fun e=>ed.lookup w e=false ∧ ¬(isDiag e=true ∧ ed.lookup w (oppDiag e)=true)) := by
    ext e; rw [←rawExact]; cases v : isDiag e <;> simp [fs,raw,entries,v]
  have bits:=packRep ed fs bounded
  dsimp only [fastAdd]; rw [←filters]
  change (incoming fs).toFinset=_
  ext e; have other:=bits (oppDiag e)
  cases test : isDiag e <;> simp [incoming,test] at other ⊢
  intro _; rw [other]; cases ed.lookup (ed.pack fs) (oppDiag e) <;> decide

def directed (batch : List Edge) : List Edge := batch.flatMap fun e=>[e,(e.2,e.1)]

theorem hasNeighbor {batch : List Edge} {p u : Point} :
    (p,u)∈directed batch ↔ u∈neighbors batch.toFinset p := by
  rw [neighbor_iff]
  simp only [directed,𝓔               ,𝓚            ,𝓓               ,or_false,𝒬                ]
  constructor
  · rintro ⟨e,mem,eq|eq⟩ <;> refine ⟨e,mem,?_⟩
    · left; exact ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
    · right; exact ⟨(congrArg Prod.snd eq).symm,(congrArg Prod.fst eq).symm⟩
  · rintro ⟨e,mem,⟨x,y⟩|⟨x,y⟩⟩ <;> refine ⟨e,mem,?_⟩
    · left; exact Prod.ext x.symm y.symm
    · right; exact Prod.ext y.symm x.symm

def liveList (b : ℕ) (P : Point→Bool) (batch : List Edge) : List Edge :=
  let ways:=directed batch
  ways.filter fun z=> !pt.lookup b z.1 && P z.1 &&
    ways.all (fun v=>(v.1!=z.1) || v.2==z.2)

theorem liveListExact {s : Script} {z : State} {a b live} (matchOld : At z a b live) (batch : List Edge) :
    (liveList b s.allowed batch).toFinset=arrivals s z.edges batch.toFinset := by
  ext ⟨p,u⟩; rw [memArrivals]
  simp only [liveList,𝒬                ,𝓴              ,𝒶               ,𝓹                ,𝓶               ,
    𝓌              ,bne_iff_ne,beq_iff_eq,hasNeighbor,matchOld.seen p,𝓺               ]
  constructor
  · rintro ⟨near,⟨fresh,permit⟩,unique⟩
    refine ⟨fresh,permit,𝒻.mpr                  ⟨u,?_⟩,near⟩
    ext q; rw [𝒢                   ]
    constructor
    · intro hq; exact (unique (p,q) (hasNeighbor.mpr hq)).resolve_left (fun x=>x rfl)
    · rintro rfl; exact near
  · rintro ⟨fresh,permit,one,near⟩
    refine ⟨near,⟨fresh,permit⟩,?_⟩
    intro ⟨q,v⟩ here
    by_cases x : q=p
    · subst q; right
      obtain ⟨w,e⟩:=𝒻.mp                  one
      have nv:=hasNeighbor.mp here; rw [e,𝒢                   ] at near nv; exact nv.trans near.symm
    · exact Or.inl x

structure ListState where
  walls : ℕ
  sites : ℕ
  live : List Edge
  ok : Bool

def sourceClock (wall : List Edge) (jet : ℕ → List Edge) (allow : Point → Bool) :
    ℕ → ListState
  | 0 => ⟨ed.pack wall,pt.pack (ends wall),[],wall.all ed.valid && (ends wall).all pt.valid⟩
  | n+1 =>
    let z:=sourceClock wall jet allow n
    let fs:=entries z.walls (proposals z.live (jet (n+1)))
    let add:=incoming fs
    ⟨z.walls ||| ed.pack add,z.sites ||| pt.pack (ends add),liveList z.sites allow add,
      z.ok && fs.all ed.valid && add.all ed.valid && (ends add).all pt.valid⟩

set_option maxHeartbeats 3000000 in
theorem sourceCorrect (s : Script) (wall : List Edge) (jet : ℕ → List Edge)
    (walls : wall.toFinset=s.walls) (jets : ∀n,(jet n).toFinset=s.jetsAt n)
    (empty : s.seeds=∅) (noCuts : ∀e,s.allowsEdge e=true) (n : ℕ)
    (ok : (sourceClock wall jet s.allowed n).ok=true) :
    let z:=sourceClock wall jet s.allowed n
    At (run s n) z.walls z.sites z.live.toFinset := by
  induction n with
  | zero =>
    change (wall.all ed.valid && (ends wall).all pt.valid)=true at ok
    obtain ⟨eo,po⟩:=𝓻.mp                    ok
    have prior:=start s wall _ _ walls.symm eo po rfl rfl
    exact ⟨prior.edges,prior.seen,empty⟩
  | succ n ih =>
    let old:=sourceClock wall jet s.allowed n
    let fs:=entries old.walls (proposals old.live (jet (n+1)))
    let batch:=incoming fs
    change (((old.ok && fs.all ed.valid) && batch.all ed.valid) && (ends batch).all pt.valid)=true at ok
    simp only [𝒶               ] at ok
    have prior:=ih ok.1.1.1
    have actual : accepted s (n+1) (run s n)=batch.toFinset := by
      rw [addExact prior noCuts,←jets]; exact (addListExact _ _ _ ok.1.1.2).symm
    change At (advance s (n+1) (run s n)) _ _ _
    constructor
    · change Fits ed (_∪accepted _ _ _) _
      rw [actual]; exact addRep prior.edges (packRep ed batch ok.1.2)
    · change Fits pt (vertices (_∪accepted _ _ _)) _
      have vu {x y : Finset Edge} : vertices (x∪y)=vertices x∪vertices y := by
        ext p; simp [vertices]; aesop
      rw [actual,vu,←endsSet]; exact addRep prior.seen (packRep pt _ ok.2)
    · change arrivals _ _ (accepted _ _ _)=(liveList old.sites s.allowed batch).toFinset
      rw [actual]; exact (liveListExact prior batch).symm

def sourceTest (wall : List Edge) (jet : ℕ → List Edge) (allow : Point → Bool) (n : ℕ) :=
  let z:=sourceClock wall jet allow n
  z.ok && z.live.isEmpty

theorem sourceChecked (s : Script) (wall : List Edge) (jet : ℕ → List Edge)
    (walls : wall.toFinset=s.walls) (jets : ∀n,(jet n).toFinset=s.jetsAt n)
    (empty : s.seeds=∅) (noCuts : ∀e,s.allowsEdge e=true) (n : ℕ)
    (ok : sourceTest wall jet s.allowed n=true) : (run s n).live=∅ := by
  simp only [sourceTest,𝒶               ] at ok
  rw [(sourceCorrect s wall jet walls jets empty noCuts n ok.1).live,𝓵.mp                ok.2]; rfl

def obWallList (h : ℕ) : List Edge :=
  ((𝓎          h).flatMap fun i=>
    let q : Point:=(i,(h:ℤ)-1-i)
    [mkEdge q (q.1+1,q.2),mkEdge q (q.1,q.2+1)]) ++
  ((𝓎          (2*h)).flatMap fun i=>
    let p:=obLip h i
    let q:=obLip h (i+1)
    [mkEdge p q,mkEdge p.swap q.swap])

def obJetList (h n : ℕ) : List Edge :=
  if 3≤n ∧ n≤2*h ∧ n%2=1 then
    let p:=obLip h (n-1)
    let q:Point:=(p.1+1,p.2-1)
    [mkEdge p q,mkEdge p.swap q.swap]
  else []

theorem obOrd {h n : ℕ}
    (ok : sourceTest (obWallList h) (obJetList h) (fun _=>true) n=true) :
    (run (oblique h) n).live=∅ := by
  apply sourceChecked (oblique h) (obWallList h) (obJetList h) _ _ rfl (fun _=>rfl) n ok
  · ext e; simp [obWallList,oblique,obRear,obRoofs]
  · intro t; ext e; unfold obJetList; change _ ↔ e∈unoriented (obJets h t)
    unfold obJets; split <;> simp [unoriented]

theorem axOrd {h n : ℕ} {v : Bool}
    (ok : sourceTest (lines h v) (jetsList h (fun _=>true)) (fun _=>true) n=true) :
    (run (if v then axialV h else axial h) n).live=∅ := by
  cases v <;> apply sourceChecked _ _ _ (linesEq _ _) _ rfl (fun _=>rfl) n ok <;>
    intro t <;> simpa [withCuts,axial,axialV] using jetsExact h (fun _=>true) t


set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem ordinaryTwo : (run (axial 2) 4).live=∅ ∧ (run (axialV 2) 4).live=∅ ∧ (run (oblique 2) 4).live=∅ :=
  ⟨axOrd (h:=2) (n:=4) (v:=false) (by decide +kernel), axOrd (h:=2) (n:=4) (v:=true) (by decide +kernel), obOrd (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem ordinaryFour : (run (axial 4) 8).live=∅ ∧ (run (axialV 4) 8).live=∅ ∧ (run (oblique 4) 8).live=∅ :=
  ⟨axOrd (h:=4) (n:=8) (v:=false) (by decide +kernel), axOrd (h:=4) (n:=8) (v:=true) (by decide +kernel), obOrd (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem ordinaryEight : (run (axial 8) 16).live=∅ ∧ (run (axialV 8) 16).live=∅ ∧ (run (oblique 8) 16).live=∅ :=
  ⟨axOrd (h:=8) (n:=16) (v:=false) (by decide +kernel), axOrd (h:=8) (n:=16) (v:=true) (by decide +kernel), obOrd (by decide +kernel)⟩

end ToothpickGrowth.Room.Frozen.CapIndex
end

section
namespace ToothpickGrowth.Room.Frozen

theorem baseTwo : (run (axial 2) 4).live=∅ ∧ (run (axialV 2) 4).live=∅ ∧
    (run (oblique 2) 4).live=∅ := CapIndex.ordinaryTwo

theorem baseFour : (run (axial 4) 8).live=∅ ∧ (run (axialV 4) 8).live=∅ ∧
    (run (oblique 4) 8).live=∅ := CapIndex.ordinaryFour

theorem baseEight : (run (axial 8) 16).live=∅ ∧ (run (axialV 8) 16).live=∅ ∧
    (run (oblique 8) 16).live=∅ := CapIndex.ordinaryEight

theorem smallExponent {h : ℕ} (pos : 1≤h) (bound : h≤3) :
    (run (axial (2^h)) (2*2^h)).live=∅ ∧ (run (axialV (2^h)) (2*2^h)).live=∅ ∧
    (run (oblique (2^h)) (2*2^h)).live=∅ := by
  interval_cases h
  · exact baseTwo
  · exact baseFour
  · exact baseEight

end ToothpickGrowth.Room.Frozen
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary
abbrev full (H : ℕ) (vee : Bool) := standard H (Hull.rear H vee)
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber

def anchor (H D : ℕ) : Point := (2*((H:ℤ)-D),(H:ℤ)-D)

theorem wallEnd {D : ℕ} {e : Edge} (w : e∈(full D true).walls) :
    -(D:ℤ)≤e.1.1 ∧ 0≤e.1.2 ∧ e.1.2≤2*(D:ℤ) := by
  let good (p : Point) := -(D:ℤ)≤p.1 ∧ 0≤p.2 ∧ p.2≤2*(D:ℤ)
  have both {p q : Point} (a : good p) (b : good q) : good (mkEdge p q).1 := by
    rcases mk_cases p q with h|h <;> rw [h] <;> assumption
  change good e.1
  rcases 𝒦.mp                w with back|roof
  · obtain ⟨i,idx,mem⟩:=𝒜.mp                  back
    have lt:=𝒯.mp                idx
    dsimp only at mem
    split at mem <;> simp only [𝒩                ,𝒢                   ] at mem
    · rcases mem with rfl|rfl|rfl|rfl <;> apply both <;> dsimp [good] <;> omega
    · rcases mem with rfl|rfl <;> apply both <;> dsimp [good] <;> omega
  · obtain ⟨i,idx,mem⟩:=𝒜.mp                  roof
    have lt:=𝒯.mp                idx
    simp only [𝒩                ,𝒢                   ] at mem
    rcases mem with rfl|rfl <;> apply both <;> dsimp [good,sideLip] <;> omega

theorem firstWall {k : ℕ} (size : 2≤(2:ℕ)^k) (vee : Bool) {e : Edge}
    (w : e∈(full (2^k) true).walls) :
    Shift.edge (offset (2^k)) e∈(run (full (2*2^k) vee) (2*2^k+2)).edges := by
  let D:ℕ:=2^k
  rcases 𝒦.mp                w with back|roof
  · have h:=backInstalled k size (rearMirror (2*D) vee) (rearLeft (2*D) vee) back
    have eq : Shift.edge (offset D) e=mkEdge (place D e.1) (place D e.2) := by
      calc Shift.edge (offset D) e = Shift.edge (offset D) (mkEdge e.1 e.2) := congrArg _ (vCanonical back).symm
           _ = _ := Shift.edgeMk _ _ _
    rw [show Shift.edge (offset (2^k)) e=mkEdge (place D e.1) (place D e.2) from eq];exact h
  · exact wallsRemain (full (2*D) vee) _ (𝒪                      _ (roofShift D (𝒲                       _ roof)))

theorem nextAnchor (Q D : ℕ) (e : Edge) :
    Shift.edge (anchor (2*Q) D) e=Shift.edge (offset Q) (Shift.edge (anchor Q D) e) := by
  apply Prod.ext <;> apply Prod.ext <;> dsimp [anchor,offset,Shift.edge,Shift.put] <;> omega

theorem nestedVisible {Q D : ℕ} (size : 2≤D) (space : 2*D≤Q) {e : Edge} (w : e∈(full D true).walls) :
    CornerReplay.visible (ahead Q) (Shift.edge (anchor (2*Q) D) e) := by
  apply Or.inl
  have b:=wallEnd w
  dsimp [ahead,anchor,Shift.edge,Shift.put];omega

/-- Each smaller forward V-wall is already physically present at its
own dyadic installation clock, however many earlier walls surround it. -/
theorem nestedWall (j k : ℕ) (pos : 2≤(2:ℕ)^j) (small : j<k) (v : Bool) {e : Edge}
    (w : e∈(full (2^j) true).walls) :
    Shift.edge (anchor (2^k) (2^j)) e∈(run (full (2^k) v) (2*(2^k-2^j)+2)).edges := by
  induction k generalizing v with
  | zero=>omega
  | succ k ih=>
    let Q:ℕ:=2^k
    let D:ℕ:=2^j
    have q : (2:ℕ)^(k+1)=2*Q := by dsimp [Q];rw [pow_succ];omega
    rw [q]
    by_cases first : j=k
    · subst k
      have eq : anchor (2*D) D=offset D := by apply Prod.ext <;> dsimp [anchor,offset] <;> omega
      have clock : 2*(2*D-D)+2=2*D+2 := by omega
      change Shift.edge (anchor (2*D) D) e∈(run (full (2*D) v) (2*(2*D-D)+2)).edges
      rw [eq,clock];exact firstWall pos v w
    · have earlier : j<k := by omega
      have span : 2*D≤Q := by
        have h:=𝒰                    (by decide : 0<(2:ℕ)) (show j+1≤k by omega)
        rw [pow_succ] at h;dsimp [D,Q];omega
      have up : 2≤(2:ℕ)^k := by change 2≤Q;omega
      have f:=reset k up v (2*(Q-D))
      have history:=f.past (nestedVisible pos span w)
      have eq : 2*Q+2+2*(Q-D)=2*(2*Q-D)+2 := by omega
      change (Shift.edge (anchor (2*Q) D) e∈(run (full (2*Q) v) (2*Q+2+2*(Q-D))).edges ↔
        Shift.edge (anchor (2*Q) D) e∈Shift.edges (offset Q) (run (full Q true) (2+2*(Q-D))).edges) at history
      rw [eq,nextAnchor,Shift.memEdges] at history
      rw [nextAnchor]
      apply history.mpr
      rw [Nat.add_comm 2]
      exact ih earlier true

end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section



namespace CutInterface
open OMA.S_oeis_a194433

def axialStep : Prop :=
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  let room (h:ℕ) (v:Bool) :=
    let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
    let links n (f:ℕ→Point) := (𝒷            n).biUnion fun i=>pair (f i) (f (i+1))
    let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
    let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
    run (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
      if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)
  let pulse (d:ℤ) := run (({-1,1}:Finset ℤ).biUnion fun i=>
    {mkEdge (-3,i) (-2,2*i),mkEdge (-3,i) (-2,0),mkEdge (-2,2*i) (-1,i)})
    {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
    (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
  ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
    (∀ j<k, let w:=2^j; 2≤w → ∀ p q, (p,q)∈(room w true 0).1 →
      let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(room d false (2*(d-w)+2)).1) ∧
    ((8≤d → (∀ p u, (p,u)∈(room (2*d) false (2*d+2)).2 → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1))) ∧
      (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
      (∀ p u, (p,u)∈(pulse (16*b+20) (2*d-2)).2 → p.1=2*b-2 ∨ p.1+p.2=3*b-2 ∨ p.1-p.2=3*b-2) ∧
      (pulse b (2*d-4)).2=∅ ∧ (room d true (2*d)).2=∅) → ∀ v, (room (2*d) v (4*d)).2=∅)

end CutInterface

namespace ToothpickGrowth.Room.Frozen.Horizontal.CutStep
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber Horizontal Staircase ToothpickGrowth.DiamondPortal

theorem censusFromThree (k : ℕ) (kp : 2≤k) (west : Straight.westCensus (2^k)) (shell : ShellAt (2*2^k-1))
    (left : northwestHull (2^k)) : VDiamond.rearCensus (2^k) := by
  let D:ℕ:=2^k
  let H:=2*D
  let j:=H-2
  have big : 4≤D := 𝒰                    (by decide : 0<(2:ℕ)) kp
  have size : 2≤H := by dsimp [H]; omega
  have clock : 4+j=2*D+2 := by dsimp [j,H]; omega
  have castH : (H:ℤ)=2*(D:ℤ) := by simp [H]
  intro p u hot low
  change (p,u)∈(run (VDiamond.outer D) (2*D+2)).live at hot
  change p.2<2*(D:ℤ) at low
  have single : (p,u)∈(run (VNorth.stream H) (4+j)).live := by
    rw [clock]; exact (ordinaryLower (vRearSym H) (by dsimp [H]; omega) (by omega)).mp hot
  have hull:=Hull.roofBound H true (by omega) (2*D+2) hot
  by_cases sw : 3<score true p
  · have h:=left p u hot low sw
    change onHull (2*D-2) (p.2-2,p.1-4) at h
    dsimp [onHull,Diamond.supportSum,score] at h sw
    change p.2-p.1=3*(D:ℤ)-4
    omega
  by_cases se : east p
  · have straightTip:=((rightComparison H j size (by dsimp [H,j]; omega)).tips (u:=u) se).mp single
    rw [clock] at straightTip
    have phys : (p,u)∈(run (axial H) (2*D+2)).live :=
      (ordinaryLower (rearSym H) (by dsimp [H]; omega) (by omega)).mpr straightTip
    have pos:=(west p u phys low).1
    change p=((D:ℤ)-1,2*(D:ℤ)-1) at pos
    rw [pos] at se; dsimp [east,score] at se; omega
  have rimDead (w : Bool) (h : 2≤ score w p) (hi : score w p≤3) : False := by
    have eq:=strip h hi
    have height : 2≤p.2 := by
      cases w <;> dsimp [score] at h hi <;> omega
    let i:=(p.2-2).toNat
    have iy : (i:ℤ)=p.2-2 := 𝒳                   (by omega)
    have atP : p=rim w i := by rwa [iy]
    have copy:=single; rw [atP] at copy
    have same:=(realRimOnly H j i true w (by simp) size (by dsimp [j,H]; omega) copy).1
    dsimp [j,H] at same; omega
  have middleP : middle H p := by
    refine ⟨?_,?_,by omega⟩
    · by_contra! g; exact rimDead false g (le_of_not_gt se)
    · by_contra! g; exact rimDead true g (le_of_not_gt sw)
  have real:=(northComparison H j size (by dsimp [j,H]; omega)).tips (u:=u) middleP |>.mp single
  have native:=(nativeLive.mp ((nativeRecord false j p u).mp real)).1
  have s:=shell
  have whenN : 2*2^k-1=1+j := by change 2*D-1=1+j; dsimp [j,H]; omega
  rw [whenN] at s
  have square:=s (original false p) (mem_freshLeaves.mp native).2.1 (mem_freshLeaves.mp native).2.2
  change |p.2-1|=((1+j:ℕ):ℤ) ∨ |p.1-3|=((1+j:ℕ):ℤ) at square
  have whenZ : ((1+j:ℕ):ℤ)=2*(D:ℤ)-1 := by dsimp [j,H]; omega
  rw [whenZ] at square
  simp only [abs_eq_max_neg] at square
  dsimp [middle,score] at middleP
  omega


/-- The A/V terminal conclusions need just this one native shell, the two
physical diamond observations, the smaller V endpoint and the axial census. -/
theorem closesFromPhysical (k : ℕ)
    (conditions : let d : ℕ := 2^k; 8≤d →
      Straight.westCensus d ∧ ShellAt (2*d-1) ∧
      (∀ p u,(p,u)∈(run (diamond (looseCap (2*d))) (2*d-2)).live →
        onHull (2*d-2) p) ∧
      (run (diamond d) (2*d-4)).live=∅ ∧ (run (standard d (vRear d)) (2*d)).live=∅) :
    let d : ℕ := 2^k
    (run (axial (2*d)) (4*d)).live=∅ ∧ (run (standard (2*d) (vRear (2*d))) (4*d)).live=∅ := by
  let d : ℕ := 2^k
  have next : (2:ℕ)^(k+1)=2*d := pow_succ' ..
  have twice : 2*(2*d)=4*d := by omega
  by_cases small : k≤2
  · have b:=smallExponent (show 1≤k+1 by omega) (show k+1≤3 by omega)
    rw [next,twice] at b
    exact ⟨b.1,b.2.1⟩
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have dBig : 8≤d := 𝒰                    (by decide : 0<(2:ℕ)) (by omega : 3≤j+1)
  obtain ⟨west,shell,loose,closed,v⟩:=conditions dBig
  constructor
  · exact Straight.closes (j+1) (by omega) west v
  · have h:=VDiamond.closes j (by omega)
    have h2 : 2*2^j=d := (pow_succ' ..).symm
    rw [h2] at h
    exact h (censusFromThree (j+1) (by omega) west shell (physicalNorthwest d (by omega) loose)) v closed

end ToothpickGrowth.Room.Frozen.Horizontal.CutStep

namespace CutInterface.AxialCharts
namespace AxialWitnessCoreFacts
end AxialWitnessCoreFacts
open AxialWitnessCoreFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.Horizontal
open ToothpickGrowth.DiamondPortal

def mirror (h : ℕ) (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
def pair (h : ℕ) (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (mirror h p) (mirror h q)}
def links (h n : ℕ) (f : ℕ → Point) : Finset Edge :=
  (𝒷            n).biUnion fun i=>pair h (f i) (f (i+1))
def roof (i : ℕ) : Point := (i+1,(i:ℤ)/2)
def zig (i : ℕ) : Point := (1-(i:ℤ)%2,i)
def vee (i : ℕ) : Point := (1-(i:ℤ)/2,((i:ℤ)+1)/2)
def rail (i : ℕ) := mkEdge (zig i) (zig (i+1))

private theorem AxialWitnessCoreFacts.zigMirror (h i : ℕ) (ok : i≤2*h) : mirror h (zig i)=zig (2*h-i) := by
  apply Prod.ext <;> dsimp [mirror,zig] <;> push_cast <;> omega

private theorem AxialWitnessCoreFacts.mirrorRail (h i : ℕ) (ok : i<2*h) :
    mkEdge (mirror h (zig i)) (mirror h (zig (i+1)))=rail (2*h-1-i) := by
  rw [zigMirror h i (by omega),zigMirror h (i+1) (by omega)]
  unfold rail
  rw [show 2*h-1-i+1=2*h-i by omega,show 2*h-(i+1)=2*h-1-i by omega]
  exact mk_swap _ _

private theorem AxialWitnessCoreFacts.zigFull (h : ℕ) : links h h zig=(𝒷            (2*h)).image rail := by
  ext e
  simp only [links,pair,𝒜                 ,𝒯               ,𝒩                ,𝒢                   ,
    𝒥               ]
  constructor
  · rintro ⟨i,lt,a|a⟩
    · exact ⟨i,by omega,a.symm⟩
    · exact ⟨2*h-1-i,by omega,(a.trans (mirrorRail h i (by omega))).symm⟩
  · rintro ⟨i,lt,rfl⟩
    by_cases lower : i<h
    · exact ⟨i,lower,Or.inl rfl⟩
    · refine ⟨2*h-1-i,by omega,Or.inr ?_⟩
      rw [mirrorRail h _ (by omega),show 2*h-1-(2*h-1-i)=i by omega]

private theorem AxialWitnessCoreFacts.zigEven (i : ℕ) : zig (2*i)=(1,2*(i:ℤ)) := by
  apply Prod.ext <;> dsimp [zig] <;> push_cast <;> omega
private theorem AxialWitnessCoreFacts.zigOdd (i : ℕ) : zig (2*i+1)=(0,2*(i:ℤ)+1) := by
  apply Prod.ext <;> dsimp [zig] <;> push_cast <;> omega

private theorem AxialWitnessCoreFacts.straightRear (h : ℕ) : links h h zig=axialRear h := by
  rw [zigFull]
  have grouped : (𝒷            (2*h)).image rail =
      (𝒷            h).biUnion fun j=>{rail (2*j),rail (2*j+1)} := by
    ext e
    simp only [𝒥               ,𝒜                 ,𝒯               ,𝒩                ,𝒢                   ]
    constructor
    · rintro ⟨i,lt,rfl⟩
      refine ⟨i/2,by omega,?_⟩
      rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with eq|eq
      · exact Or.inl (congrArg rail eq)
      · exact Or.inr (congrArg rail eq)
    · rintro ⟨j,lt,eq|eq⟩
      · exact ⟨2*j,by omega,eq.symm⟩
      · exact ⟨2*j+1,by omega,eq.symm⟩
  rw [grouped]
  unfold axialRear
  apply 𝓑                    rfl
  intro i _
  unfold rail
  rw [zigEven,zigOdd,show 2*i+1+1=2*(i+1) by omega,zigEven]
  rw [mk_swap (0,2*(i:ℤ)+1) (1,2*(i:ℤ))]
  congr 2 <;> congr 1 <;> (try apply Prod.ext) <;> (try dsimp) <;> push_cast <;> omega

private theorem AxialWitnessCoreFacts.veeEven (i : ℕ) : vee (2*i)=(1-(i:ℤ),(i:ℤ)) := by
  apply Prod.ext <;> dsimp [vee] <;> push_cast <;> omega
private theorem AxialWitnessCoreFacts.veeOdd (i : ℕ) : vee (2*i+1)=(1-(i:ℤ),(i:ℤ)+1) := by
  apply Prod.ext <;> dsimp [vee] <;> push_cast <;> omega

private theorem AxialWitnessCoreFacts.veeRear (h : ℕ) : links h (2*h-1) vee=vRear h := by
  let f (i : ℕ) := pair h (vee i) (vee (i+1))
  have grouped : links h (2*h-1) vee = (𝒷            h).biUnion fun j =>
      if j+1<h then f (2*j)∪f (2*j+1) else f (2*j) := by
    ext e
    simp only [links,𝒜                 ,𝒯               ]
    constructor
    · rintro ⟨i,lt,old⟩
      let j:=i/2
      have fit : j<h := by dsimp [j];omega
      have parity : i=2*j ∨ i=2*j+1 := by dsimp [j];omega
      change e∈f i at old
      refine ⟨j,fit,?_⟩
      split
      · rcases parity with eq|eq
        · exact 𝒱                     _ (eq ▸ old)
        · exact 𝒪                      _ (eq ▸ old)
      · have eq : i=2*j := by omega
        exact eq ▸ old
    · rintro ⟨j,fit,hot⟩
      split at hot
      · rcases 𝒦.mp                hot with a|a
        · exact ⟨2*j,by omega,a⟩
        · exact ⟨2*j+1,by omega,a⟩
      · exact ⟨2*j,by omega,hot⟩
  rw [grouped]
  unfold vRear
  apply 𝓑                    rfl
  intro i _
  dsimp only [f]
  rw [veeEven,veeOdd,show 2*i+1+1=2*(i+1) by omega,veeEven]
  have x : 1-((i+1:ℕ):ℤ)= -(i:ℤ) := by omega
  push_cast at x ⊢
  rw [x]
  split <;> simp [pair,mirror,𝓮             ] <;> aesop

theorem walls (h : ℕ) (v : Bool) :
    links h (if v then 2*h-1 else h) (fun i=>if v then vee i else zig i)∪links h (2*h) roof =
      (standard h (if v then vRear h else axialRear h)).walls := by
  cases v
  · change links h h zig∪links h (2*h) roof=axialRear h∪axialRoofs h
    rw [straightRear];rfl
  · change links h (2*h-1) vee∪links h (2*h) roof=vRear h∪axialRoofs h
    rw [veeRear];rfl

end CutInterface.AxialCharts

namespace CutInterface.AxialCharts
namespace AxialWitnessCoreFacts
end AxialWitnessCoreFacts
open AxialWitnessCoreFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.Horizontal
open ToothpickGrowth.DiamondPortal

def rawRun (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
  Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
    let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
    let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
    let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
    let a := f.filter (clear f)
    let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
    (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

def rawRoom (h:ℕ) (v:Bool) :=
  let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
  let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
  let links n (f:ℕ→Point) := (𝒷            n).biUnion fun i=>pair (f i) (f (i+1))
  let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
  let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
  rawRun (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
    if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)

def rawPulse (d:ℤ) := rawRun (({-1,1}:Finset ℤ).biUnion fun i=>
  {mkEdge (-3,i) (-2,2*i),mkEdge (-3,i) (-2,0),mkEdge (-2,2*i) (-1,i)})
  {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
  (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))

def Window (room : ℕ → Bool → ℕ → Finset Edge × Finset Edge)
    (pulse : ℤ → ℕ → Finset Edge × Finset Edge) : Prop :=
  ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
    (∀ j<k, let w:=2^j; 2≤w → ∀ p q, (p,q)∈(room w true 0).1 →
      let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(room d false (2*(d-w)+2)).1) ∧
    ((8≤d → (∀ p u, (p,u)∈(room (2*d) false (2*d+2)).2 → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1))) ∧
      (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
      (∀ p u, (p,u)∈(pulse (16*b+20) (2*d-2)).2 → p.1=2*b-2 ∨ p.1+p.2=3*b-2 ∨ p.1-p.2=3*b-2) ∧
      (pulse b (2*d-4)).2=∅ ∧ (room d true (2*d)).2=∅) → ∀ v, (room (2*d) v (4*d)).2=∅)

theorem axialStepIff : CutInterface.axialStep ↔ Window rawRoom rawPulse := Iff.rfl

private theorem AxialWitnessCoreFacts.clearIff (e : Edge) (g : Finset Edge) :
    (isDiag e=false ∨ oppDiag e∉g) ↔ ¬(isDiag e=true ∧ oppDiag e∈g) := by
  cases h:isDiag e <;> simp [h]

private def AxialWitnessCoreFacts.advancePair (jets : ℕ→Finset Edge) (allowed : Point→Bool) (n : ℕ) (z : Finset Edge × Finset Edge) :=
    let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
    let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
    let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
    let a := f.filter (clear f)
    let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
    (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

private theorem AxialWitnessCoreFacts.stateSpec (s : Script) (gate : s.allowsEdge=fun _=>true) (n : ℕ) :
    rawRun s.walls s.seeds s.jetsAt s.allowed n=((run s n).edges,(run s n).live) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advancePair s.jetsAt s.allowed n (rawRun s.walls s.seeds s.jetsAt s.allowed n) = _
    rw [ih]
    simp only [advancePair,run,advance,accepted,free,offers,arrivals,branches,gate,eq_self,true_and,clearIff]
    rfl

theorem nozzles (h t : ℕ) :
    (if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2);pair h p (p+(0,1)) else ∅)=unoriented (axialJets h t) := by
  rw [jetsPair]
  split <;> rename_i test
  · have head : roof (t-2)=((t:ℤ)-1,(t:ℤ)/2-1) := by
      apply Prod.ext <;> dsimp [roof] <;> omega
    have dest : roof (t-2)+(0,1)=((t:ℤ)-1,(t:ℤ)/2) := by
      rw [head]; apply Prod.ext <;> dsimp <;> omega
    dsimp only
    rw [dest,head]
    simp only [pair,lowEdge,reflMk]
    rfl
  · rfl

def nativeRoom (h : ℕ) (v : Bool) := standard h (if v then vRear h else axialRear h)

theorem roomEq (h : ℕ) (v : Bool) (t : ℕ) :
    rawRoom h v t=((run (nativeRoom h v) t).edges,(run (nativeRoom h v) t).live) := by
  change rawRun (links h (if v then 2*h-1 else h) (fun i=>if v then vee i else zig i) ∪ links h (2*h) roof)
    ∅ (fun n=>if 4≤n ∧ n≤2*h ∧ n%2=0 then let p:=roof (n-2); pair h p (p+(0,1)) else ∅)
    (fun _=>true) t=_
  rw [walls,funext (nozzles h)]
  exact stateSpec (nativeRoom h v) rfl t

private theorem AxialWitnessCoreFacts.admission (d : ℤ) :
    (fun (x,y)=>decide
      (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))=allowedDiamond d := by
  funext ⟨x,y⟩
  apply 𝓀.mpr              
  simp only [allowedDiamond,oldSites,decide_eq_true_eq,𝒩                ,𝒢                   ,
    Prod.mk.injEq]
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
    constructor <;> intro h <;> omega
  · rw [abs_of_nonpos hy]
    constructor <;> intro h <;> omega

theorem pulseEq (d : ℤ) (t : ℕ) :
    rawPulse d t=((run (diamond d) t).edges,(run (diamond d) t).live) := by
  unfold rawPulse
  rw [admission]
  exact stateSpec (diamond d) rfl t

theorem axialStepProved : CutInterface.axialStep := by
  apply axialStepIff.mpr
  intro k
  let d : ℕ := 2^k
  constructor
  · intro j small
    dsimp only
    intro good p q old
    rw [roomEq] at old ⊢
    have wall:=High.nestedWall j k good small false (e:=(p,q)) old
    have putAdd (a z : Point) : Primary.Shift.put a z=z+a := by
      apply Prod.ext <;> dsimp [Primary.Shift.put] <;> omega
    change _ ∈ (run (nativeRoom (2^k) false) (2*(2^k-2^j)+2)).edges at wall
    simp only [Primary.Shift.edge,putAdd,High.anchor] at wall
    have le : (2:ℕ)^j ≤ 2^k := 𝒰                    (by decide : 0<(2:ℕ)) (by omega)
    first
    | exact wall
    | simpa [d,𝓣            le,𝓥           ] using wall
    | convert wall using 1 <;> simp [Prod.ext_iff,d,𝓣            le,𝓥           ] <;> ring_nf <;> omega
  · intro earlier
    have done:=CutStep.closesFromPhysical k (by
      dsimp only
      intro big
      obtain ⟨west,shell,loose,closed,v⟩:=earlier big
      refine ⟨?_,shell,?_,?_,?_⟩
      · intro p u hot low
        have exactHot : (p,u)∈(rawRoom (2*d) false (2*d+2)).2 := by rw [roomEq];exact hot
        have old:=west p u exactHot low
        exact Prod.mk.inj old
      · intro p u hot
        have cap : looseCap (2*d)=16*(d:ℤ)+20 := by dsimp [looseCap];push_cast;ring
        have exactHot : (p,u)∈(rawPulse (16*(d:ℤ)+20) (2*d-2)).2 := by
          rw [pulseEq,←cap];exact hot
        have h:=loose p u exactHot
        dsimp [onHull,Diamond.supportSum]
        omega
      · rw [pulseEq] at closed; exact closed
      · rw [roomEq] at v;exact v)
    intro v
    rw [roomEq]
    cases v
    · exact done.1
    · exact done.2

end CutInterface.AxialCharts
end

theorem leafSol : OMA.R_oeis_a194433_R1_H1_R1.H3 := by
  exact CutInterface.AxialCharts.axialStepProved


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

private def p7_P3 (E : OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Edge) (D : OMA.S_oeis_a194433.Edge → Bool) (O : OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Edge) (B : OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (V : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Point) (N : Finset OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (U : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge) (M : ℕ → Finset OMA.S_oeis_a194433.Edge) (Y : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Edge → (ℕ → Finset OMA.S_oeis_a194433.Edge) → (OMA.S_oeis_a194433.Point → Bool) → ℕ → Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge) : Prop :=
  let P := OMA.S_oeis_a194433.Point; let G := OMA.S_oeis_a194433.Edge; let F : Type → Type := Finset; let Z(h:ℕ)(v:Bool):=let m(p:P):P:=(p.1,2*(h:ℤ)-p.2);let q p w:F G:={E p w,E (m p) (m w)};let L n(f:ℕ→P):=(Finset.range n).biUnion fun i=>q (f i) (f (i+1));let W(i:ℕ):P:=(i+1,(i:ℤ)/2);let I(i:ℕ):P:=if v then(1-(i:ℤ)/2,((i:ℤ)+1)/2)else(1-(i:ℤ)%2,i);Y (L (if v then 2*h-1 else h) I∪L (2*h) W) ∅ (fun t=>if 4≤t∧t≤2*h∧t%2=0 then let p:=W (t-2);q p (p+(0,1))else ∅) (fun _=>true);let C (d:ℤ):=Y (({-1,1}:F ℤ).biUnion fun i=>{E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)}) {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun(x,y)=>decide (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:F P)));∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1;(∀ j<k,let w:=2^j;2≤w→∀ p q,(p,q)∈(Z w true 0).1→let a:P:=(2*(b-w),b-w);(p+a,q+a)∈(Z d false (2*(d-w)+2)).1)∧((8≤d→(∀ p u,(p,u)∈(Z (2*d) false (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1)))∧(∀ p,p∉V (M (n-1))→(N (M n) p).card=1→|p.1|=n∨|p.2|=n)∧(∀ p u,(p,u)∈(C (16*b+20) (2*d-2)).2→p.1=2*b-2∨p.1+p.2=3*b-2∨p.1-p.2=3*b-2)∧(C b (2*d-4)).2=∅∧(Z d true (2*d)).2=∅)→∀ v,(Z (2*d) v (4*d)).2=∅)

private lemma p7_h3_iff :
    p7_P3 p7_E p7_D p7_O p7_B p7_V p7_N (fun s A => let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ s ∧ k s e; f.filter (k f))
      (Nat.rec ∅ fun m s => match m with | 0 => ({(1,0),(-1,0),(0,1),(0,-1)} : Finset OMA.S_oeis_a194433.Point).image (p7_E (0,0)) | _+1 => s ∪ (let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := ((p7_V s).biUnion fun v => let n := p7_N s v; if n.card = 1 then n.biUnion fun u => (p7_B (v - u)).image fun d => p7_E v (v + d) else ∅).filter fun e => e ∉ s ∧ k s e; f.filter (k f)))
      (fun w s j Q t => Nat.rec (w, s) (fun n z => let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun d => p7_E e.1 (e.1 + d)) ∪ j (n + 1); let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t) ↔
    p7_P3 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_U_tgt OMA.S_oeis_a194433.structureAt p7_Y_tgt := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P3 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_U p7_M_src p7_Y_src ↔ _
  rw [p7_hU, p7_hM, p7_hY]
theorem OMA.solution : OMA.R_oeis_a194696_R1_H1_R1.H3 := by
  have h : OMA.R_oeis_a194433_R1_H1_R1.H3 := leafSol
  exact p7_h3_iff.mpr h
end P7Bridge
