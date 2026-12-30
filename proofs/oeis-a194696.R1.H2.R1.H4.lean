import OMAReductions.R_oeis_a194696_R1_H2_R1
import Mathlib
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
Unconditional proof of `OMA.R_oeis_a194696_R1.H2.R1.H4` (ported from `oeis-a194433.R1.H2.R1.H4`).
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
theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true := by
  exact fun {e : Edge} (diag : isDiag e = true) => by
    rw [oppDiag,diag_mk]
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag ⊢
    exact ⟨diag.1,diag.2.symm⟩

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
def H4 : Prop :=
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
let S o h c:=R o h (fun p=>c=0 || cap c p)
let Q o h c:=(S o h c (2*h-if o || c=0 then 0 else 4)).2=∅
let fixed(h:ℕ):=let w:=h-2;let a:ℤ:=2*w+2
 (2≤h→Q true h 0)∧(4≤h→∀e∈({0,a,a+2}:Finset ℤ),Q true w e)∧(8≤h→∀e∈({-1,1,2}:Finset ℤ),Q false h (h+e))
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (cap c) T).2=∅)→
∀k:ℕ,(∀j<k,let h:=2^j;fixed h∧(2≤h→Q false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
 let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
 ∀i:ℕ,i<2*d-1→E (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→
 (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀p u:Point,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(S true h c (2*h)).2)→fixed (2^k)

end OMA.R_oeis_a194433_R1_H2_R1


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6b493726f50111fb5801cd6e3c361e951ffe5fe/proofs/oeis-a194433.R1.H1.R1.H4.lean (via LTS Wiki)
-- Original proof by avivorly, https://lefttosolve.com/r/21370
-- Ported to the identical H4 of the H2 reduction. The only change to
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

noncomputable section
namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
def Blocked (S : Finset Edge) (e : Edge) : Prop := isDiag e=true ∧ oppDiag e∈S
end ToothpickGrowth.Room
end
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

def tips (n : ℕ) : Finset Point :=
  ((vertices (structureAt n)) \ (vertices (structureAt (n-1)))).filter fun p => (neighbors (structureAt n) p).card=1
end ToothpickGrowth.Room
end

section

namespace ToothpickGrowth.Room
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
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
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- An oriented proposal specifies the source and target before forgetting
their order when encoding the segment. -/
def launches (n : ℕ) (p q : Point) : Prop :=
  (neighbors (structureAt n) p).card=1 ∧ ∃ u∈neighbors (structureAt n) p,
    ∃ b∈branchDirs (p.1-u.1,p.2-u.2), (p.1+b.1,p.2+b.2)=q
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

namespace ToothpickGrowth.Room.Primary
namespace SideVerticesFacts
end SideVerticesFacts
open SideVerticesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem SideVerticesFacts.columnOccupied {n : ℕ} {y : ℤ} (pos : 1≤n) (alive : pascal (n/2) y≠0) :
    ((n:ℤ),y)∈vertices (structureAt n) := by
  have leaf := (columnLeaf_iff_bit (fun _ h => column_neighbors h) pos y).mpr alive
  obtain ⟨u,single⟩ := Finset.card_eq_one.mp leaf
  exact (vertex_iff _ _).mpr ⟨u,by simp [single]⟩

private theorem SideVerticesFacts.endOccupied {n : ℕ} {p q : Point} (edge : mkEdge p q∈structureAt n) :
    q∈vertices (structureAt n) := by
  have e := (neighbor_mk (structure_invariants n).2.1 q p).mpr (mk_swap p q ▸ edge)
  exact (vertex_iff _ _).mpr ⟨p,e⟩

/-- Every side boundary site is occupied already at its earliest possible
native column time. A delayed newborn lineage can never land on the rim. -/
theorem sideVertexBorn (s : Seed) {p : Point} (wall : sideVertex (2*s.H) p) :
    ∃ n : ℕ, (n:ℤ)=(s.translate p).1 ∧ s.translate p∈vertices (structureAt n) := by
  rcases p with ⟨x,y⟩
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have rp : 0<s.r := by dsimp [Seed.r]; omega
  have land {a : Point} (segment : sideDiagonal (2*s.H) a (x,y)) :
      ∃ n : ℕ, (n:ℤ)=(s.translate (x,y)).1 ∧ s.translate (x,y)∈vertices (structureAt n) := by
    obtain ⟨n,e,edge⟩ := sideDiagonalPlaced s segment
    exact ⟨n,e,endOccupied edge⟩
  rcases wall with ⟨yl,yh,row⟩|⟨xl,xh,lip⟩
  · change 0≤y at yl; change y≤2*(s.H:ℤ) at yh; change x=1-y%2 at row
    by_cases odd : y%2=1
    · let n := 2*s.r-1
      have nclock : (n:ℤ)=(s.translate (x,y)).1 := by dsimp [n,Seed.translate]; omega
      have nz := rearLives s y (by omega) (by omega) odd
      have occ := columnOccupied (n:=n) (by dsimp [n]; omega)
        (show pascal (n/2) (s.y+y)≠0 by rwa [show n/2=s.r-1 by dsimp [n]; omega])
      exact ⟨n,nclock,by rw [nclock] at occ; exact occ⟩
    · let j := if y=0 then 1 else y-1
      apply land (a:=(0,j))
      left
      dsimp [j]; split <;> omega
  · change 1≤x at xl; change x≤2*(s.H:ℤ)+1 at xh
    change y=(x-1)/2 ∨ y=2*(s.H:ℤ)-(x-1)/2 at lip
    by_cases tip : x=2*(s.H:ℤ)+1
    · apply land (a:=(x-1,y-1))
      right; dsimp; omega
    · let d := ((x-1)/2).toNat
      have de : (d:ℤ)=(x-1)/2 := Int.toNat_of_nonneg (by omega)
      have alive := lipRows s d (by omega)
      let n := (2*(s.r:ℤ)-1+x).toNat
      have nclock : (n:ℤ)=2*(s.r:ℤ)-1+x := Int.toNat_of_nonneg (by omega)
      have half : n/2=s.r+d := by omega
      have hot : pascal (n/2) (s.y+y)≠0 := by
        rw [half]
        rcases lip with l|r
        · rw [show s.y+y=s.y+d by omega]; exact alive.1
        · rw [show s.y+y=s.y+2*s.H-d by omega]; exact alive.2
      have occ := columnOccupied (n:=n) (by omega) hot
      exact ⟨n,nclock,by rw [nclock] at occ; exact occ⟩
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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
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
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- Physical placement of a straight-backed chamber in a north-Pascal hole. -/
def northPlace (s : Primary.Seed) (p : Point) : Point :=
  (1+s.y+p.2,2*(s.r:ℤ)-4+p.1)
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
end ToothpickGrowth.Room.Frozen.AxialChamber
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

def axialCut (H : ℕ) (walls : Finset Edge) (c d : ℤ) : Script :=
  withCuts (walls ∪ axialRoofs H) (axialJets H)
    fun p => decide (p.1+p.2<c ∧ p.1+2*(H:ℤ)-p.2<d)

def vRear (H : ℕ) : Finset Edge :=
  (Finset.range H).biUnion fun j =>
    let y : ℤ := j
    let a : Point := (1-y,y)
    let b : Point := (1-y,y+1)
    let c : Point := (-y,y+1)
    let mir (p : Point) : Point := (p.1,2*(H:ℤ)-p.2)
    if j+1<H then {mkEdge a b,mkEdge b c,mkEdge (mir a) (mir b),mkEdge (mir b) (mir c)}
    else {mkEdge a b,mkEdge (mir a) (mir b)}

def squareRear (H : ℕ) : Finset Edge :=
  (Finset.range (H/2)).biUnion fun j =>
    let y : ℤ := 2*((j:ℤ)+1)
    let a : Point := (0,y)
    let b : Point := (1,y-1)
    let c : Point := (1,y+1)
    if y<H then {mkEdge a b,mkEdge a c,mkEdge a.swap b.swap,mkEdge a.swap c.swap}
    else {mkEdge a b,mkEdge a.swap b.swap}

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

theorem noLimit (H : ℕ) : limited H (obRear H) (fun _=>true)=oblique H := by
  simp [limited,withCuts,oblique]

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
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- The upper oblique Pascal front has the same axial child charts as the
native east face after the shift (1,H+1) in space and one tick in time. -/
def chart (H : ℕ) (s : Seed) (p : Point) : Point :=
  (2*(s.r:ℤ)+p.1,(H:ℤ)+1+s.y+p.2)

/-- Every rear and roof diagonal of a child is installed at its column
time if its parent is in the permitted upper half. This covers spikes
that terminate at the mirror or one step beyond the cap. -/
theorem wallBorn {H : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) {a b : Point}
    (seam : sideDiagonal (2*s.H) a b) (high : (chart H s a).1<(chart H s a).2)
    (cap : A ((chart H s a).1+(chart H s a).2)=true)
    (stop : (chart H s b).1≤2*(H:ℤ)) :
    ∃ t : ℕ, (t:ℤ)=(chart H s b).1 ∧
      mkEdge (chart H s a) (chart H s b)∈(run (limited H rear A) t).edges := by
  obtain ⟨x,y⟩:=a
  obtain ⟨X,Y⟩:=b
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have rp : 0 < s.r := by dsimp [Seed.r];omega
  have q (r : ℕ) (clock : 2*(r:ℤ)=2*(s.r:ℤ)+x) (delta : X=x+1)
      (pos : 1≤r) (lit : pascal (r-1) (s.y+y)≠0) (side : Y=y-1 ∨ Y=y+1) :
      ∃ t : ℕ, (t:ℤ)=(chart H s (X,Y)).1 ∧ mkEdge (chart H s (x,y)) (chart H s (X,Y))∈
        (run (limited H rear A) t).edges := by
    let z:=(chart H s (x,y)).2
    let w:=(chart H s (X,Y)).2
    have hi : 2*(r:ℤ)<z := by dsimp [chart,z] at *;omega
    have sp : w=z-1 ∨ w=z+1 := by dsimp [z,w,chart];omega
    have aq : A (2*(r:ℤ)+z)=true := by rw [clock];exact cap
    have reach : 2*r+1≤2*H := by dsimp [chart] at stop;omega
    have bits : pascal (r-1) (z-H-1)≠0 := by
      rw [show z-(H:ℤ)-1=s.y+y by dsimp [z,chart];ring];exact lit
    have rays:=bothDiagonals rear A down back pos reach z w hi sp aq bits
    refine ⟨2*r+1,by dsimp [chart];omega,?_⟩
    convert rays using 2 <;> apply Prod.ext <;> dsimp [chart,z,w] <;> omega
  rcases seam with ⟨zero,lo,up,odd,one,vert⟩|⟨lo,up,next,even,roof⟩
  · change x=0 at zero; change X=1 at one
    change 0<y at lo; change y<2*(s.H:ℤ) at up; change y%2=1 at odd
    exact q s.r (by omega) (by omega) rp (rearLives s y lo up odd) vert
  · change 1≤x at lo; change x≤2*(s.H:ℤ) at up; change X=x+1 at next; change x%2=0 at even
    let d:=(x/2-1).toNat
    have dd : (d:ℤ)=x/2-1 := Int.toNat_of_nonneg (by omega)
    have inRange : d<s.H := by omega
    have bits:=lipRows s d inRange
    apply q (s.r+d+1) (by omega) next (by omega) _ _
    · rw [Nat.add_sub_cancel]
      rcases roof with ⟨bot,_⟩|⟨top,_⟩
      · change y=(x-1)/2 at bot
        rw [show y=(d:ℤ) by omega];exact bits.1
      · change y=2*(s.H:ℤ)-(x-1)/2 at top
        rw [show s.y+y=s.y+2*(s.H:ℤ)-d by omega];exact bits.2
    · rcases roof with ⟨l,r⟩|⟨l,r⟩ <;> dsimp at l r <;> omega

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

/-- The left endpoints of all crossing diagonals between visible
endpoints are visible. This single fact handles both the physical
mirror and far sum cutoff in a clipped child's history. -/
theorem visibleLeft {A : ℤ → Bool} (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    {p q : Point} (left : p.1≤q.1) (one : Adjacent p q) (p0 : Visible A p) (q0 : Visible A q) :
    Visible A (p.1,q.2) := by
  refine ⟨by have := q0.1; omega,down (by omega : p.1+q.2≤q.1+q.2) q0.2⟩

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

/-- An actual accepted edge whose endpoints are visible can enter the
strict axial child only from a known wall vertex or its own interior.
The enclosing dyadic cone need only cover the left endpoints of its
crossing diagonals. -/
theorem retainedOrRim {H : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) {p q : Point}
    (inside : sideInside (2*s.H) q) (adj : Adjacent p q)
    (src : Visible A (chart H s p)) (dst : Visible A (chart H s q))
    (range : (chart H s p).1≤2*(H:ℤ) ∧ (chart H s q).1≤2*H)
    {n : ℕ} (edge : mkEdge (chart H s p) (chart H s q)∈
       accepted (limited H rear A) (n+1) (run (limited H rear A) n)) :
    sideInside (2*s.H) p ∨ sideVertex (2*s.H) p := by
  by_cases pi : sideInside (2*s.H) p
  · exact Or.inl pi
  right
  by_contra outside
  obtain ⟨xx,yy,seam⟩:=(sideBarrier (by omega) inside pi adj).resolve_left outside
  have d : isDiag (mkEdge (chart H s p) (chart H s q))=true := by simp [chart,diag_mk];exact ⟨xx,yy⟩
  have away (t : ℕ) := noFuture (k:=t) edge d
  have step (a b : Point) (se : sideDiagonal (2*s.H) a b)
      (aa : Visible A (chart H s a)) (last : (chart H s b).1≤2*(H:ℤ)) :
      ∃ t, mkEdge (chart H s a) (chart H s b)∈(run (limited H rear A) t).edges := by
    obtain ⟨t,_,h⟩:=wallBorn rear A down back s se aa.1 aa.2 last
    exact ⟨t,h⟩
  have S (a b : Point) (se : sideDiagonal (2*s.H) a b) : a.1≤b.1 := by
    unfold sideDiagonal at se;omega
  have shifted : Adjacent (chart H s p) (chart H s q) := by dsimp [Adjacent,chart] at *;omega
  have swapAdj : Adjacent (chart H s q) (chart H s p) := by dsimp [Adjacent] at *;omega
  rcases seam with first|second
  · have order:=S _ _ first
    have ok:=visibleLeft down (p:=chart H s p) (q:=chart H s q) (by dsimp [chart] at *;omega) shifted src dst
    obtain ⟨t,hit⟩:=step _ _ first ok range.2
    apply @away t
    rwa [opp_mk]
  · have order:=S _ _ second
    have ok:=visibleLeft down (p:=chart H s q) (q:=chart H s p) (by dsimp [chart] at *;omega) swapAdj dst src
    obtain ⟨t,hit⟩:=step _ _ second ok range.1
    apply @away t
    rw [opp_mk,mk_swap];exact hit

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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def slantPlace (s : Seed) (p : Point) : Point :=
  (2*(s.U:ℤ)+s.V+s.H+2+p.1,(s.U:ℤ)+2*s.V+s.H+p.2)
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

theorem vRearSym (H : ℕ) : Edges H (vRear H) := by
  apply closed
  intro e m
  obtain ⟨i,idx,mem⟩ := Finset.mem_biUnion.mp m
  apply Finset.mem_biUnion.mpr
  refine ⟨i,idx,?_⟩
  dsimp only at mem ⊢
  split at mem <;> rename_i h <;> simp only [h,if_true,if_false] <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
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

namespace ToothpickGrowth.Room.Primary
namespace RoomClosureFacts
end RoomClosureFacts
open RoomClosureFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
private theorem RoomClosureFacts.beforeTip {t : ℕ} {v : Point} (hot : v∈tips t) {n : ℕ}
    (visited : v∈vertices (structureAt n)) : t≤n := by
  obtain ⟨_,absent,_⟩ := mem_freshLeaves.mp hot
  by_contra! h
  exact absent (occupiedMono (by omega : n≤t-1) visited)

theorem sideFrontAtBirth (s : Seed) {p : Point} {t : ℕ}
    (wall : sideVertex (2*s.H) p) (hot : s.translate p∈tips t) : (s.translate p).1=t := by
  obtain ⟨n,clock,placed⟩ := sideVertexBorn s wall
  have upper := beforeTip hot placed
  have lower := (vertex_bound (mem_freshLeaves.mp hot).1).1
  omega
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def Seed.start (s : Seed) := 2*s.r-1
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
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
end ToothpickGrowth.Room.Primary
end

section

namespace ToothpickGrowth.Room.Primary
namespace AxialEntryFacts
end AxialEntryFacts
open AxialEntryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem AxialEntryFacts.rearNeighbor (s : Seed) {j b : ℤ} (lo : 0<j) (hi : j<2*s.H)
    (odd : j%2=1) (step : b=j-1 ∨ b=j+1) :
    s.translate (0,j)∈neighbors (structureAt (s.start+1)) (s.translate (1,b)) := by
  have seg : sideDiagonal (2*s.H) (0,j) (1,b) := Or.inl ⟨rfl,lo,hi,odd,rfl,step⟩
  obtain ⟨n,clock,e⟩ := sideDiagonalPlaced s seg
  have rp : 0<s.r := by dsimp [Seed.r,Seed.H]; positivity
  have time : n=s.start+1 := by dsimp [Seed.translate] at clock; dsimp [Seed.start]; omega
  rw [←time,neighbor_mk (structure_invariants n).2.1,mk_swap]
  exact e

private theorem AxialEntryFacts.earlyRear (s : Seed) {y : ℤ} {w : Point} (range : 0≤y ∧ y≤2*s.H)
    (even : y%2=0) (launch : launches (s.start+1) (s.translate (1,y)) (s.translate w))
    (inside : sideInside (2*s.H) w) : False := by
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  obtain ⟨one,u,hu,b,hb,eq⟩ := launch
  have unique {v : Point} (mem : v∈neighbors (structureAt (s.start+1)) (s.translate (1,y))) : u=v := by
    obtain ⟨z,single⟩ := Finset.card_eq_one.mp one
    rw [single,Finset.mem_singleton] at hu mem; exact hu.trans mem.symm
  have xx := congrArg Prod.fst eq
  have yy := congrArg Prod.snd eq
  dsimp only [Seed.translate] at xx yy
  dsimp [sideInside] at inside
  by_cases low : y=0
  · have left := unique (rearNeighbor s (j:=1) (by omega) (by omega) (by decide) (by omega))
    rw [left] at hb
    simp [Seed.translate,branchDirs,low] at hb
    rcases hb with rfl|rfl <;> dsimp at xx yy <;> omega
  by_cases high : y=2*(s.H:ℤ)
  · have right := unique (rearNeighbor s (j:=y-1) (by omega) (by omega) (by omega) (by omega))
    rw [right] at hb
    have delta : ((s.translate (1,y)).1-(s.translate (0,y-1)).1,
        (s.translate (1,y)).2-(s.translate (0,y-1)).2)=((1,1):Point) := by
      dsimp [Seed.translate]; apply Prod.ext <;> dsimp <;> omega
    rw [delta] at hb; simp [branchDirs] at hb
    rcases hb with rfl|rfl <;> dsimp at xx yy <;> omega
  have lower := unique (rearNeighbor s (j:=y-1) (by omega) (by omega) (by omega) (by omega))
  have upper := unique (rearNeighbor s (j:=y+1) (by omega) (by omega) (by omega) (by omega))
  have impossible := congrArg Prod.snd (lower.symm.trans upper)
  dsimp [Seed.translate] at impossible; omega

theorem sideEntry (s : Seed) {t : ℕ} {p w : Point} (wall : sideVertex (2*s.H) p)
    (hot : s.translate p∈tips (s.start+t)) (turn : launches (s.start+t) (s.translate p) (s.translate w))
    (inside : sideInside (2*s.H) w) : (p,w)∈Frozen.axialJets s.H (t+1) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨X,Y⟩ := w
  let n := s.start+t
  have rp : 0<s.r := by dsimp [Seed.r,Seed.H]; positivity
  have hp : 0<s.H := by dsimp [Seed.H]; positivity
  have face := sideFrontAtBirth s wall hot
  have src : x=(t:ℤ) := by dsimp [Seed.translate,Seed.start] at face; omega
  have turn' := turn
  obtain ⟨_,u,hu,b,dir,eq⟩ := turn
  have xi := congrArg Prod.fst eq
  have yi := congrArg Prod.snd eq
  dsimp [Seed.translate] at xi yi
  obtain ⟨_,_,left,vertical,_⟩ := (bounds_at n _ u hu).2 face
  have dx : (s.translate (x,y)).1-u.1=1 := by omega
  rw [dx] at dir
  by_cases even : t%2=0
  · have odd : n%2≠0 := by dsimp [n,Seed.start]; omega
    rw [if_pos odd] at vertical
    simp [branchDirs,vertical] at dir
    dsimp [sideVertex] at wall
    dsimp [sideInside] at inside
    rcases dir with rfl|rfl <;> dsimp at xi yi <;> omega
  have neven : n%2=0 := by dsimp [n,Seed.start]; omega
  rw [if_neg (by omega : ¬n%2≠0)] at vertical
  have nz : (s.translate (x,y)).2-u.2≠0 := by omega
  simp only [branchDirs,Int.reduceEq,if_false,nz,List.mem_cons,List.not_mem_nil,or_false] at dir
  by_cases first : t=1
  · subst t; have x1 : x=1 := by omega
    subst x
    have row : 0≤y ∧ y≤2*s.H ∧ y%2=0 := by dsimp [sideVertex] at wall; omega
    exact False.elim (earlyRear s ⟨row.1,row.2.1⟩ row.2.2 turn' inside)
  have bounds : 1≤x ∧ x≤2*(s.H:ℤ)+1 ∧ (y=(x-1)/2 ∨ y=2*(s.H:ℤ)-(x-1)/2) := by
    dsimp [sideVertex] at wall; omega
  dsimp [sideInside] at inside
  have dY : Y=y+1 ∨ Y=y-1 := by
    rcases dir with rfl|rfl <;> dsimp at xi yi <;> omega
  have dX : X=x := by rcases dir with rfl|rfl <;> dsimp at xi yi <;> omega
  have cond : 4≤t+1 ∧ t+1≤2*s.H ∧ (t+1)%2=0 := by omega
  simp only [Frozen.axialJets,if_pos cond,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

end ToothpickGrowth.Room.Primary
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
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
def northMask (s : Seed) (c : ℤ) (p : Point) : Bool :=
  decide (1<(northPlace s p).1 ∧ (northPlace s p).1+(northPlace s p).2<c)
def slantMask (s : Seed) (c : ℤ) (p : Point) : Bool := insideCap c (slantPlace s p)
def northChild (s : Seed) (c : ℤ) : Script :=
  withCuts (axial s.H).walls (axialJets s.H) (northMask s c)
def slantChild (s : Seed) (c : ℤ) : Script :=
  withCuts (oblique s.H).walls (obJets s.H) (slantMask s c)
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

/-- A visible child boundary vertex is occupied by its first possible
column time, for both clipped and full children, at every width. -/
theorem rimBorn {H : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) {p : Point}
    (wall : sideVertex (2*s.H) p)
    (high : (chart H s p).1<(chart H s p).2) (cap : A ((chart H s p).1+(chart H s p).2)=true)
    (stop : (chart H s p).1≤2*(H:ℤ)) :
    ∃ t : ℕ, (t:ℤ)=(chart H s p).1 ∧ chart H s p∈vertices (run (limited H rear A) t).edges := by
  obtain ⟨x,y⟩:=p
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have rp : 0 < s.r := by dsimp [Seed.r];omega
  have land {a : Point} (segment : sideDiagonal (2*s.H) a (x,y)) :
      ∃ n : ℕ, (n:ℤ)=(chart H s (x,y)).1 ∧ chart H s (x,y)∈vertices (run (limited H rear A) n).edges := by
    have near : x=a.1+1 ∧ (y=a.2+1 ∨ y=a.2-1) := by
      unfold sideDiagonal at segment;dsimp at segment;omega
    have earlier : (chart H s a).1<(chart H s a).2 := by dsimp [chart] at *;omega
    have before : (chart H s a).1+(chart H s a).2≤(chart H s (x,y)).1+(chart H s (x,y)).2 := by dsimp [chart];omega
    obtain ⟨n,atX,edge⟩:=wallBorn rear A down back s segment earlier (down before cap) stop
    exact ⟨n,atX,endpoint edge⟩
  have litAt (t : ℕ) (clock : (t:ℤ)=(chart H s (x,y)).1) (pos : 1≤t)
      (bit : pascal ((t-1)/2) (s.y+y)≠0) :
      ∃ n : ℕ, (n:ℤ)=(chart H s (x,y)).1 ∧ chart H s (x,y)∈vertices (run (limited H rear A) n).edges := by
    let Y:=(chart H s (x,y)).2
    have yval : Y-H-1=s.y+y := by dsimp [Y,chart];ring
    have out:=occupiedBit rear A down back pos (by omega) Y (clock ▸ high) (clock ▸ cap) (yval ▸ bit)
    refine ⟨t,clock,?_⟩
    rwa [clock] at out
  rcases wall with ⟨yl,yh,row⟩|⟨xl,xh,lip⟩
  · change 0≤y at yl;change y≤2*(s.H:ℤ) at yh;change x=1-y%2 at row
    by_cases odd : y%2=1
    · apply litAt (2*s.r) (by dsimp [chart];omega) (by omega)
      rw [show (2*s.r-1)/2=s.r-1 by omega];exact rearLives _ _ (by omega) (by omega) odd
    · let j := if y=0 then 1 else y-1
      apply land (a:=(0,j));left;dsimp [j];split <;> omega
  · change 1≤x at xl;change x≤2*(s.H:ℤ)+1 at xh
    change y=(x-1)/2 ∨ y=2*(s.H:ℤ)-(x-1)/2 at lip
    by_cases tip : x=2*(s.H:ℤ)+1
    · apply land (a:=(x-1,y-1));right;dsimp;omega
    · let d:=((x-1)/2).toNat
      have de : (d:ℤ)=(x-1)/2 := Int.toNat_of_nonneg (by omega)
      have alive:=lipRows s d (by omega)
      let t:=(2*(s.r:ℤ)+x).toNat
      have clock : (t:ℤ)=2*(s.r:ℤ)+x := Int.toNat_of_nonneg (by omega)
      apply litAt t clock (by omega)
      rw [show (t-1)/2=s.r+d by omega]
      rcases lip with bot|top
      · rw [show y=(d:ℤ) by omega];exact alive.1
      · rw [show s.y+y=s.y+2*(s.H:ℤ)-d by omega];exact alive.2

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueTrappingFacts
end ObliqueTrappingFacts
open ObliqueTrappingFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

private theorem ObliqueTrappingFacts.monotone (s : Script) {a b : ℕ} (le : a≤b) : (run s a).edges⊆(run s b).edges := by
  induction b,le using Nat.le_induction with
  | base => exact fun _ h=>h
  | succ n _ ih=>exact ih.trans Finset.subset_union_left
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
namespace ObliqueSocketFacts
end ObliqueSocketFacts
open ObliqueSocketFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- The source has the ordinary axial-room jet coordinate (2d+1,d).
Each sign uses its own orientation of the axial child. -/
def Addressed (H k r : ℕ) (y b : ℤ) : Prop :=
  ∃ (p q : ℕ) (c : Lip p q), 0<c.d ∧ c.d<c.half ∧
    r=c.start+c.d ∧ c.start+c.half≤2^k ∧
    2*(r:ℤ)+1 = 1+c.axisBase.1+2*c.d+1 ∧
    y = (H:ℤ)+1+b*(c.axisBase.2+c.d)

private theorem ObliqueSocketFacts.flip (n : ℕ) (z : ℤ) : pascal n (-z)=pascal n z := by
  induction n generalizing z with
  | zero => simp [pascal]
  | succ n ih =>
    change pascal n (-z-1)+pascal n (-z+1)=pascal n (z-1)+pascal n (z+1)
    rw [show -z-1= -(z+1) by ring,show -z+1= -(z-1) by ring,ih,ih,add_comm]

private theorem ObliqueSocketFacts.encode {H k r : ℕ} {y b : ℤ} (unit : b=1 ∨ b= -1)
    (early : r<2^k) {p q : ℕ} (time : p+q=r)
    (place : (p:ℤ)-q=b*(y-H-1)) (c : Lip p q) : Addressed H k r y b := by
  have x:=congrArg Prod.fst (axialSource c)
  have z:=congrArg Prod.snd (axialSource c)
  dsimp at x z
  have clock:=starts c
  have endTime:=finishesBy c (k:=k) (time ▸ early)
  have inner:=c.inner
  change 0<c.d ∧ c.d<c.half at inner
  refine ⟨p,q,c,inner.1,inner.2,time ▸ clock,endTime,?_,?_⟩
  · have eq : (p:ℤ)+q=r := by exact_mod_cast time
    omega
  · rcases unit with rfl|rfl <;> simp at place ⊢ <;> omega

/-- Every physical sideward tangent on the upper advancing oblique face
is an inward jet of an addressed smaller axial room, or a downward
boundary jet of the unique unbounded exterior component. -/
theorem everyTangent {H k r : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (pos : 1≤r) (stop : 2*r+1≤2*H)
    (early : r<2^k) (y b : ℤ) (high : 2*(r:ℤ)+1<y) (unit : b= -1 ∨ b=1)
    (live : (((((2*r:ℕ):ℤ)+1,y),(((2*r:ℕ):ℤ),y-b)):Point×Point)∈
      (run (limited H rear A) (2*r+1)).live) :
    (b= -1 ∧ y=(H:ℤ)+1-r) ∨ Addressed H k r y b := by
  have ⟨_,noRoof,lit,prior⟩:=(physicalRecord rear A down back pos stop y (y-b) high (by omega)).mp live
  let v:=y-(H:ℤ)-1
  change pascal r v≠0 at lit
  rcases unit with rfl|rfl
  · have old : pascal (r-1) (-v-1)≠0 := by
      rwa [show -v-1= -(y- -1-H-1) by dsimp [v];ring,ObliqueSocketFacts.flip]
    rcases address pos (z:= -v) (by rwa [ObliqueSocketFacts.flip]) old with wing|⟨p,q,clock,whereAt,⟨c⟩⟩
    · left; exact ⟨rfl,by dsimp [v] at wing;omega⟩
    · right; apply encode (b:= -1) (Or.inr rfl) early clock _ c
      simpa [v] using whereAt
  · have old : pascal (r-1) (v-1)≠0 := by
      rwa [show v-1=y-1-H-1 by dsimp [v];ring]
    rcases address pos lit old with top|⟨p,q,clock,whereAt,⟨c⟩⟩
    · exact (noRoof top).elim
    · right; apply encode (b:=1) (Or.inl rfl) early clock _ c
      simpa [v] using whereAt

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWingFenceFacts
end ObliqueWingFenceFacts
open ObliqueWingFenceFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (fromRoom)

def inWing (p : Point) : Prop := p.1≤2*p.2
def onLip (p : Point) : Prop := p.2=(p.1-1)/2

private theorem ObliqueWingFenceFacts.extreme (r : ℕ) : pascal r (-(r:ℤ))≠0 := by
  have bound : ∀ n : ℕ, ∀ i : ℤ, i < -(n:ℤ) → pascal n i=0 := by
    intro n; induction n with
    | zero => intro i far; change (if i=0 then (1:ZMod 2) else 0)=0;exact if_neg (by omega)
    | succ n ih => intro i far; change pascal n (i-1)+pascal n (i+1)=0;rw [ih _ (by omega),ih _ (by omega),add_zero]
  induction r with
  | zero => decide
  | succ r ih =>
    change pascal r (-((r+1:ℕ):ℤ)-1)+pascal r (-((r+1:ℕ):ℤ)+1)≠0
    rw [bound _ _ (by omega),zero_add,show -((r+1:ℕ):ℤ)+1= -(r:ℤ) by omega];exact ih

/-- If a visible accepted edge touches the unbounded exterior component,
its other end lies on the same side of the outgoing ray or on the ray
itself. This is independent of the evolution deeper in the component. -/
theorem wingRetains {H : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (p q : Point)
    (inside : inWing q) (adj : Adjacent p q)
    (v1 : Visible A (fromRoom H p)) (v2 : Visible A (fromRoom H q))
    (range : 3≤p.1 ∧ p.1≤2*(H:ℤ)) {n : ℕ}
    (edge : mkEdge (fromRoom H p) (fromRoom H q)∈
        accepted (limited H rear A) (n+1) (run (limited H rear A) n)) :
    inWing p ∨ onLip p := by
  by_cases good : inWing p
  · exact Or.inl good
  right
  by_contra fail
  obtain ⟨x,z⟩:=p
  obtain ⟨X,Z⟩:=q
  simp only [inWing,onLip,Adjacent] at inside good fail adj
  have shape : x=2*z+3 ∧ X=x-1 ∧ Z=z+1 := by dsimp at *;omega
  let r:=(z+1).toNat
  have castR : (r:ℤ)=z+1 := Int.toNat_of_nonneg (by dsimp at range;omega)
  have v0 : Visible A (X,(H:ℤ)+1-z) := by
    apply visibleLeft down (p:=fromRoom H (X,Z)) (q:=fromRoom H (x,z)) (by dsimp [fromRoom];omega) _ v2 v1
    dsimp [Adjacent,fromRoom];omega
  have ht : 2*(r:ℤ)=X := by omega
  have cap : A (2*(r:ℤ)+((H:ℤ)+1-z))=true := ht ▸ v0.2
  have source : 2*(r:ℤ)<(H:ℤ)+1-z := by have h:=v0.1;dsimp at h;omega
  have limit : 2*r+1≤2*H := by dsimp at range;omega
  have rp : 1≤r := by dsimp at range;omega
  have coeff : pascal (r-1) ((H:ℤ)+1-z-H-1)≠0 := by
    rw [show (H:ℤ)+1-z-H-1= -((r-1:ℕ):ℤ) by omega];exact extreme _
  have wall:=bothDiagonals rear A down back rp limit ((H:ℤ)+1-z) ((H:ℤ)+1-Z) source
    (Or.inl (by omega)) cap coeff
  have diag : isDiag (mkEdge (fromRoom H (x,z)) (fromRoom H (X,Z)))=true := by
    simp [fromRoom,diag_mk];omega
  have no:=noFuture (k:=2*r+1) edge diag
  apply no
  rw [opp_mk,mk_swap]
  convert wall using 2 <;> apply Prod.ext <;> dsimp [fromRoom] <;> omega

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWingRimFacts
end ObliqueWingRimFacts
open ObliqueWingRimFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (fromRoom)

private theorem ObliqueWingRimFacts.historyIncl (sc : Script) {j t : ℕ} (h : j≤t) : (run sc j).edges⊆(run sc t).edges := by
  induction t,h using Nat.le_induction with
  | base=>exact fun _ he=>he
  | succ _ _ ih=>exact ih.trans Finset.subset_union_left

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
theorem noNorthWestChild (s : Seed) {c : ℤ} (west : s.U+2*s.H ≤ s.V) (t : ℕ) :
    (run (northChild s c) t).live=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ live
  have facts:=Oblique.capturedAxial s.H (by dsimp [Seed.H];positivity) (northMask s c) t p u live
  have gate:=(northGate s c p).mp facts.2.1
  have inner:=facts.1;dsimp [sideInside] at inner;omega

theorem upperMaskChild (s : Seed) (c : ℤ) (same : s.U=s.V) :
    northChild s c=withCuts (axial s.H).walls (axialJets s.H)
      (fun p=>decide ((s.H:ℤ)<p.2 ∧ p.1+p.2<northCut s c)) := by
  unfold northChild;congr 1;funext p
  apply Bool.eq_iff_iff.mpr;rw [northGate];simp [same]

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

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
theorem seedGridU (s : Seed) : 2*s.H∣s.U := by
  refine ⟨s.u,?_⟩;dsimp [Seed.H,Seed.U];rw [pow_succ];ring
theorem seedGridV (s : Seed) : 2*s.H∣s.V := by
  refine ⟨s.v,?_⟩;dsimp [Seed.H,Seed.V];rw [pow_succ];ring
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
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem axialJetsRejected (h : ℕ) (M : Point→Bool)
    (no : ∀t r,r∈axialJets h t → M r.1=false) (t : ℕ) :
    (run (withCuts (axial h).walls (axialJets h) M) t).live=∅ := by
  apply noReturnOfNoJets (t:=0) rfl _ t (by omega)
  intro n _
  have off : ((axialJets h n).filter (fun r=>M r.1))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r m;obtain ⟨j,on⟩:=Finset.mem_filter.mp m
    rw [no n r j] at on;contradiction
  simp [withCuts,off,unoriented]

theorem closedNorth (s : Seed) {c : ℤ} (small : northCut s c≤4) (t : ℕ) :
    (run (northChild s c) t).live=∅ := by
  apply axialJetsRejected
  intro n r m
  apply Bool.eq_false_iff.mpr
  intro gate
  have g:=(northGate s c r.1).mp gate
  unfold axialJets at m;split at m
  · simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> dsimp at g <;>omega
  · simp at m

theorem closedCenterNorth (s : Seed) {c : ℤ} (center : s.U=s.V)
    (small : northCut s c≤2*(s.H:ℤ)+2) (t : ℕ) : (run (northChild s c) t).live=∅ := by
  apply axialJetsRejected
  intro n r m
  apply Bool.eq_false_iff.mpr
  intro gate
  have g:=(northGate s c r.1).mp gate
  unfold axialJets at m;split at m
  · simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> dsimp at g <;>omega
  · simp at m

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
namespace RoomCapacityFacts
end RoomCapacityFacts
open RoomCapacityFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem finiteCapacity (s : Script) (C : Finset Point) (last : ℕ) (empty : s.seeds=∅)
    (jets : ∀n,last<n → s.jetsAt n=∅)
    (cage : ∀n p u,(p,u)∈(run s n).live → p∈C) (T : ℕ) (late : last+C.card<T) :
    (run s T).live=∅ := by
  classical
  by_contra hot
  let window:=Finset.Icc (last+1) T
  have one (n : ℕ) (i : n∈window) : ∃r,r∈(run s n).live := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro cold
    have bounds:=Finset.mem_Icc.mp i
    exact hot (noReturnOfNoJets cold (fun m after=>jets m (by omega)) T bounds.2)
  let pick (n : ℕ) := if i : n∈window then Classical.choose (one n i) else ((0,0) : Point×Point)
  have on {n : ℕ} (i : n∈window) : pick n∈(run s n).live := by
    simp [pick,i,Classical.choose_spec (one n i)]
  have count:=Finset.card_le_card_of_injOn (s:=window) (t:=C) (fun n=>(pick n).1)
    (fun n i=>cage _ _ _ (on i)) (by
      intro a ha b hb eq
      change (pick a).1=(pick b).1 at eq
      have first:=atMostBirth (liveOld empty (on ha)) (p:=(pick a).1)
        (show ((pick a).1,(pick b).2)∈(run s b).live by rw [eq];exact on hb)
      have second:=atMostBirth (liveOld empty (on hb)) (p:=(pick b).1)
        (show ((pick b).1,(pick a).2)∈(run s a).live by rw [←eq];exact on ha)
      omega)
  dsimp [window] at count
  rw [Nat.card_Icc] at count
  omega

private noncomputable def RoomCapacityFacts.box (H : ℕ) : Finset Point :=
  Finset.Icc (0:ℤ) (2*(H:ℤ)) ×ˢ Finset.Icc (0:ℤ) (2*(H:ℤ))

private theorem RoomCapacityFacts.boxCard (H : ℕ) : (box H).card=(2*H+1)^2 := by
  simp [box,Int.card_Icc,pow_two];norm_cast

theorem axialCapacity (H : ℕ) (hp : 0<H) (M : Point→Bool) (t : ℕ)
    (late : 2*H+(2*H+1)^2<t) :
    (run (withCuts (axial H).walls (axialJets H) M) t).live=∅ := by
  apply finiteCapacity _ (box H) (2*H) rfl _ _ t (by rwa [boxCard])
  · intro n lt;simp [withCuts,unoriented,axialJets,show ¬n≤2*H by omega]
  · intro n p u m
    have fact:=(Oblique.capturedAxial H hp M n p u m).1
    simp only [box,Finset.mem_product,Finset.mem_Icc];dsimp [sideInside] at fact;omega

theorem obliqueCapacity (H : ℕ) (hp : 0<H) (A : ℤ→Bool) (t : ℕ)
    (late : 2*H+(2*H+1)^2<t) : (run (Oblique.limited H (obRear H) A) t).live=∅ := by
  apply finiteCapacity _ (box H) (2*H) rfl _ _ t (by rwa [boxCard])
  · intro n lt;simp [Oblique.limited,withCuts,unoriented,obJets,show ¬n≤2*H by omega]
  · intro n p u m
    have fact:=Oblique.nativeEnclosure hp A n p u m
    simp only [box,Finset.mem_product,Finset.mem_Icc];dsimp [obInside] at fact;omega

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

theorem emptySlantCut (h : ℕ) (c : ℤ) (stop : c≤(h:ℤ)+3) (t : ℕ) :
    (run (obliqueCut h (obRear h) c) t).live=∅ := by
  apply noReturnOfNoJets (t:=0) rfl _ t (by omega)
  intro n _
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e m;obtain ⟨⟨p,q⟩,both,_⟩:=Finset.mem_image.mp m
  obtain ⟨j,on⟩:=Finset.mem_filter.mp both
  change (p,q)∈obJets h n at j
  change decide (p.1+p.2<c)=true at on
  have m:=of_decide_eq_true on;have eq:=obJetBounds j;omega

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
namespace ToothpickGrowth.Room.Frozen.CornerReplay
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
end ToothpickGrowth.Room.Frozen.CornerReplay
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
      apply Finset.mem_biUnion.mpr; refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),?_⟩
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
  apply Finset.mem_biUnion.mpr; refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases row with a|b
  · left; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] <;> omega
  · right; congr 1 <;> apply Prod.ext <;> dsimp [sideLip] <;> omega

private theorem HullGeometryFacts.subVertices {S T : Finset Edge} (inc : S⊆T) {p} (m : p∈vertices S) : p∈vertices T := by
  obtain ⟨e,h,ep⟩ := Finset.mem_biUnion.mp m; exact Finset.mem_biUnion.mpr ⟨e,inc h,ep⟩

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
    apply Finset.mem_biUnion.mpr; refine ⟨i,Finset.mem_range.mpr idx,?_⟩
    dsimp only; split <;> exact Finset.mem_insert_self ..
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
    · exact Or.inl (subVertices Finset.subset_union_right site)
    · exact Or.inr ⟨block.1,Finset.mem_union_right _ block.2⟩
  · have low : vRank H q≤2 := by dsimp [vInside] at outer; omega
    have flip : Adjacent q p := by unfold Adjacent at *; omega
    obtain ⟨band,rank1,rank2,except⟩ := axialNoEntry H q p low inner.1 span flip
    have strict : 0<q.2 ∧ q.2<2*(H:ℤ) := by dsimp [vRank] at rank1; omega
    exact Or.inl (subVertices Finset.subset_union_left (vRearSite strict (by omega)))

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
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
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
      obtain ⟨ed,m,ep⟩ := Finset.mem_biUnion.mp old
      exact Finset.mem_biUnion.mpr ⟨ed,wallsRemain _ _ m,ep⟩
    have permitted := (Finset.mem_filter.mp (Finset.mem_filter.mp add).1)
    rcases Finset.mem_union.mp permitted.1 with dynamic|jet
    · obtain ⟨⟨p,z⟩,live,m⟩ := Finset.mem_biUnion.mp dynamic
      obtain ⟨b,_,eq⟩ := Finset.mem_image.mp m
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
    · obtain ⟨⟨p,v⟩,inlet,eq⟩ := Finset.mem_image.mp jet
      obtain ⟨wall,inside⟩ := feed H (t+1) vee inlet
      rcases segment eq with ⟨rfl,_⟩|⟨_,rfl⟩
      · obtain ⟨ed,m,ep⟩ := Finset.mem_biUnion.mp wall
        exact (absent (seen (Finset.mem_biUnion.mpr ⟨ed,Finset.mem_union_right _ m,ep⟩))).elim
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
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

theorem currentSubset (s : Script) (t n : ℕ) : (run s t).edges⊆(run s (t+n)).edges := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans Finset.subset_union_left
end ToothpickGrowth.Room.Frozen.Horizontal.Forward
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

def unchart (H : ℕ) (s : Seed) (p : Point) : Point :=
  (p.1-2*s.r,p.2-(H:ℤ)-1-s.y)

@[simp] theorem unchartChart (H : ℕ) (s : Seed) (p : Point) : unchart H s (chart H s p)=p := by
  apply Prod.ext <;> dsimp [unchart,chart] <;> ring

@[simp] theorem chartUnchart (H : ℕ) (s : Seed) (p : Point) : chart H s (unchart H s p)=p := by
  apply Prod.ext <;> dsimp [unchart,chart] <;> ring

def childInterior (H : ℕ) (s : Seed) (A : ℤ → Bool) (p : Point) : Prop :=
  Visible A p ∧ sideInside (2*s.H) (unchart H s p)

def childOffset (H : ℕ) (s : Seed) : Point := (2*(s.r:ℤ),(H:ℤ)+1+s.y)

theorem axialChart (H : ℕ) (s : Seed) (p : Point) : Shift.put (childOffset H s) p=chart H s p := rfl

/-- The same child has each sum cutoff in the form consumed by the
axial stream theorems. The mirror test is performed on the emitting
point as required by the physical rule. -/
def axialPocket (H : ℕ) (s : Seed) (A : ℤ → Bool) : Script :=
  withCuts (axial s.H).walls (axialJets s.H) fun p=>
    decide ((chart H s p).1<(chart H s p).2) && A ((chart H s p).1+(chart H s p).2)

theorem exactPocketCaps {H : ℕ} (s : Seed) (c : ℤ) :
    axialPocket H s (fun a=>decide (a<c))=
      axialCut s.H (axialRear s.H) (c-2*s.r-H-1-s.y) ((H:ℤ)+1+s.y+2*s.H-2*s.r) := by
  have sel : (fun p : Point=> decide ((chart H s p).1<(chart H s p).2) &&
      decide ((chart H s p).1+(chart H s p).2<c))=
    (fun p : Point=>decide (p.1+p.2<c-2*s.r-H-1-s.y ∧
        p.1+2*(s.H:ℤ)-p.2<(H:ℤ)+1+s.y+2*s.H-2*s.r)) := by
    funext p
    have mirror : (chart H s p).1<(chart H s p).2 ↔
        p.1+2*(s.H:ℤ)-p.2<(H:ℤ)+1+s.y+2*s.H-2*s.r := by dsimp [chart];omega
    have far : (chart H s p).1+(chart H s p).2<c ↔ p.1+p.2<c-2*s.r-H-1-s.y := by
      dsimp [chart];omega
    by_cases m : (chart H s p).1<(chart H s p).2
    · have m' := mirror.mp m
      by_cases f : (chart H s p).1+(chart H s p).2<c
      · simp [m,f,m',far.mp f]
      · simp [m,f,m'] <;> dsimp [chart] at f <;> omega
    · have m' := fun v=>m (mirror.mpr v)
      simp [m] <;> dsimp [chart] at m <;> omega
  rw [axialPocket,axialCut,sel];rfl

def placedPocket (H : ℕ) (s : Seed) (A : ℤ → Bool) : Script := Shift.script (childOffset H s) (axialPocket H s A)

theorem localAdmit (H : ℕ) (s : Seed) (A : ℤ → Bool) (p : Point) :
    (placedPocket H s A).allowed p=true ↔ Visible A p := by
  have f : chart H s (Shift.pull (childOffset H s) p)=p := by
    rw [←axialChart,Shift.putPull]
  change (decide (_<_) && A _) = true ↔ _
  rw [f];simp [Visible]

theorem localTrajectory (H : ℕ) (s : Seed) (A : ℤ → Bool) (t : ℕ) :
    run (placedPocket H s A) t=Shift.state (childOffset H s) (run (axialPocket H s A) t) :=
  Shift.runImage _ _ _

end ToothpickGrowth.Room.Frozen.Oblique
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

namespace ToothpickGrowth.DiamondPortal.East
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary

abbrev room (h : ℕ) (P : Point→Bool) := withCuts (Frozen.axial h).walls (axialJets h) P

def upperMask (c : ℤ) (p : Point) := decide (p.1+p.2<c)
end ToothpickGrowth.DiamondPortal.East
end

section

namespace ToothpickGrowth.DiamondPortal
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Primary
def longitudinal (C : ℤ) (p : Point) : Bool := decide (p.1+p.2<C)
end ToothpickGrowth.DiamondPortal
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Frozen.Mirror
/-- A fresh upper point has an upper predecessor whenever the old sites
and live records are mirror-symmetric and axis tips are sterile. The only
possible crossing from the strict lower half is a unit swap, whose target
is already occupied. -/
theorem freshUpperOrigin {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool) {p q}
    (live : (q,p)∈(run (limited H rear A) (t+1)).live)
    (upper : q.1<q.2) (axis : NoAxis (run (limited H rear A) t).live)
    (sym : Edges (run (limited H rear A) t).edges) :
    p.1<p.2 := by
  have near := ((runInvariant (limitedFamily H rear A) (t+1)).active _ _ live).timed.1
  have ⟨_,a⟩:=sourceOfFresh rear A live
  have neq : p.1≠p.2 := by
    rcases a with nozzle|⟨v,h,_⟩
    · unfold obJets at nozzle
      split at nozzle
      next clock =>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at nozzle
        rcases nozzle with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip] <;> omega
      next => simp at nozzle
    · exact axis _ _ h
  by_contra notUpper
  have flipped : q=p.swap := by apply Prod.ext <;> dsimp [Adjacent] at near ⊢ <;> omega
  have prev : p∈vertices (run (limited H rear A) t).edges := by
    rcases a with jet|⟨v,l,_⟩
    · obtain ⟨e,wall,site⟩:=Finset.mem_biUnion.mp (nozzleOld jet)
      exact Finset.mem_biUnion.mpr ⟨e,(runInvariant (limitedFamily H rear A) t).walls (Finset.mem_union_right _ wall),site⟩
    · exact ((runInvariant (limitedFamily H rear A) t).active _ _ l).reached
  apply (memArrivals.mp live).1
  rw [flipped];exact (sym.vertex _).mpr prev

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueBirthCoverageFacts
end ObliqueBirthCoverageFacts
open ObliqueBirthCoverageFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Frozen.Mirror

/-- A diagonal shadow of an edge strictly above the mirror may touch
the mirror but never has an endpoint below it. -/
theorem aboveShadow {p q : Point} (near : Adjacent p q)
    (left : p.1<q.2) (right : q.1<p.2) : p.1≤p.2 ∧ q.1≤q.2 := by
  dsimp [Adjacent] at near;omega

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

theorem cutSymmetric (w : ℕ) (P : Point → Bool) (symm : ∀ p, P p.swap = P p) :
    Symmetric (cutRoom w P) :=
  ⟨(canonicalRear w).union (canonicalRoofs w), fun n => ((obliqueInlets w n).keep P symm).edges,
    by intro p u m; simp [cutRoom] at m, symm, by intros; rfl⟩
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

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWingEntryFacts
end ObliqueWingEntryFacts
open ObliqueWingEntryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Oblique (fromRoom)
private theorem ObliqueWingEntryFacts.undo (H : ℕ) (p : Point) : fromRoom H (fromRoom H p)=p := by apply Prod.ext <;> dsimp [fromRoom] <;> omega
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueDepartureFacts
end ObliqueDepartureFacts
open ObliqueDepartureFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.Room.Oblique (fromRoom)

def InPocket (H k : ℕ) (p : Point) : Prop :=
  ∃ s : Seed, 2 ≤ s.H ∧ s.r+s.H≤2^k ∧ sideInside (2*s.H) (unchart H s p)

private theorem ObliqueDepartureFacts.addressPocket {H k r : ℕ} {y b : ℤ} (unit : b=1 ∨ b= -1)
    (loc : Addressed H k r y b) : InPocket H k (2*(r:ℤ)+1,y+b) := by
  obtain ⟨p,q,c,dpos,dsmall,time,finish,_,atY⟩:=loc
  let s : Seed:=⟨c.h,c.u,c.v,c.seed⟩
  let v : Seed:=⟨c.h,c.v,c.u,cellSwap _ _ ▸ c.seed⟩
  have hs : s.H=c.half := rfl
  have hv : v.H=c.half := rfl
  have rs : s.r=c.start := by dsimp [s,Seed.r,Seed.U,Seed.V,Seed.H,Lip.start,Lip.half];rw [pow_succ];ring
  have rv : v.r=c.start := by dsimp [v,Seed.r,Seed.U,Seed.V,Seed.H,Lip.start,Lip.half];rw [pow_succ];ring
  have ys : s.y=c.axisBase.2 := by dsimp [s,Seed.y,Seed.U,Seed.V,Seed.H,Lip.axisBase,Lip.half];push_cast;rw [pow_succ];ring
  have yv : v.y= -c.axisBase.2-2*c.half := by dsimp [v,Seed.y,Seed.U,Seed.V,Seed.H,Lip.axisBase,Lip.half];push_cast;rw [pow_succ];ring
  have rt : (r:ℤ)=c.start+c.d := by exact_mod_cast time
  rcases unit with rfl|rfl
  · refine ⟨s,by omega,by omega,?_⟩
    dsimp [sideInside,unchart];rw [hs,rs,ys];omega
  · refine ⟨v,by omega,by omega,?_⟩
    dsimp [sideInside,unchart];rw [hv,rv,yv];omega

/-- A non-forward branch of any real positive-half leading record is
either the sole exterior stream's inlet or strictly inside an addressed
bounded child. Both alternatives include orientation of the departure. -/
theorem frontDeparture {H k t : ℕ} (rear : Finset Edge) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (stop : t≤2*H) (early : t/2<2^k)
    {p u q : Point} (hot : (p,u)∈(run (limited H rear A) t).live)
    (front : p.1=t) (upper : p.1<p.2) (delay : q.1≤(t:ℤ))
    (turn : (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2)) :
    inWing (fromRoom H q) ∨ InPocket H k q := by
  have fam:=limitedFamily H rear A
  have head:=headed fam hot front upper
  have near:=((runInvariant fam t).active _ _ hot).timed.1
  let b:=p.2-u.2
  have geom : t%2=1 ∧ (b= -1 ∨ b=1) ∧ q.1=p.1 ∧ q.2=p.2+b := by
    change (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,b) at turn
    rw [head.1] at turn
    by_cases v : b=0
    · rw [v] at turn;simp [branchDirs] at turn;omega
    · have odd : t%2=1 := by dsimp [b] at v; have h:=head.2.1;omega
      have sign : b= -1 ∨ b=1 := by dsimp [b,Adjacent] at *;omega
      simp [branchDirs,v] at turn
      exact ⟨odd,sign,by omega,by omega⟩
  let r:=t/2
  have tm : 2*r+1=t := by dsimp [r];omega
  have ct : ((2*r:ℕ):ℤ)+1=(t:ℤ) := by omega
  have eqp : p=(((2*r:ℕ):ℤ)+1,p.2) := Prod.ext (by omega) rfl
  have equ : u=(((2*r:ℕ):ℤ),p.2-b) := Prod.ext (by omega) (by dsimp [b];omega)
  have pos : 1≤r := by
    by_contra no
    have one : t=1 := by omega
    have van : ¬Hot (limited H rear A) 1 p := by simp [Hot,run,initial,advance,limited,withCuts,accepted,free,offers,arrivals,vertices,unoriented,obJets]
    exact van ⟨u,one ▸ hot⟩
  have frontRec : (((((2*r:ℕ):ℤ)+1,p.2),(((2*r:ℕ):ℤ),p.2-b)):Point×Point)∈(run (limited H rear A) (2*r+1)).live := by
    rw [tm,←eqp,←equ];exact hot
  have nextPt : q=(2*(r:ℤ)+1,p.2+b) := Prod.ext (by omega) geom.2.2.2
  rcases everyTangent rear A down back pos (tm ▸ stop) early p.2 b (by omega) geom.2.1 frontRec with exterior|interior
  · left;rw [nextPt];dsimp [inWing,fromRoom];omega
  · right;rw [nextPt];exact addressPocket geom.2.1.symm interior

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueAllWakesFacts
end ObliqueAllWakesFacts
open ObliqueAllWakesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.Room.Oblique (fromRoom)

private theorem ObliqueAllWakesFacts.recoverRoom (H : ℕ) (p : Point) : fromRoom H (fromRoom H p)=p := by
  apply Prod.ext <;> dsimp [fromRoom] <;> omega

private theorem ObliqueAllWakesFacts.jetAtFront {H t : ℕ} {p q : Point} (up : p.1<p.2) (j : (p,q)∈obJets H (t+1)) :
    q.1=(t:ℤ)+1 := by
  unfold obJets at j;split at j
  next clock =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at j
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip,Prod.swap] at * <;> omega
  next => simp at j
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWatchedWallsFacts
end ObliqueWatchedWallsFacts
open ObliqueWatchedWallsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay

def childWatch (H : ℕ) (s : Seed) (A : ℤ → Bool) (e : Edge) : Prop :=
  Watch (childInterior H s A) (Visible A) (placedPocket H s A).walls e

private theorem ObliqueWatchedWallsFacts.wallEnds {H : ℕ} {s : Seed} {A : ℤ → Bool} {e}
    (hit : e∈(placedPocket H s A).walls) :
    sideVertex (2*s.H) (unchart H s e.1) ∧ sideVertex (2*s.H) (unchart H s e.2) := by
  obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hit
  obtain ⟨a,b,eq,aa,bb,_⟩:=sideWallEvidence s hf
  rw [←eq,Shift.edgeMk,axialChart,axialChart]
  rcases mk_cases (chart H s a) (chart H s b) with h|h <;> rw [h] <;> simpa only [unchartChart] using (by first | exact And.intro aa bb | exact And.intro bb aa)

private theorem ObliqueWatchedWallsFacts.disjoint (h : ℤ) (p : Point) (inside : sideInside h p) (rim : sideVertex h p) : False := by
  dsimp [sideInside,sideVertex] at inside rim;omega

theorem noChildWallAt {H : ℕ} {s : Seed} {A : ℤ → Bool} {p e}
    (inside : childInterior H s A p) (endpt : touches e p) : e∉(placedPocket H s A).walls := by
  intro hit
  rcases endpt with edge|edge
  · exact disjoint _ _ inside.2 (edge ▸ (wallEnds hit).1)
  · exact disjoint _ _ inside.2 (edge ▸ (wallEnds hit).2)
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay

/-- All vertices of the local axial triangle are at or below height
H+1+s.r. If the chamber has already opened, every visible rim source
has its successor column at or before the last oblique clock. -/
theorem visibleWallTime {H : ℕ} (s : Seed) {a b : Point}
    (wall : sideDiagonal (2*s.H) a b) (upper : (chart H s a).1<(chart H s a).2)
    (opened : s.r<H) : (chart H s b).1≤2*(H:ℤ) := by
  have yy : a.2≤2*(s.H:ℤ) := by dsimp [sideDiagonal] at wall;omega
  have dx : b.1=a.1+1 := by dsimp [sideDiagonal] at wall;omega
  have bounds : s.y+2*(s.H:ℤ) ≤ s.r := by dsimp [Seed.y,Seed.r];push_cast;omega
  dsimp [chart] at upper ⊢;omega
theorem wideWatchCannotCross {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed)
    (opened : s.r<H) {e : Edge} (watch : childWatch H s A e)
    (add : e∈accepted (limited H rear A) (t+1) (run (limited H rear A) t))
    (dia : isDiag e=true) : oppDiag e∉(placedPocket H s A).walls := by
  intro fixed
  obtain ⟨f,hf,id⟩:=Finset.mem_image.mp fixed
  have dg : isDiag f=true := by
    rw [←Shift.diag (childOffset H s) f,id];exact opposite_is_diagonal dia
  obtain ⟨x,y,loc,se⟩:=axialWallShape hf dg
  rw [←loc,Shift.edgeMk,axialChart,axialChart] at id
  have srcX : x.1≤y.1 := by unfold sideDiagonal at se;omega
  have endX : y.1≤2*(s.H:ℤ)+1 := by unfold sideDiagonal at se;omega
  let P:=chart H s x
  let Q:=chart H s y
  have visible : Visible A P := by
    rcases watch.2.2 with direct|shadow
    · have repr : mkEdge e.1 e.2=e := watch.1
      have other : mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)=oppDiag e := by rw [←opp_mk,repr]
      rcases in_mk_edge (id.trans other.symm) with ⟨o,z⟩|⟨o,z⟩
      · change P=_ at o;change Q=_ at z
        have order : P.1≤Q.1 := by dsimp [P,Q,chart];omega
        rw [o,z] at order
        rw [o];exact ⟨by have h:=direct.2.1.1;omega,down (by omega) direct.2.1.2⟩
      · change P=_ at o;change Q=_ at z
        have order : P.1≤Q.1 := by dsimp [P,Q,chart];omega
        rw [o,z] at order
        rw [o];exact ⟨by have h:=direct.1.1;omega,down (by omega) direct.1.2⟩
    · have intr:=shadow.2.2.2
      rcases intr with ai|bi
      · exact (noChildWallAt ai (Or.inl rfl) fixed).elim
      · exact (noChildWallAt bi (Or.inr rfl) fixed).elim
  have due:=visibleWallTime s se visible.1 opened
  obtain ⟨n,_,installed⟩:=wallBorn rear A down back s se visible.1 visible.2 due
  rw [id] at installed
  have repr : mkEdge e.1 e.2=e := watch.1
  have asMk : mkEdge e.1 e.2∈accepted (limited H rear A) (t+1) (run (limited H rear A) t) := by rwa [repr]
  have actual := noFuture (k:=n) asMk (by rwa [repr])
  exact actual (by rwa [repr])

theorem wideInitiallyVacant {H : ℕ} (rear : Finset Edge) (A : ℤ→Bool)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) {p}
    (inside : sideInside (2*s.H) p) (above : (chart H s p).1≤(chart H s p).2)
    (opened : s.r<H) :
    chart H s p∉vertices (run (limited H rear A) (2*s.r)).edges := by
  have geom:=inside
  dsimp [sideInside] at geom
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have rp : 0 < s.r := by dsimp [Seed.r,Seed.H];positivity
  have later : ¬within (2*s.r) (chart H s p) := by
    dsimp [within,chart] at above ⊢;omega
  intro old
  have static:=(frontEmpty (limitedFamily H rear A) later).mp old
  obtain ⟨e,edge,site⟩:=Finset.mem_biUnion.mp static
  have selected (E : Finset Edge) (hit : e∈E) : chart H s p∈vertices E := Finset.mem_biUnion.mpr ⟨_,hit,site⟩
  rcases Finset.mem_union.mp edge with r|f
  · have forbidden:=back _ (selected _ r)
    dsimp [backSite,chart,Seed.r,Seed.y] at forbidden
    dsimp [chart,Seed.r,Seed.y] at above
    omega
  · have forbidden:=staticRoof (selected _ f)
    dsimp [frontSite,chart,Seed.r,Seed.y] at forbidden
    dsimp [chart,Seed.r,Seed.y] at above
    omega

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueNativeFrontFacts
end ObliqueNativeFrontFacts
open ObliqueNativeFrontFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.Room.Oblique (axialWave forcedPascal)

def nativeChart (H : ℕ) (p : Point) : Point := (p.1-1,p.2-H-1)

private theorem ObliqueNativeFrontFacts.liveBit {s : ℕ} {w : ℤ} (lit : axialWave s w≠0) : pascal s (w-1)≠0 := by
  have span:=waveRange lit
  rwa [forcedPascal,if_neg (show w≠(s:ℤ)+1 by omega),add_zero] at lit

/-- Every visible physical front receipt lifts to the native east-front
receipt in the shifted chart. This reuses the native boundary-entry
analysis, including the two-parent cancellation on an axial child's rear. -/
theorem recordInNative {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (late : 3≤t) (stop : t≤2*H)
    {y : ℤ} (high : (t:ℤ)<y) {u} (live : (((t:ℤ),y),u)∈(run (limited H rear A) t).live) :
    (nativeChart H ((t:ℤ),y),nativeChart H u)∈(nativeState (t-1)).live := by
  let v:=y-(H:ℤ)-1
  let z:=u.2-(H:ℤ)-1
  let a:=t-2
  have pos : 1≤a := by dsimp [a];omega
  have clock : a+1=t-1 := by dsimp [a];omega
  have head:=headed (limitedFamily H rear A) live rfl high
  have xx : u.1=(t:ℤ)-1 := by have h:=head.1;dsimp at h;omega
  have cur:=liveBit ((physicalFace H rear A down back (by omega) stop y high).mp ⟨u,live⟩).2
  have prev : pascal (a/2) z≠0 := by
    by_cases even : t%2=0
    · have vert:=head.2.1 even;dsimp at vert
      change pascal (a/2) (u.2-H-1)≠0
      rw [show u.2=y by omega,show a/2=(t-1)/2 by dsimp [a];omega];exact cur
    · let r:=t/2
      have time : 2*r+1=t := by dsimp [r];omega
      have c0 : ((2*r:ℕ):ℤ)+1=(t:ℤ) := by omega
      have u0 : u=(((2*r:ℕ):ℤ),u.2) := Prod.ext (by omega) rfl
      have live' : (((((2*r:ℕ):ℤ)+1,y),(((2*r:ℕ):ℤ),u.2)):Point×Point)∈(run (limited H rear A) (2*r+1)).live := by
        rwa [time,c0,←u0]
      have h:=coefficientsOfRecord rear A down back (r:=r) (by dsimp [r];omega) (time ▸ stop) y u.2
        (by dsimp [r];omega) live'
      rw [show a/2=r-1 by dsimp [a,r];omega];exact h.2
  have parity : if a%2=0 then v=z else v=z-1 ∨ v=z+1 := by
    dsimp [a,v,z]
    have abs:=((runInvariant (limitedFamily H rear A) t).active _ _ live).timed.1
    dsimp [Adjacent] at abs
    split
    · have dy:=head.2.1 (by omega);dsimp at dy;omega
    · have dy:=head.2.2 (by omega);dsimp at dy;omega
  have near : ((a:ℤ),z)∈neighbors (structureAt (a+1)) ((a:ℤ)+1,v) := by
    rw [column_neighbors pos]
    exact ⟨z,rfl,(columnLeaf_iff_bit (fun _ h=>column_neighbors h) pos z).mpr prev,parity⟩
  have deg : (neighbors (structureAt (t-1)) (((t-1:ℕ):ℤ),v)).card=1 :=
    (columnLeaf_iff_bit (fun _ h=>column_neighbors h) (by omega) v).mpr cur
  have source : nativeChart H ((t:ℤ),y)=(((t-1:ℕ):ℤ),v) := by apply Prod.ext <;> dsimp [nativeChart,v] <;> omega
  have old : nativeChart H u=((a:ℤ),z) := by apply Prod.ext <;> dsimp [nativeChart,z,a] <;> omega
  have neigh : ((a:ℤ),z)∈neighbors (structureAt (t-1)) (((t-1:ℕ):ℤ),v) := by
    rw [←clock,Nat.cast_succ];exact near
  rw [nativeLive,source,old]
  refine ⟨mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨_,neigh⟩,?_,deg⟩,neigh⟩
  intro seen
  have b:=(vertex_bound seen).1
  dsimp at b;omega

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueEntryNowFacts
end ObliqueEntryNowFacts
open ObliqueEntryNowFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

private theorem ObliqueEntryNowFacts.seated (H : ℕ) (s : Seed) (p : Point) :
    nativeChart H (chart H s p)=s.translate p := by
  apply Prod.ext <;> dsimp [nativeChart,chart,Seed.translate] <;> ring

private theorem ObliqueEntryNowFacts.monotone (sc : Script) {a b : ℕ} (le : a≤b) : (run sc a).edges⊆(run sc b).edges := by
  induction b,le using Nat.le_induction with
  | base => exact fun _ h=>h
  | succ t _ ih => exact ih.trans Finset.subset_union_left

/-- A visible live record on a bounded child's rim can emit only at the
rim's earliest column clock, for every capped parent. -/
theorem rimClock {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) {p : Point}
    (rim : sideVertex (2*s.H) p) (vis : Visible A (chart H s p)) (endT : t≤2*H)
    {u} (hot : (chart H s p,u)∈(run (limited H rear A) t).live) : (chart H s p).1=(t:ℤ) := by
  let sc:=limited H rear A
  have fam:=limitedFamily H rear A
  have causal:=((runInvariant fam t).active _ _ hot).early
  have upper:=vis.1
  unfold within at causal
  have range : (chart H s p).1≤(t:ℤ) := by omega
  obtain ⟨n,clock,seen⟩:=rimBorn rear A down back s rim vis.1 vis.2 (by omega)
  cases t with
  | zero => simp [run,initial,fam.blank] at hot
  | succ t =>
    by_contra wrong
    have le : n≤t := by omega
    obtain ⟨e,old,site⟩:=Finset.mem_biUnion.mp seen
    exact (memArrivals.mp hot).1 (Finset.mem_biUnion.mpr ⟨e,monotone sc le old,site⟩)

/-- All genuine physical turns from this child's rim into its strict
interior are exactly among its scripted axial nozzles. The incoming
orientation and its two-neighbor cancellations are transferred to the
already checked native Pascal rim in the translated coordinate system. -/
theorem entrantJet {H t : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) {p q u : Point}
    (rim : sideVertex (2*s.H) p) (inside : sideInside (2*s.H) q)
    (vis : Visible A (chart H s p)) (stop : 2*s.r+t≤2*H)
    (hot : (chart H s p,u)∈(run (limited H rear A) (2*s.r+t)).live)
    (turn : ((chart H s q).1-(chart H s p).1,(chart H s q).2-(chart H s p).2)∈
      branchDirs ((chart H s p).1-u.1,(chart H s p).2-u.2)) : (p,q)∈axialJets s.H (t+1) := by
  let n:=2*s.r+t
  have rp : 0 < s.r := by dsimp [Seed.r,Seed.H];positivity
  have clock:=rimClock rear A down back s rim vis stop hot
  change (chart H s p).1=(n:ℤ) at clock
  have eq : chart H s p=((n:ℤ),(chart H s p).2) := Prod.ext clock rfl
  have front := eq ▸ hot
  have high : (n:ℤ)<(chart H s p).2 := clock ▸ vis.1
  have late : 3≤n := by
    by_contra short
    have two : n=2 := by dsimp [n] at *;omega
    have f:=physicalFace H rear A down back (t:=n) (by omega) stop _ high
    have hz:=(f.mp ⟨u,front⟩).2
    rw [two] at hz
    exact hz rfl
  have member:=recordInNative rear A down back late stop high front
  have nativeTime : n-1=s.start+t := by dsimp [n,Seed.start];omega
  rw [←eq,seated,nativeTime,nativeLive] at member
  apply sideEntry s rim member.1 _ inside
  refine ⟨(mem_freshLeaves.mp member.1).2.2,nativeChart H u,member.2,
    ((s.translate q).1-(s.translate p).1,(s.translate q).2-(s.translate p).2),?_,?_⟩
  · change ((s.translate q).1-(s.translate p).1,(s.translate q).2-(s.translate p).2)∈_
    have dd : ((s.translate p).1-(nativeChart H u).1,(s.translate p).2-(nativeChart H u).2)=
        ((chart H s p).1-u.1,(chart H s p).2-u.2) := by
      apply Prod.ext <;> dsimp [Seed.translate,chart,nativeChart] <;> ring
    have de : ((s.translate q).1-(s.translate p).1,(s.translate q).2-(s.translate p).2)=
        ((chart H s q).1-(chart H s p).1,(chart H s q).2-(chart H s p).2) := by
      apply Prod.ext <;> dsimp [Seed.translate,chart] <;> ring
    rwa [dd,de]
  · apply Prod.ext <;> dsimp <;> omega

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- At local stage d, both referenced Pascal row pairs really install the
specified directed inlet. Reflection of the child chart selects the
opposite axial roof. Parent-source masking is explicit in `cap`. -/
theorem socketRecord {H d : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) (pos : 0<d) (small : d<s.H)
    (b y : ℤ) (whereAt : b=1 ∧ y=(H:ℤ)+1+s.y+d ∨
      b= -1 ∧ y=(H:ℤ)+1+s.y+2*s.H-d)
    (hi : 2*((s.r+d:ℕ):ℤ)+1<y) (time : 2*(s.r+d)+1≤2*H)
    (cap : A (2*((s.r+d:ℕ):ℤ)+1+y)=true) :
    (((((2*(s.r+d):ℕ):ℤ)+1,y),(((2*(s.r+d):ℕ):ℤ),y-b)):Point×Point)∈
      (run (limited H rear A) (2*(s.r+d)+1)).live := by
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have rp : 1 ≤ s.r+d := by dsimp [Seed.r];omega
  have current:=lipRows s d small
  have previous:=lipRows s (d-1) (by omega)
  have older : s.r+d-1=s.r+(d-1) := by omega
  apply (physicalRecord rear A down back rp time y (y-b) hi (by rcases whereAt with ⟨h,_⟩|⟨h,_⟩ <;> omega)).mpr
  refine ⟨cap,?_,?_,?_⟩
  · rcases whereAt with ⟨_,h⟩|⟨_,h⟩ <;> dsimp [Seed.y,Seed.r] at h ⊢ <;> omega
  · rcases whereAt with ⟨_,h⟩|⟨_,h⟩
    · rw [show y-(H:ℤ)-1=s.y+d by omega];exact current.1
    · rw [show y-(H:ℤ)-1=s.y+2*s.H-d by omega];exact current.2
  · rw [older]
    rcases whereAt with ⟨h,k⟩|⟨h,k⟩
    · rw [show y-b-H-1=s.y+((d-1:ℕ):ℤ) by omega];exact previous.1
    · rw [show y-b-H-1=s.y+2*s.H-((d-1:ℕ):ℤ) by omega];exact previous.2

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- The physical upper outer-roof nozzle never enters a bounded child
of the upper Pascal gasket. A child's only inlet therefore comes from
an endogenous Pascal rim receipt. -/
theorem outerNozzleMiss {H n : ℕ} (s : Seed) {p q : Point} (upper : p.1<p.2)
    (nozzle : (p,q)∈obJets H n) :
    ¬sideInside (2*s.H) (unchart H s p) ∧ ¬sideInside (2*s.H) (unchart H s q) := by
  unfold obJets at nozzle
  split at nozzle
  next clock =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at nozzle
    rcases nozzle with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      dsimp [sideInside,unchart,obLip,Seed.r,Seed.y] at * <;> omega
  next => simp at nozzle

/-- Every scheduled tangent in a placed child has a matching actual
offered edge of the oblique parent. Cancelling arrivals at its target
have no effect on this assertion. -/
theorem physicalChildOffer {H k : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) (time : 2*s.r+k≤2*H) {e : Edge}
    (jet : e∈(placedPocket H s A).jetsAt (k+1)) :
    e∈offers (limited H rear A) (2*s.r+k+1) (run (limited H rear A) (2*s.r+k)) := by
  obtain ⟨f,local',rfl⟩:=Finset.mem_image.mp jet
  obtain ⟨⟨p,q⟩,masked,rfl⟩:=Finset.mem_image.mp local'
  obtain ⟨socket,valid⟩:=Finset.mem_filter.mp masked
  change (decide ((chart H s p).1<(chart H s p).2) && A ((chart H s p).1+(chart H s p).2))=true at valid
  rw [Bool.and_eq_true] at valid
  obtain ⟨hi,yes⟩:=valid
  have high:= of_decide_eq_true hi
  rw [Shift.edgeMk,axialChart,axialChart]
  unfold axialJets at socket
  split at socket
  next mode =>
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at socket
    let d:=(k+1)/2-1
    have dI : 0<d ∧ d<s.H := by dsimp [d];omega
    have clk : k=2*d+1 := by dsimp [d];omega
    let r:=s.r+d
    have global : 2*r+1=2*s.r+k := by dsimp [r];omega
    have tell (b : ℤ) (xy : (chart H s p).1=2*(r:ℤ)+1)
        (which : b=1 ∧ (chart H s p).2=(H:ℤ)+1+s.y+d ∨
          b= -1 ∧ (chart H s p).2=(H:ℤ)+1+s.y+2*s.H-d)
        (target : (chart H s q).1=(chart H s p).1 ∧ (chart H s q).2=(chart H s p).2+b) :
        mkEdge (chart H s p) (chart H s q)∈offers (limited H rear A) (2*s.r+k+1)
          (run (limited H rear A) (2*s.r+k)) := by
      let y:=(chart H s p).2
      have source : ((((2*r:ℕ):ℤ)+1),y)=chart H s p := Prod.ext (by push_cast;omega) rfl
      have receipt:=socketRecord rear A down back s dI.1 dI.2 b y which (xy ▸ high) (global ▸ time) (xy ▸ yes)
      change (((((2*r:ℕ):ℤ)+1,y),(((2*r:ℕ):ℤ),y-b)):Point×Point)∈(run (limited H rear A) (2*r+1)).live at receipt
      rw [source,global] at receipt
      apply Finset.mem_union_left _;apply Finset.mem_biUnion.mpr
      refine ⟨_,receipt,Finset.mem_image.mpr ⟨(0,b),?_,?_⟩⟩
      · apply List.mem_toFinset.mpr
        have dx : (chart H s p).1-((2*r:ℕ):ℤ)=1 := by push_cast;omega
        have dy : (chart H s p).2-(y-b)=b := by dsimp [y];ring
        rw [dx,dy]
        rcases which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
      · congr 1;apply Prod.ext <;> dsimp <;> omega
    rcases socket with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply tell 1 _ (Or.inl ⟨rfl,?_⟩) _ <;> dsimp [chart,r,d] <;> omega
    · apply tell (-1) _ (Or.inr ⟨rfl,?_⟩) _ <;> dsimp [chart,r,d] <;> omega
  next=>simp at socket

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWatchEntryFacts
end ObliqueWatchEntryFacts
open ObliqueWatchEntryFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay

private theorem ObliqueWatchEntryFacts.incidentMk {I : Point → Prop} {p q : Point} :
    (I (mkEdge p q).1 ∨ I (mkEdge p q).2) ↔ I p ∨ I q := by
  rcases mk_cases p q with m|m <;> rw [m] <;> dsimp
  exact or_comm

private theorem ObliqueWatchEntryFacts.standing {H : ℕ} (s : Seed) (A : ℤ → Bool) {p q : Point}
    (shape : sideDiagonal (2*s.H) p q) : mkEdge (chart H s p) (chart H s q)∈(placedPocket H s A).walls := by
  rw [←axialChart,←axialChart,←Shift.edgeMk]
  exact (Shift.memEdges _ _ _).mpr (sideWallDiag shape)

/-- Every watched accepted axial-child edge has at least one geometric
interior endpoint, even when the physical cut suppressed one of its
fresh endpoints. The possible alternative is a static child diagonal,
which the watched set excludes. -/
theorem touchesInterior {H : ℕ} (s : Seed) (A : ℤ → Bool) {p q : Point}
    (adj : Adjacent p q) (watch : childWatch H s A (mkEdge (chart H s p) (chart H s q))) :
    sideInside (2*s.H) p ∨ sideInside (2*s.H) q := by
  rcases watch.2.2 with direct|shadow
  · have either:=incidentMk.mp direct.2.2
    rcases either with l|r
    · exact Or.inl (by simpa only [unchartChart] using l.2)
    · exact Or.inr (by simpa only [unchartChart] using r.2)
  · obtain ⟨dg,direct⟩:=shadow
    rw [diag_mk,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at dg
    have xx : p.1≠q.1 := by dsimp [chart] at dg;omega
    have yy : p.2≠q.2 := by dsimp [chart] at dg;omega
    have separate {a b : Point} (inb : sideInside (2*s.H) b) (unit : Adjacent a b)
        (nx : a.1≠b.1) (ny : a.2≠b.2) :
        sideInside (2*s.H) (a.1,b.2) ∨ sideInside (2*s.H) (b.1,a.2) ∨
        sideDiagonal (2*s.H) (a.1,b.2) (b.1,a.2) ∨ sideDiagonal (2*s.H) (b.1,a.2) (a.1,b.2) :=
      sideOtherCorners (by omega) inb unit nx ny
    rw [opp_mk] at direct
    have either:=incidentMk.mp direct.2.2
    have reject1 : ¬sideDiagonal (2*s.H) p q := fun r=>watch.2.1 (standing s A r)
    have reject2 : ¬sideDiagonal (2*s.H) q p := fun r=>watch.2.1 (mk_swap _ _ ▸ standing s A r)
    rcases either with l|r
    · have eq : ((chart H s p).1,(chart H s q).2)=chart H s (p.1,q.2) := rfl
      have inner : sideInside (2*s.H) (p.1,q.2) := by simpa only [eq,unchartChart] using l.2
      have result:=separate (a:=(q.1,p.2)) inner (by dsimp [Adjacent] at adj ⊢;omega) xx.symm yy
      change sideInside _ q ∨ sideInside _ p ∨ sideDiagonal _ q p ∨ sideDiagonal _ p q at result
      tauto
    · have eq : ((chart H s q).1,(chart H s p).2)=chart H s (q.1,p.2) := rfl
      have inner : sideInside (2*s.H) (q.1,p.2) := by simpa only [eq,unchartChart] using r.2
      have result:=separate (a:=(p.1,q.2)) inner (by dsimp [Adjacent] at adj ⊢;omega) xx yy.symm
      change sideInside _ p ∨ sideInside _ q ∨ sideDiagonal _ p q ∨ sideDiagonal _ q p at result
      tauto

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueHistoryShapeFacts
end ObliqueHistoryShapeFacts
open ObliqueHistoryShapeFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay

def Short (E : Finset Edge) : Prop := ∀ e∈E, Adjacent e.1 e.2

private theorem ObliqueHistoryShapeFacts.reverseUnit {p q : Point} (h : Adjacent p q) : Adjacent q p := by
  dsimp [Adjacent] at h ⊢;omega

private theorem ObliqueHistoryShapeFacts.unitMk {p q : Point} (unit : Adjacent p q) : Adjacent (mkEdge p q).1 (mkEdge p q).2 := by
  rcases mk_cases p q with e|e <;> rw [e]
  · exact unit
  · exact reverseUnit unit

theorem rearSizes (H : ℕ) : Short (obRear H) ∧ Short (squareRear H) := by
  constructor <;> intro e hit <;> obtain ⟨i,_,m⟩:=Finset.mem_biUnion.mp hit
  · rcases Finset.mem_insert.mp m with rfl|m
    · apply unitMk;dsimp [Adjacent];omega
    · obtain rfl:=Finset.mem_singleton.mp m;apply unitMk;dsimp [Adjacent];omega
  · dsimp only at m
    split at m
    · simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl <;> apply unitMk <;> dsimp [Adjacent] <;> omega
    · simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> apply unitMk <;> dsimp [Adjacent] <;> omega

theorem shortHistory {H : ℕ} (rear : Finset Edge) (A : ℤ→Bool) (short : Short rear) (t : ℕ) :
    Short (run (limited H rear A) t).edges := by
  induction t with
  | zero =>
    intro e mem;rcases Finset.mem_union.mp mem with back|roof
    · exact short _ back
    · obtain ⟨i,_,m⟩:=Finset.mem_biUnion.mp roof
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> apply unitMk <;> dsimp [Adjacent,obLip] <;> omega
  | succ t ih=>
    intro e mem;rcases Finset.mem_union.mp mem with prior|added
    · exact ih e prior
    · obtain ⟨p,q,rfl,_,_,ph,_⟩:=acceptedSource (limitedFamily H rear A) (runInvariant (limitedFamily H rear A) t) added
      exact unitMk (reverseUnit ph.1)
end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay

theorem localPoint {H t : ℕ} {s : Seed} {A : ℤ→Bool} {p u}
    (live : (p,u)∈(run (placedPocket H s A) t).live) : childInterior H s A p := by
  rw [localTrajectory] at live
  obtain ⟨⟨a,b⟩,pair,place⟩:=Finset.mem_image.mp live
  have site : chart H s a=p := congrArg Prod.fst place
  have positive : 0<s.H := by dsimp [Seed.H];positivity
  let M:=fun a : Point=>decide ((chart H s a).1<(chart H s a).2) && A ((chart H s a).1+(chart H s a).2)
  have got:=capturedAxial s.H positive M t a b pair
  have ok:=got.2.1
  change (decide (_<_) && A _)=true at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨high,cut⟩:=ok
  rw [←site];exact ⟨⟨of_decide_eq_true high,cut⟩,by simpa only [unchartChart] using got.1⟩

theorem localOffer {H t : ℕ} {s : Seed} {A : ℤ→Bool} {e}
    (off : e∈offers (placedPocket H s A) (t+1) (run (placedPocket H s A) t)) :
    e∈(placedPocket H s A).jetsAt (t+1) ∨ fromInside (childInterior H s A) (run (placedPocket H s A) t) e := by
  rcases Finset.mem_union.mp off with o|j
  · obtain ⟨⟨p,u⟩,pair,branch⟩:=Finset.mem_biUnion.mp o
    exact Or.inr ⟨p,u,localPoint pair,pair,branch⟩
  · exact Or.inl j

theorem localArrivalWatched {H t : ℕ} {s : Seed} {A : ℤ→Bool} {e p}
    (inside : childInterior H s A p) (new : p∉vertices (run (placedPocket H s A) t).edges)
    (add : e∈accepted (placedPocket H s A) (t+1) (run (placedPocket H s A) t)) (endpt : touches e p) :
    childWatch H s A e := by
  let off:=childOffset H s
  let B:=axialPocket H s A
  let M:=fun a : Point=>decide ((chart H s a).1<(chart H s a).2) && A ((chart H s a).1+(chart H s a).2)
  rw [localTrajectory] at add new
  obtain ⟨f,rfl⟩ : ∃ f,Shift.edge off f=e := ⟨_,Shift.edgeDown _ e⟩
  have h:=(Shift.acceptedIff off B (t+1) (run B t) f).mp add
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  obtain ⟨a,b,repr,old,cap⟩:=axialEmitter M hp h
  have atM : mkEdge (chart H s a) (chart H s b)=Shift.edge off f := by rw [←axialChart,←axialChart,←Shift.edgeMk,repr]
  change (decide (_<_) && A _)=true at cap
  rw [Bool.and_eq_true] at cap
  have aa : Visible A (chart H s a) := ⟨of_decide_eq_true cap.1,cap.2⟩
  have bb : chart H s b=p := by
    have cases : chart H s a=p ∨ chart H s b=p := by
      rcases mk_cases (chart H s a) (chart H s b) with w|w <;> rw [w] at atM <;> rw [←atM] at endpt <;> dsimp [touches] at endpt <;> tauto
    rcases cases with a0|b0
    · exfalso;apply new;rw [←a0,←axialChart];exact (Shift.occupied _ _ _).mpr old
    · exact b0
  refine watchArrival inside endpt ?_ (noChildWallAt inside endpt) ?_
  · rw [←atM];exact canon_mk _ _
  · rw [←atM];rcases mk_cases (chart H s a) (chart H s b) with z|z <;> rw [z];all_goals dsimp
    · exact ⟨aa,bb ▸ inside.1⟩
    · exact ⟨bb ▸ inside.1,aa⟩

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay

theorem outerArrivalWatched {H t : ℕ} (rear : Finset Edge) (A : ℤ→Bool) (sym : Mirror.Edges rear)
    (s : Seed) {e p} (inside : childInterior H s A p)
    (fresh : p∉vertices (run (limited H rear A) t).edges)
    (add : e∈accepted (limited H rear A) (t+1) (run (limited H rear A) t)) (endpt : touches e p) :
    childWatch H s A e := by
  obtain ⟨a,b,rfl,_,_,_⟩:=actualOrigin rear A add
  have shape:=mirrorData (H:=H) rear A sym t
  apply watchArrival inside endpt (canon_mk _ _) (noChildWallAt inside endpt)
  have each : Visible A a ∧ Visible A b := by
    have ends : a=p ∨ b=p := by
      rcases mk_cases a b with e|e <;> rw [e] at endpt <;> dsimp [touches] at endpt <;> tauto
    rcases ends with rfl|rfl
    · obtain ⟨h,c⟩:=originOfUnoccupied rear A inside.1.1 fresh shape.1 shape.2 (mk_swap _ _ ▸ add)
      exact ⟨inside.1,h,c⟩
    · obtain ⟨h,c⟩:=originOfUnoccupied rear A inside.1.1 fresh shape.1 shape.2 add
      exact ⟨⟨h,c⟩,inside.1⟩
  rcases mk_cases a b with e|e <;> rw [e]
  · exact each
  · exact each.symm

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.FullClock
namespace ObliqueFullPocketFacts
end ObliqueFullPocketFacts
open ObliqueFullPocketFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay

private theorem ObliqueFullPocketFacts.watchedAbove {H : ℕ} (s : Seed) (A : ℤ→Bool) {p q : Point}
    (adj : Adjacent p q) (watch : childWatch H s A (mkEdge p q)) : p.1≤p.2 ∧ q.1≤q.2 := by
  rcases watch.2.2 with direct|shadow
  · rcases mk_cases p q with eq|eq <;> rw [eq] at direct <;>
      have x:=direct.1.1 <;> have y:=direct.2.1.1 <;> dsimp at x y <;> omega
  · obtain ⟨_,direct⟩:=shadow;rw [opp_mk] at direct
    rcases mk_cases (p.1,q.2) (q.1,p.2) with eq|eq <;> rw [eq] at direct <;>
      have x:=direct.1.1 <;> have y:=direct.2.1.1 <;> dsimp at x y
    · exact aboveShadow adj x y
    · exact aboveShadow adj y x

theorem initialPocketFit {H : ℕ} (rear : Finset Edge) (A : ℤ→Bool) (short : Short rear)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) (endT : s.r<H) :
    Fits (childInterior H s A) (childWatch H s A) (run (limited H rear A) (2*s.r))
      (run (placedPocket H s A) 0) := by
  have absent {p : Point} (h : childInterior H s A p) : p∉vertices (run (limited H rear A) (2*s.r)).edges := by
    obtain ⟨q,rfl⟩ : ∃ q, chart H s q=p := ⟨_,chartUnchart ..⟩
    exact wideInitiallyVacant rear A back s (by simpa only [childInterior,unchartChart] using h.2)
      (le_of_lt h.1.1) endT
  constructor
  · intro e watch
    have never : e∉(run (limited H rear A) (2*s.r)).edges := by
      intro old
      let p:=unchart H s e.1
      let q:=unchart H s e.2
      have cp : chart H s p=e.1 := chartUnchart .. 
      have cq : chart H s q=e.2 := chartUnchart ..
      have repr : mkEdge (chart H s p) (chart H s q)=e := by rw [cp,cq];exact watch.1
      have adj:=shortHistory rear A short (2*s.r) e old
      have adjLocal : Adjacent p q := by dsimp [Adjacent,unchart,p,q] at *;omega
      have watch' : childWatch H s A (mkEdge e.1 e.2) := by rwa [watch.1]
      have upper:=watchedAbove s A adj watch'
      have inside:=touchesInterior s A adjLocal (repr ▸ watch)
      have ends : e.1∈vertices (run (limited H rear A) (2*s.r)).edges ∧ e.2∈vertices (run (limited H rear A) (2*s.r)).edges := by
        constructor <;> apply Finset.mem_biUnion.mpr <;> exact ⟨e,old,by simp⟩
      rcases inside with a|b
      · exact wideInitiallyVacant rear A back s a (cp ▸ upper.1) endT (cp ▸ ends.1)
      · exact wideInitiallyVacant rear A back s b (cq ▸ upper.2) endT (cq ▸ ends.2)
    exact ⟨fun h=>(never h).elim,fun h=>(watch.2.1 h).elim⟩
  · intro p h
    refine ⟨fun old=>(absent h old).elim,?_⟩
    intro old;obtain ⟨e,m,ends⟩:=Finset.mem_biUnion.mp old
    exact (noChildWallAt h (by simpa [touches,eq_comm] using ends) m).elim
  · intro p u h
    constructor
    · intro alive;exact (absent h ((runInvariant (limitedFamily H rear A) (2*s.r)).active _ _ alive).reached).elim
    · simp [placedPocket,Shift.script,run,initial,axialPocket,withCuts,Shift.edges]

private theorem ObliqueFullPocketFacts.sourceUpper {H : ℕ} {s : Seed} {A : ℤ→Bool} {p q : Point}
    (adj : Adjacent p q) (off : p.1≠p.2) (track : childWatch H s A (mkEdge p q)) : p.1<p.2 := by
  rcases track.2.2 with direct|shadow
  · have B : Visible A p ∧ Visible A q := by
      rcases mk_cases p q with e|e <;> rw [e] at direct
      · exact ⟨direct.1,direct.2.1⟩
      · exact ⟨direct.2.1,direct.1⟩
    exact B.1.1
  · obtain ⟨_,d⟩:=shadow
    rw [opp_mk] at d
    have B : p.1<q.2 ∧ q.1<p.2 := by
      rcases mk_cases (p.1,q.2) (q.1,p.2) with e|e <;> rw [e] at d
      · exact ⟨d.1.1,d.2.1.1⟩
      · exact ⟨d.2.1.1,d.1.1⟩
    have bound:=aboveShadow adj B.1 B.2
    omega

private theorem ObliqueFullPocketFacts.trackBeyond {H t : ℕ} (rear : Finset Edge) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed)
    (deadline : s.r<H) {p q : Point}
    (add : mkEdge (chart H s p) (chart H s q)∈accepted (limited H rear A) (t+1) (run (limited H rear A) t))
    (watch : childWatch H s A (mkEdge (chart H s p) (chart H s q)))
    (adj : Adjacent p q) (inside : sideInside (2*s.H) q) (out : ¬sideInside (2*s.H) p) :
    sideVertex (2*s.H) p := by
  by_contra fail
  obtain ⟨xx,yy,shape⟩:=(sideBarrier (by omega) inside out adj).resolve_left fail
  have dia : isDiag (mkEdge (chart H s p) (chart H s q))=true := by simp [diag_mk,chart];exact ⟨xx,yy⟩
  apply wideWatchCannotCross rear A down back s deadline watch add dia
  rw [opp_mk]
  have wall {a b : Point} (sh : sideDiagonal (2*s.H) a b) : mkEdge (chart H s a) (chart H s b)∈(placedPocket H s A).walls := by
    rw [←axialChart,←axialChart,←Shift.edgeMk]
    exact (Shift.memEdges _ _ _).mpr (sideWallDiag sh)
  rcases shape with lr|rl
  · exact wall lr
  · rw [mk_swap];exact wall rl
end ToothpickGrowth.Room.Frozen.Oblique.FullClock
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary

/-- The reflected axial cutoff on the very last dyadic block simplifies
to the child's half-width plus the offset, minus twice its V prefix. -/
theorem finalMirrorCap {P H : ℕ} (s : Seed) (last : s.r+s.H=P) :
    (H:ℤ)+1+s.y+2*s.H-2*s.r = (s.H:ℤ)+((H:ℤ)-P)+1-2*s.V := by
  subst P;dsimp [Seed.r,Seed.y];push_cast;ring
end ToothpickGrowth.Room.Frozen.Oblique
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
end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliqueAxialMasksFacts
end ObliqueAxialMasksFacts
open ObliqueAxialMasksFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

def mask (h : ℕ) (a b : ℤ) (p : Point) :=
  decide (p.1+p.2<a ∧ p.1+2*(h:ℤ)-p.2<b)

abbrev cut (h : ℕ) (a b : ℤ) := axialCut h (axialRear h) a b
abbrev mono (h : ℕ) (a : ℤ) := withCuts (axial h).walls (axialJets h) (insideCap a)

private theorem ObliqueAxialMasksFacts.inletGeometry {h n : ℕ} {z : Point×Point} (j : z∈axialJets h n) :
    let p:=z.1
    4≤p.1+p.2 ∧ 4≤p.1+2*(h:ℤ)-p.2 ∧
    (2*(h:ℤ)+2≤p.1+p.2 ∨ 2*(h:ℤ)+2≤p.1+2*(h:ℤ)-p.2) ∧
    p.1≤2*p.2+1 ∧ p.1≤2*(2*(h:ℤ)-p.2)+1 ∧
    p.1+p.2≤3*(h:ℤ) ∧ p.1+2*(h:ℤ)-p.2≤3*(h:ℤ) := by
  unfold axialJets at j
  split at j
  · simp only [Finset.mem_insert,Finset.mem_singleton] at j
    rcases j with rfl|rfl <;> dsimp <;> omega
  · simp at j

theorem asleep {h : ℕ} {a b : ℤ}
    (off : a≤4 ∨ b≤4 ∨ (a≤2*(h:ℤ)+2 ∧ b≤2*(h:ℤ)+2)) (t : ℕ) :
    (run (cut h a b) t).live=∅ := by
  apply axialJetsRejected
  intro n r j;have geo:=inletGeometry j
  change decide (_ ∧ _)=false
  rw [decide_eq_false_iff_not];dsimp at geo;omega

theorem swapEmpty (h t : ℕ) (a b : ℤ) (empty : (run (cut h b a) t).live=∅) :
    (run (cut h a b) t).live=∅ := by
  have rel:=Horizontal.reflectedMask h t (mask h b a) (mask h a b) (by
    intro p
    change decide (p.1+(2*(h:ℤ)-p.2)<b ∧ p.1+2*(h:ℤ)-(2*(h:ℤ)-p.2)<a)=_
    rw [show p.1+2*(h:ℤ)-(2*(h:ℤ)-p.2)=p.1+p.2 by omega,←add_sub_assoc]
    simp [mask,and_comm])
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ m
  have q:=(rel p u).mpr m
  change _∈(run (cut h b a) t).live at q
  rw [empty] at q;exact Finset.notMem_empty _ q

/-- The secondary cap disappears from the entire history if it cannot
cut either a birth or an emitting source allowed by the primary cap. -/
theorem singleRun {h : ℕ} (hp : 0<h) (a b : ℤ)
    (wide : 3*(h:ℤ)<b ∨ a+2≤3*(b-2*(h:ℤ))) (t : ℕ) :
    run (cut h a b) t=run (mono h a) t := by
  apply agreeingAxialMasks hp (mask h a b) (insideCap a)
  · intro p inn
    dsimp [sideInside] at inn
    apply Bool.eq_iff_iff.mpr
    simp only [mask,insideCap,decide_eq_true_eq]
    omega
  · intro n z inlet
    have geo:=inletGeometry inlet
    apply Bool.eq_iff_iff.mpr
    simp only [mask,insideCap,decide_eq_true_eq]
    dsimp at geo;omega

theorem singleEmpty {h : ℕ} (hp : 0<h) (a b : ℤ) (trim : a≤2*(h:ℤ)-1)
    (wide : 3*(h:ℤ)<b ∨ a+2≤3*(b-2*(h:ℤ))) (t : ℕ) (done : (run (oneSide h a) t).live=∅) :
    (run (cut h a b) t).live=∅ := by
  rw [singleRun hp a b (by omega),(oneSideWithRoof h a trim t).2,done]

theorem fullRun {h : ℕ} (hp : 0<h) {a b : ℤ} (hi : 3*(h:ℤ)<a) (hj : 3*(h:ℤ)<b) (t : ℕ) :
    run (cut h a b) t=run (axial h) t := by
  have eq:=agreeingAxialMasks hp (mask h a b) (fun _=>true)
    (by intro p inn;dsimp [sideInside] at inn;apply decide_eq_true;omega)
    (by intro n z j;have geo:=inletGeometry j;apply decide_eq_true;dsimp at geo;omega) t
  change run (cut h a b) t=run (withCuts (axial h).walls (axialJets h) (fun _=>true)) t at eq
  simpa [withCuts,axial] using eq

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliqueAperturesFacts
end ObliqueAperturesFacts
open ObliqueAperturesFacts
open ToothpickGrowth.Room.Primary AxialChamber

def far (P : ℕ) (s : Seed) (off : ℤ) := (P:ℤ)-3*s.U-s.V-s.H+off
def near (P : ℕ) (s : Seed) (off : ℤ) := (P:ℤ)-s.U-3*s.V-s.H+off

theorem caps {P H : ℕ} (s : Seed) (C : ℤ) :
    C-2*s.r-H-1-s.y=far P s (C-H-(P:ℤ)-1) ∧
    (H:ℤ)+1+s.y+2*s.H-2*s.r=near P s ((H:ℤ)-P+1) := by
  dsimp [far,near,Seed.r,Seed.y];push_cast;constructor <;> ring

/-- The two positive nonterminal congruence classes are the only ones
that can leave a proper cap or clip only the final tip. -/
def Band (h : ℕ) (off a : ℤ) : Prop :=
  a≤off-h ∨ a=h+off ∨ a=3*(h:ℤ)+off ∨ 5*(h:ℤ)+off≤a

private theorem ObliqueAperturesFacts.bandOfGrid {h : ℕ} (hp : 0<h) (k x : ℤ) :
    Band h x (2*(h:ℤ)*k-h+x) := by
  rcases le_or_gt k 0 with low|pos
  · left;nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤(2*(h:ℤ)) by omega) low]
  rcases eq_or_ne k 1 with one|one
  · right;left;rw [one];ring
  rcases eq_or_ne k 2 with two|two
  · right;right;left;rw [two];ring
  right;right;right
  have high : 3≤k := by omega
  nlinarith [mul_le_mul_of_nonneg_left high (show 0≤2*(h:ℤ) by omega)]

theorem bands {k : ℕ} (s : Seed) (endAt : s.r+s.H≤2^k) (a b : ℤ) :
    Band s.H a (far (2^k) s a) ∧ Band s.H b (near (2^k) s b) := by
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have div : 2*s.H∣2^k := by
    have lt : 2^s.h < (2:ℕ)^k := by change s.H<_;dsimp [Seed.r] at endAt;omega
    have exp:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
    change 2*2^s.h ∣ 2^k
    rw [Nat.mul_comm 2,←pow_succ]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨n,eq⟩:=div
  obtain ⟨u,eu⟩:=seedGridU s
  obtain ⟨v,ev⟩:=seedGridV s
  constructor
  · convert bandOfGrid hp ((n:ℤ)-3*u-v) a using 1
    rw [far,eq,eu,ev];push_cast;ring
  · convert bandOfGrid hp ((n:ℤ)-u-3*v) b using 1
    rw [near,eq,eu,ev];push_cast;ring

theorem ageAtEarlyEnd {k H T : ℕ} (s : Seed) (size : 2≤ s.H) (early : s.r+s.H<2^k)
    (deficit : 2^k≤H+2) (clock : 2*H≤T+2) :
    2*s.r+2*s.H+2≤T := by
  have end4 : 4∣s.r+s.H := by
    have h2 : 2∣s.H := by cases e:s.h with
      | zero=>simp [Seed.H,e] at size
      | succ n=>simp [Seed.H,e,pow_succ]
    obtain ⟨h,sH⟩:=h2
    obtain ⟨u,eu⟩:=seedGridU s
    obtain ⟨v,ev⟩:=seedGridV s
    refine ⟨h*(u+v+1),?_⟩
    rw [Seed.r,eu,ev,sH];ring
  have P4 : 4∣(2:ℕ)^k := by
    have big : 2<(2:ℕ)^k := by omega
    have kp : 2≤k := by
      by_contra! bad;interval_cases k <;> simp at big
    exact pow_dvd_pow 2 kp
  omega

theorem lastPair {P H : ℕ} (s : Seed) (last : s.r+s.H=P) :
    near P s ((H:ℤ)-P+1)=(s.H:ℤ)+((H:ℤ)-P)+1-2*s.V := by
  rw [←(caps (P:=P) (H:=H) s 0).2];exact finalMirrorCap s last

theorem farProperAddress {P : ℕ} (s : Seed) {off : ℤ} (proper : far P s off=s.H+off) :
    P=3*s.U+s.V+2*s.H := by dsimp [far] at proper;omega

theorem childSmaller {k : ℕ} (s : Seed) (endAt : s.r+s.H≤2^k) : s.h<k := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  change s.H<_ ;dsimp [Seed.r] at endAt;omega

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliquePocketCasesFacts
end ObliquePocketCasesFacts
open ObliquePocketCasesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

def clamp (h : ℕ) (a : ℤ) := min a (3*(h:ℤ)+1)

theorem clampRun {h : ℕ} (hp : 0<h) (a b : ℤ) (t : ℕ) :
    run (cut h a b) t=run (cut h (clamp h a) (clamp h b)) t := by
  apply agreeingAxialMasks hp (mask h a b) (mask h (clamp h a) (clamp h b))
  · intro p inn;apply Bool.eq_iff_iff.mpr
    dsimp [mask,clamp] at *;simp only [decide_eq_true_eq,lt_min_iff]
    dsimp [sideInside] at inn;omega
  · intro n r hot;apply Bool.eq_iff_iff.mpr
    unfold axialJets at hot
    split at hot
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hot
      rcases hot with rfl|rfl <;> simp only [mask,clamp,decide_eq_true_eq,lt_min_iff] <;> omega
    · simp at hot

private theorem ObliquePocketCasesFacts.after {h a b t} (done : (run (cut h a b) t).live=∅) (late : 2*h≤t) :
    ∀ n,t≤n → (run (cut h a b) n).live=∅ := by
  apply noReturnOfNoJets done
  intro n more
  simp [cut,axialCut,withCuts,unoriented,axialJets,show ¬n≤2*h by omega]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ObliquePocketCasesFacts.tinyTable : ∀ i j : Fin 3,
    (run (cut 2 (i.val+5) (j.val+5)) (if i.val=1 ∨ j.val=1 then 7 else 4)).live=∅ := by decide +kernel

theorem sizeTwo {a b : ℤ} {t : ℕ} (normal : 4≤t) (later : a=6 ∨ b=6 → 7≤t) :
    (run (cut 2 a b) t).live=∅ := by
  by_cases low : a≤4 ∨ b≤4
  · apply asleep _ t;omega
  rw [clampRun (by decide : 0<2)]
  let i : Fin 3:=⟨(clamp 2 a-5).toNat,by dsimp [clamp];omega⟩
  let j : Fin 3:=⟨(clamp 2 b-5).toNat,by dsimp [clamp];omega⟩
  have ia : (i.val:ℤ)+5=clamp 2 a := by dsimp [i,clamp];omega
  have jb : (j.val:ℤ)+5=clamp 2 b := by dsimp [j,clamp];omega
  have tab:=tinyTable i j
  rw [ia,jb] at tab
  apply after tab (by split <;> decide) t
  split
  · apply later;dsimp [i,j,clamp] at *;omega
  · exact normal

def Proper (h : ℕ) (a b off : ℤ) : Prop :=
  a=(h:ℤ)+off ∧ a≤2*(h:ℤ)-1 ∧ (3*(h:ℤ)<b ∨ a+2≤3*(b-2*(h:ℤ)))

def High (h : ℕ) (a off : ℤ) : Prop := a=3*(h:ℤ)+off ∨ 3*(h:ℤ)<a

/-- For a dyadic daughter of half-width at least four, a bounded offset
selects only a closed room, a single proper cut or an almost-full room. -/
theorem classify {h : ℕ} (size : h=4 ∨ 8≤h) {a b f m : ℤ}
    (fmin : -4≤f) (small : f<(h:ℤ)) (mRange : -1≤ m ∧ m≤1)
    (ra : Band h f a) (rb : Band h m b) :
    (a≤4 ∨ b≤4 ∨ (a≤2*(h:ℤ)+2 ∧ b≤2*(h:ℤ)+2)) ∨
    Proper h a b f ∨ Proper h b a m ∨ (High h a f ∧ High h b m) := by
  dsimp [Band] at ra rb
  dsimp [Proper,High]
  rcases ra with q|q|q|q <;> rcases rb with r|r|r|r <;> omega

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

/-- A finite physical cap has the local offset f in the unreflected
axial coordinate. Without a physical cap all unreflected heights fit. -/
def program (k H : ℕ) (finite : Bool) (f : ℤ) (x : ℤ) :=
  if finite then decide (x<((2^k:ℕ):ℤ)+H+1+f) else true

def input (k : ℕ) (finite : Bool) (f : ℤ) (s : Seed) :=
  if finite then far (2^k) s f else 3*(s.H:ℤ)+1

def mirrorOffset (k H : ℕ) : ℤ := (H:ℤ)-((2^k:ℕ):ℤ)+1

theorem physical (k H : ℕ) (finite : Bool) (f : ℤ) (s : Seed) (t : ℕ) :
    run (axialPocket H s (program k H finite f)) t =
      run (cut s.H (input k finite f s) (near (2^k) s (mirrorOffset k H))) t := by
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  have geo (p : Point) : (chart H s p).1<(chart H s p).2 ↔
      p.1+2*(s.H:ℤ)-p.2<near (2^k) s (mirrorOffset k H) := by
    dsimp [chart,near,mirrorOffset,Seed.r,Seed.y];omega
  cases finite with
  | false=>
    apply agreeingAxialMasks hp
    · intro p inn
      change (decide (_<_) && true)=decide (_ ∧ _)
      rw [Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,geo]
      have full : p.1+p.2<3*(s.H:ℤ)+1 := by dsimp [sideInside] at inn;omega
      simp [input,full]
    · intro n r j
      change (decide (_<_) && true)=decide (_ ∧ _)
      rw [Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,geo]
      have full : r.1.1+r.1.2<3*(s.H:ℤ)+1 := by
        unfold axialJets at j;split at j
        · simp only [Finset.mem_insert,Finset.mem_singleton] at j
          rcases j with rfl|rfl <;> dsimp <;> omega
        · simp at j
      simp [input,full]
  | true=>
    let c:=((2^k:ℕ):ℤ)+H+1+f
    change run (axialPocket H s (fun x=>decide (x<c))) t=_
    rw [exactPocketCaps,(caps (P:=2^k) (H:=H) s c).1,(caps (P:=2^k) (H:=H) s c).2]
    have eq : c-H-((2^k:ℕ):ℤ)-1=f := by dsimp [c];omega
    rw [eq];rfl

theorem inputBand {k : ℕ} (finite : Bool) (f : ℤ) (uncut : finite=false → f=1)
    (s : Seed) (endAt : s.r+s.H≤2^k) :
    Band s.H f (input k finite f s) := by
  cases finite
  · exact Or.inr (Or.inr (Or.inl (by simp [input,uncut rfl])))
  · exact (bands s endAt f 0).1

theorem earlyBudget {k H T : ℕ} (s : Seed) (size : 2≤ s.H) (early : s.r+s.H<2^k)
    (shape : H=2^k ∨ H+2=2^k) (clock : 2*H≤T+2) :
    2*s.H+2≤T-2*s.r ∧ (H=2^k → 2*s.H+6≤T-2*s.r) := by
  have base:=ageAtEarlyEnd (H:=H) (T:=T) s size early (by omega) clock
  refine ⟨by omega,?_⟩
  intro tight
  have ge : 4≤2^k := by
    dsimp [Seed.r] at early;omega
  have four:=ageAtEarlyEnd (H:=H-2) (T:=T-4) s size early (by omega) (by omega)
  omega
end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open ToothpickGrowth.Room.Primary AxialChamber

theorem farAge {k H T : ℕ} (s : Seed) {f m : ℤ}
    (proper : far (2^k) s f=s.H+f) (other : 2*(s.H:ℤ)+2<near (2^k) s m)
    (mBound : m≤1) (shape : H≤2^k) (clock : 2*H≤T+2) :
    s.V+2*s.H≤ s.U ∧ 10*s.H≤T-2*s.r+2+2*(2^k-H) ∧ s.r+s.H<2^k := by
  have P:=farProperAddress s proper
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  rw [near,P] at other
  push_cast at other
  have UV : s.V<s.U := by omega
  obtain ⟨u,eu⟩:=seedGridU s
  obtain ⟨v,ev⟩:=seedGridV s
  have small : v<u := by
    by_contra! high
    have mult:=Nat.mul_le_mul_left (2*s.H) high
    omega
  have gap:=Nat.mul_le_mul_left (2*s.H) (show v+1≤u by omega)
  rw [Nat.mul_add,Nat.mul_one,←eu,←ev] at gap
  dsimp [Seed.r];omega

theorem widths (s : Seed) (bound : 2≤ s.H) : s.H=2 ∨ s.H=4 ∨ 8≤ s.H := by
  rcases le_or_gt 3 s.h with h|h
  · right;right;exact Nat.pow_le_pow_right (by decide : 0<2) h
  · have vals : s.h=0 ∨ s.h=1 ∨ s.h=2 := by omega
    dsimp [Seed.H] at bound ⊢
    rcases vals with eq|eq|eq <;> simp [eq] at *

theorem lastMirrorBudget {P H T : ℕ} (s : Seed) (size : s.H=4 ∨ 8≤ s.H)
    (last : s.r+s.H=P) (shape : H=P ∨ H+2=P) (clock : 2*H≤T+2)
    (openM : 4<near P s ((H:ℤ)-P+1)) : s.H+1≤T-2*s.r := by
  rw [lastPair s last] at openM
  omega

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliqueCanonicalPocketsFacts
end ObliqueCanonicalPocketsFacts
open ObliqueCanonicalPocketsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary
open ToothpickGrowth.DiamondPortal

def Tail (h : ℕ) (offset c : ℤ) : Prop :=
  c=3*(h:ℤ)+1 ∨ (offset≤0 ∧ c=3*(h:ℤ)+offset)

private theorem ObliqueCanonicalPocketsFacts.tailClamp {h : ℕ} {c off : ℤ} (w : High h c off) : Tail h off (clamp h c) := by
  unfold Tail clamp High at *;omega
end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary

def box (H : ℕ) (r : ℤ) (p : Point) : Prop :=
  |p.1-2*(H:ℤ)|≤r ∧ |p.2-(H:ℤ)|≤r

def mask (H : ℕ) (a b : ℤ) (p : Point) : Bool :=
  decide (p.1+p.2<3*(H:ℤ)+a ∧ p.1+2*(H:ℤ)-p.2<3*(H:ℤ)+b)

abbrev trimmed (H : ℕ) (vee : Bool) (a b : ℤ) :=
  axialCut H (Hull.rear H vee) (3*(H:ℤ)+a) (3*(H:ℤ)+b)

abbrev full (H : ℕ) (vee : Bool) := standard H (Hull.rear H vee)

theorem boxUp {H : ℕ} {p : Point} {r s : ℤ} (le : r≤ s) (m : box H r p) : box H s p :=
  ⟨m.1.trans le,m.2.trans le⟩

theorem grow {H : ℕ} {p q : Point} {r : ℤ} (atP : box H r p) (near : Adjacent p q) : box H (r+1) q := by
  dsimp [box,Adjacent] at *
  simp only [abs_le] at *; omega
theorem nozzle {H t : ℕ} {p q : Point} (jet : (p,q)∈axialJets H t) :
    p.1=(t:ℤ)-1 ∧ q.1=(t:ℤ)-1 ∧
      (p.2=(t:ℤ)/2-1 ∧ q.2=p.2+1 ∨ p.2=2*(H:ℤ)-((t:ℤ)/2-1) ∧ q.2=p.2-1) ∧ t≤2*H := by
  unfold axialJets at jet; split at jet
  · rename_i h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
  · simp at jet
theorem trimmedJets {H t : ℕ} {vee : Bool} {a b : ℤ} {e : Edge} :
    e∈(trimmed H vee a b).jetsAt t ↔ ∃ p q, (p,q)∈axialJets H t ∧ mask H a b p=true ∧ mkEdge p q=e := by
  change e∈unoriented ((axialJets H t).filter (fun pq=>mask H a b pq.1)) ↔ _
  simp only [unoriented,Finset.mem_image,Finset.mem_filter,Prod.exists]
  tauto

theorem fullJets {H t : ℕ} {vee : Bool} {e : Edge} :
    e∈(full H vee).jetsAt t ↔ ∃ p q, (p,q)∈axialJets H t ∧ mkEdge p q=e := by
  change e∈unoriented (axialJets H t) ↔ _
  simp only [unoriented,Finset.mem_image,Prod.exists]

theorem trimShort (H : ℕ) (vee : Bool) (a b : ℤ) (t : ℕ) : Mirror.ShortLive (run (trimmed H vee a b) t).live := by
  apply Mirror.shortRun (by simp [Mirror.ShortLive,trimmed,axialCut,withCuts])
  intro j e m
  obtain ⟨p,q,h,_,rfl⟩:=trimmedJets.mp m
  exact (jetFacts H j).2 _ (Finset.mem_image.mpr ⟨(p,q),h,rfl⟩)

theorem fullShort (H : ℕ) (vee : Bool) (t : ℕ) : Mirror.ShortLive (run (full H vee) t).live :=
  Mirror.shortRun (by simp [Mirror.ShortLive,full,standard]) (fun j=>(jetFacts H j).2) t

theorem maxX (H : ℕ) (vee : Bool) (t : ℕ) {p u : Point} (hot : (p,u)∈(run (full H vee) t).live) :
    p.1≤(t:ℤ)-1 := by
  induction t generalizing p u with
  | zero => simp [run,initial,full,standard] at hot
  | succ t ih =>
    have nbr:=(memArrivals.mp hot).2.2.2
    obtain ⟨e,m,ends⟩:=(neighbor_iff _ _ _).mp nbr
    have ep : p=e.1 ∨ p=e.2 := by tauto
    rcases Finset.mem_union.mp (Mirror.acceptedOffer m) with dyn|jet
    · obtain ⟨⟨v,w⟩,alive,br⟩:=Finset.mem_biUnion.mp dyn
      obtain ⟨d,move,rfl⟩:=Finset.mem_image.mp br
      have lim:=direction_bounds (fullShort H vee t v w alive) (List.mem_toFinset.mp move)
      have old:=ih alive
      rcases mk_cases v (v.1+d.1,v.2+d.2) with ord|ord <;> rw [ord] at ep <;>
        rcases ep with rfl|rfl <;> dsimp at * <;> omega
    · obtain ⟨v,w,j,rfl⟩:=fullJets.mp jet
      have z:=nozzle j
      rcases mk_cases v w with ord|ord <;> rw [ord] at ep <;>
        rcases ep with rfl|rfl <;> dsimp at * <;> omega

end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High

def CapPair (a b : ℤ) : Prop :=
  (a=1 ∨ b=1 ∨ a= -1 ∧ b= -1) ∧ -4≤a ∧ a≤1 ∧ -4≤b ∧ b≤1

structure FiniteCaps : Prop where
  straight (j : ℕ) (low : 2≤j) (high : j≤4) (a b : ℤ) (pair : CapPair a b) :
    (run (trimmed (2^j) false a b) (2*2^j+2)).live=∅
  vee (a b : ℤ) (pair : CapPair a b) : (run (trimmed 16 true a b) 34).live=∅

end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliqueScaleInputsFacts
end ObliqueScaleInputsFacts
open ObliqueScaleInputsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary
open ToothpickGrowth.DiamondPortal
private theorem ObliqueScaleInputsFacts.smallFull (j : Fin 2) :
    (run (Frozen.axial (2^j.val)) (2*2^j.val)).live=∅ := by revert j;decide +kernel

set_option maxRecDepth 8000 in
private theorem ObliqueScaleInputsFacts.smallSharp (h : Fin 5) :
    (run (oneSide h ((h:ℤ)-1)) (h+1)).live=∅ ∧ (run (oneSide h ((h:ℤ)+1)) (h+1)).live=∅ := by
  revert h;decide +kernel
end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber ToothpickGrowth.DiamondPortal

def FarDue (k H T : ℕ) (f : ℤ) := ∀ s : Seed, s.h<k → 2≤ s.H →
  2^k=3*s.U+s.V+2*s.H → s.V+2*s.H≤ s.U → 10*s.H≤T-2*s.r+2+2*(2^k-H) →
  (run (oneSide s.H ((s.H:ℤ)+f)) (T-2*s.r)).live=∅
/-- The full and longitudinally clipped off-dyadic oblique rooms at
the same dyadic base. Every signed hole of a larger diamond invokes
precisely one of these three alternatives. -/
structure OffRooms (k : ℕ) : Prop where
  full : (run (oblique (2^k-2)) (2*(2^k-2))).live=∅
  cut (delta : ℤ) (off : delta=0 ∨ delta=2) :
    (run (obliqueCut (2^k-2) (obRear (2^k-2)) (2*((2^k-2:ℕ):ℤ)+2+delta)) (2*(2^k-2))).live=∅
end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliqueScaleClosureFacts
end ObliqueScaleClosureFacts
open ObliqueScaleClosureFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber ToothpickGrowth.DiamondPortal

private theorem ObliqueScaleClosureFacts.smallOrdinary : (run (oblique 2) 4).live=∅ := by decide +kernel
private theorem ObliqueScaleClosureFacts.smallOffset : OffRooms 2 := by
  constructor
  · exact smallOrdinary
  · intro delta d;rcases d with rfl|rfl <;> decide +kernel
end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Influence
namespace FiniteInfluenceFacts
end FiniteInfluenceFacts
open FiniteInfluenceFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 CornerReplay
private theorem FiniteInfluenceFacts.star {I : Point→Prop} {A B : Finset Edge}
    (same : ∀ e, visible I e → (e∈A ↔ e∈B)) {p : Point} (inside : I p) :
    neighbors A p=neighbors B p := by
  ext u; rw [neighbor_iff,neighbor_iff]
  have use {e : Edge} (ends : e.1=p ∧ e.2=u ∨ e.1=u ∧ e.2=p) :=
    same e (ends.elim (fun x => Or.inl (x.1 ▸ inside)) (fun y => Or.inr (Or.inl (y.2 ▸ inside))))
  exact ⟨fun ⟨e,m,ends⟩ => ⟨e,(use ends).mp m,ends⟩,fun ⟨e,m,ends⟩ => ⟨e,(use ends).mpr m,ends⟩⟩

theorem step {I J : Point→Prop} {a b : Script} {t u : ℕ} {g l : State} (fit : Fits J g l)
    (spread : ∀ p q, I q → Adjacent p q → J p)
    (jets : ∀ e, visible I e → (e∈a.jetsAt t ↔ e∈b.jetsAt u))
    (perm : ∀ p r, I p → ((p,r)∈(advance a t g).live ∨ (p,r)∈(advance b u l).live) →
      a.allowed p=b.allowed p)
    (permit : ∀ e, visible I e → a.allowsEdge e=b.allowsEdge e)
    (world : Mirror.ShortLive g.live) (localSrc : Mirror.ShortLive l.live) :
    Fits I (advance a t g) (advance b u l) := by
  have inc (p : Point) (h : I p) : J p := spread p p h (by dsimp [Adjacent]; omega)
  have see {e : Edge} (h : visible I e) : visible J e := by
    rcases h with h|h|h|h
    · exact Or.inl (inc _ h)
    · exact Or.inr (Or.inl (inc _ h))
    · exact Or.inr (Or.inr (Or.inl (inc _ h)))
    · exact Or.inr (Or.inr (Or.inr (inc _ h)))
  have origin {s : State} (short : Mirror.ShortLive s.live) {p u e}
      (hot : (p,u)∈s.live) (br : e∈branches p u) (seen : visible I e) : J p := by
    obtain ⟨d,turn,rfl⟩:=Finset.mem_image.mp br
    have lim:=direction_bounds (short p u hot) (List.mem_toFinset.mp turn)
    rcases onMk.mp seen with h|h|h|h <;> apply spread _ _ h <;> dsimp [Adjacent] <;> omega
  have off {e} (v : visible I e) : e∈offers a t g ↔ e∈offers b u l := by
    simp only [offers,Finset.mem_union,Finset.mem_biUnion,jets _ v]
    apply or_congr_left
    exact ⟨fun ⟨⟨p,r⟩,tip,emit⟩ => ⟨(p,r),(fit.live (origin world tip emit v)).mp tip,emit⟩,
      fun ⟨⟨p,r⟩,tip,emit⟩ => ⟨(p,r),(fit.live (origin localSrc tip emit v)).mpr tip,emit⟩⟩
  have ok {e} (v : visible I e) : e∈free a t g ↔ e∈free b u l := by
    rw [free,free,Finset.mem_filter,Finset.mem_filter,off v,permit _ v,fit.past (see v),fit.past (see ((onOpp _ _).mpr v))]
  have acceptedEq (e) (v : visible I e) : e∈accepted a t g ↔ e∈accepted b u l := by
    rw [accepted,accepted,Finset.mem_filter,Finset.mem_filter,ok v,ok ((onOpp _ _).mpr v)]
  constructor
  · intro e v
    change e∈g.edges∪accepted _ _ _ ↔ e∈l.edges∪accepted _ _ _
    rw [Finset.mem_union,Finset.mem_union,fit.past (see v),acceptedEq e v]
  · intro p r inside
    by_cases event : (p,r)∈(advance a t g).live ∨ (p,r)∈(advance b u l).live
    · have ok:=perm _ _ inside event
      change (p,r)∈arrivals a g.edges _ ↔ (p,r)∈arrivals b l.edges _
      rw [memArrivals,memArrivals,vertex_iff,vertex_iff,star (fun _ v => fit.past (see v)) inside,
        star acceptedEq inside,ok]
    · tauto


end ToothpickGrowth.Room.Frozen.Influence
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

theorem jetSubset (H t : ℕ) (vee : Bool) (a b : ℤ) :
    (trimmed H vee a b).jetsAt t⊆(full H vee).jetsAt t := by
  intro e m; obtain ⟨p,q,j,_,eq⟩:=trimmedJets.mp m
  exact fullJets.mpr ⟨p,q,j,eq⟩
end ToothpickGrowth.Room.Frozen.Horizontal.High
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
    simp only [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨xok,rest⟩:=valid
    intro p
    have step:=ih rest p
    simp only [List.toFinset_cons,Finset.mem_insert,Code.pack,Code.lookup,Nat.testBit_or,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,Bool.and_eq_true,
      Bool.or_eq_true] at step ⊢
    constructor
    · rintro (rfl|prior)
      · exact ⟨xok,Or.inl rfl⟩
      · obtain ⟨v,h⟩:=step.mp prior; exact ⟨v,Or.inr h⟩
    · rintro ⟨pv,eq|yes⟩
      · left; exact c.injective _ _ pv xok eq.symm
      · right; exact step.mpr ⟨pv,yes⟩

theorem addRep {α} [DecidableEq α] {c : Code α} {s q : Finset α} {b mask : ℕ}
    (old : Fits c s b) (new : Fits c q mask) : Fits c (s∪q) (b ||| mask) := by
  intro p; rw [Finset.mem_union,old p,new p]; simp only [Code.lookup,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]; tauto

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
    simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq] at pOK qOK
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
  (List.range h).flatMap fun (j : ℕ)=>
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
  (List.range (2*h)).flatMap fun i=>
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
      ext e; simp only [rearLines,Bool.true_eq,if_true,List.mem_toFinset,List.mem_flatMap,List.mem_range,vRear,Finset.mem_biUnion,Finset.mem_range]
      constructor <;> rintro ⟨i,small,cases⟩ <;> refine ⟨i,small,?_⟩ <;> by_cases v : i+1<h <;> simpa only [v,if_true,if_false,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using cases
  have roof : (roofLines h).toFinset=axialRoofs h := by ext e; simp [roofLines,axialRoofs]
  simpa only [lines,List.toFinset_append,roof,rear]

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
  simp only [directed,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_toFinset]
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
  simp only [liveList,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq,hasNeighbor,matchOld.seen p,Bool.not_eq_true]
  constructor
  · rintro ⟨near,⟨fresh,permit⟩,unique⟩
    refine ⟨fresh,permit,Finset.card_eq_one.mpr ⟨u,?_⟩,near⟩
    ext q; rw [Finset.mem_singleton]
    constructor
    · intro hq; exact (unique (p,q) (hasNeighbor.mpr hq)).resolve_left (fun x=>x rfl)
    · rintro rfl; exact near
  · rintro ⟨fresh,permit,one,near⟩
    refine ⟨near,⟨fresh,permit⟩,?_⟩
    intro ⟨q,v⟩ here
    by_cases x : q=p
    · subst q; right
      obtain ⟨w,e⟩:=Finset.card_eq_one.mp one
      have nv:=hasNeighbor.mp here; rw [e,Finset.mem_singleton] at near nv; exact nv.trans near.symm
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
    obtain ⟨eo,po⟩:=Bool.and_eq_true_iff.mp ok
    have prior:=start s wall _ _ walls.symm eo po rfl rfl
    exact ⟨prior.edges,prior.seen,empty⟩
  | succ n ih =>
    let old:=sourceClock wall jet s.allowed n
    let fs:=entries old.walls (proposals old.live (jet (n+1)))
    let batch:=incoming fs
    change (((old.ok && fs.all ed.valid) && batch.all ed.valid) && (ends batch).all pt.valid)=true at ok
    simp only [Bool.and_eq_true] at ok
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
  simp only [sourceTest,Bool.and_eq_true] at ok
  rw [(sourceCorrect s wall jet walls jets empty noCuts n ok.1).live,List.isEmpty_iff.mp ok.2]; rfl
end ToothpickGrowth.Room.Frozen.CapIndex
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
namespace NativeHighCapsFacts
end NativeHighCapsFacts
open NativeHighCapsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private theorem NativeHighCapsFacts.capMaskSwap (h : ℕ) (a b : ℤ) (p : Point) :
    mask h a b (point h p)=mask h b a p := by
  dsimp [mask,point]
  rw [show p.1+(2*(h:ℤ)-p.2)=p.1+2*(h:ℤ)-p.2 by omega,
      show p.1+2*(h:ℤ)-(2*(h:ℤ)-p.2)=p.1+p.2 by omega]
  by_cases c : p.1+p.2<3*(h:ℤ)+b <;> simp [c]

private theorem NativeHighCapsFacts.capJetSwap {h t : ℕ} {p q : Point} (jet : (p,q)∈axialJets h t) :
    (point h p,point h q)∈axialJets h t := by
  unfold axialJets at jet ⊢
  split at jet
  · rename_i on; rw [if_pos on]
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet ⊢
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right; constructor <;> apply Prod.ext <;> dsimp [point] <;> omega
    · left; constructor <;> apply Prod.ext <;> dsimp [point] <;> omega
  · simp at jet

private theorem NativeHighCapsFacts.capJetFlip {h t : ℕ} {v : Bool} {a b : ℤ} {e : Edge}
    (jet : e∈(trimmed h v a b).jetsAt t) : refl h e∈(trimmed h v b a).jetsAt t := by
  obtain ⟨p,q,pair,good,rfl⟩:=trimmedJets.mp jet
  exact trimmedJets.mpr ⟨point h p,point h q,capJetSwap pair,(capMaskSwap h b a p).trans good,(reflMk _ _ _).symm⟩

theorem capSwap {h t : ℕ} {v : Bool} {a b : ℤ}
    (empty : (run (trimmed h v a b) t).live=∅) :
    (run (trimmed h v b a) t).live=∅ := by
  have wall : Edges (h:ℤ) (Hull.rear h v) := by cases v <;> first | exact rearSym h | exact vRearSym h
  have jet (n : ℕ) : RelEdges h ((trimmed h v a b).jetsAt n) ((trimmed h v b a).jetsAt n) :=
    fun e=>⟨fun m=>by simpa using capJetFlip m,fun m=>capJetFlip m⟩
  have equal:=(crossRun h (trimmed h v a b) (trimmed h v b a) (standardSym h wall).walls jet
    (by intro p u; simp [trimmed,axialCut,withCuts]) (capMaskSwap h a b) (fun _=>rfl) t).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ m
  have old:=(equal p u).mpr m
  rw [empty] at old; simp at old

theorem capSplit {h t : ℕ} {v : Bool}
    (left : ∀a : ℤ, -4≤a → a≤1 → (run (trimmed h v a 1) t).live=∅)
    (both : (run (trimmed h v (-1) (-1)) t).live=∅)
    (a b : ℤ) (ok : CapPair a b) : (run (trimmed h v a b) t).live=∅ := by
  obtain ⟨rfl|rfl|⟨rfl,rfl⟩,al,ar,bl,br⟩:=ok
  · exact capSwap (left b bl br)
  · exact left a al ar
  · exact both

open CapIndex

theorem capNative {h n : ℕ} {v : Bool} {a b : ℤ}
    (ok : sourceTest (lines h v) (jetsList h (mask h a b)) (mask h a b) n=true) :
    (run (trimmed h v a b) n).live=∅ :=
  sourceChecked (trimmed h v a b) _ _ (linesEq h v) (fun n=>jetsExact h (mask h a b) n) rfl (fun _=>rfl) n ok


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem finiteCaps : FiniteCaps where
  straight j lo hi a b ok := by
    apply capSplit _ _ a b ok
    · intro z zl zr
      interval_cases j <;> interval_cases z <;> apply capNative <;> decide +kernel
    · interval_cases j <;> apply capNative <;> decide +kernel
  vee a b ok := by
    apply capSplit _ _ a b ok
    · intro z zl zr
      interval_cases z <;> apply capNative <;> decide +kernel
    · apply capNative; decide +kernel

end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

def actualSumCut (h : ℕ) (c : ℤ) := withCuts (axial h).walls (axialJets h) (insideCap c)
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary
open ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueScaleInputsFacts (smallFull smallSharp)
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueScaleClosureFacts (smallOrdinary smallOffset)
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueCanonicalPocketsFacts (tailClamp)

/-- A crop only has to be quiet when an ordinary oblique chamber reads it.
The additive four is exactly the off-dyadic width defect. -/
def softTime (h : ℕ) := max (h+1) (2*h-4)
end ToothpickGrowth.Room.Frozen.Oblique.Pockets

namespace ToothpickGrowth.DiamondPortal.East.Alignment
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.Room.Frozen.AxialChamber
open ToothpickGrowth.Room.Primary ToothpickGrowth.Room.Frozen.Oblique.Pockets
end ToothpickGrowth.DiamondPortal.East.Alignment

namespace ToothpickGrowth.Room.Frozen.Global
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Horizontal AxialChamber
open ToothpickGrowth.DiamondPortal Oblique.Pockets
end ToothpickGrowth.Room.Frozen.Global
end

section
namespace ToothpickGrowth.Compact.Clock

/-- A branch changes its signed aperture by at most three when it
enters a new axial daughter. The same depth accounts for both signs. -/
def slope : ℕ → ℕ
  | 0 => 2
  | d+1 => 1+9*8^d

def axial (d h : ℕ) := slope d*h-4
def obSlope (d : ℕ) := 4*slope d-2
def oblique (d h : ℕ) := obSlope d*h-7

theorem slopeMin (d : ℕ) : 2≤ slope d := by
  cases d with
  | zero=>decide
  | succ d=>have pos : 0<(8:ℕ)^d:=by positivity
            simp [slope]; omega

theorem slopeNext (d : ℕ) : slope (d+1)+6≤8*slope d := by
  cases d with
  | zero=>decide
  | succ d=>simp [slope,pow_succ];omega

theorem obSlopeEq (d : ℕ) : obSlope d+2=4*slope d := by
  have:=slopeMin d;unfold obSlope;omega

theorem north {Q U V h n d : ℕ} (size : 2≤h)
    (location : Q=3*U+V+2*h) (east : V+2*h≤U) (late : axial d Q≤n+1) :
    axial (d+1) h≤n-(2*(U+V+h)-2) := by
  have a:=slopeMin d
  have nxt:=Nat.mul_le_mul_right h (slopeNext d)
  have u:=Nat.mul_le_mul_right U a
  have v:=Nat.mul_le_mul_right V a
  have h2:=Nat.mul_le_mul_right h a
  have e:=Nat.mul_le_mul_left (slope d) east
  have upper : slope d*Q≤n+5 := by unfold axial at late;omega
  simp only [location,Nat.mul_add,Nat.mul_left_comm] at upper
  have cmp:=Nat.mul_le_mul_left (3*slope d-2) east
  have ident : 3*slope d-2+2=3*slope d := by omega
  have zU:=congrArg (fun x : ℕ=>x*U) ident
  have zV:=congrArg (fun x : ℕ=>x*V) ident
  have zh:=congrArg (fun x : ℕ=>x*h) ident
  have need : slope (d+1)*h+2*(U+V+h)≤n+5 := by nlinarith
  unfold axial;omega

theorem slant {Q S h n d : ℕ} (size : 2≤h)
    (location : Q=3*S+4*h) (late : axial d Q≤n+1) :
    oblique d h≤n-2*(S+h+1) := by
  have a:=slopeMin d
  have s:=Nat.mul_le_mul_right S a
  have upper : slope d*Q≤n+5 := by unfold axial at late;omega
  have oh:=congrArg (fun x:ℕ=>x*h) (obSlopeEq d)
  have needed : obSlope d*h+2*(S+h+1)≤n+7 := by rw [location] at upper;nlinarith
  unfold oblique;omega

theorem far {H U V h t d : ℕ} (size : 2≤h)
    (location : H=3*U+V+2*h) (east : V+2*h≤U) (late : oblique d H≤t) :
    axial (d+1) h≤t-2*(U+V+h) := by
  have a:=slopeMin d
  have b:=obSlopeEq d
  have bound : 6≤obSlope d:=by omega
  have rr:=Nat.mul_le_mul_right (U+V+h) bound
  have hh:=Nat.mul_le_mul_right h a
  have uu:=Nat.mul_le_mul_right U bound
  have vv:=Nat.mul_le_mul_right V bound
  have ee:=Nat.mul_le_mul_left (obSlope d) east
  have upper : obSlope d*H≤t+7 := by unfold oblique at late;omega
  have next:=Nat.mul_le_mul_right h (slopeNext d)
  have oh:=congrArg (fun x:ℕ=>x*h) b
  have need : slope (d+1)*h+2*(U+V+h)≤t+4 := by rw [location] at upper;nlinarith
  unfold axial;omega

/-- The first shifted oblique can already pay for the complete finite
near-apex tails down to offset minus seven. -/
theorem firstHigh {H r h t : ℕ} (size : 2≤h) (proper : 4*h≤H)
    (inside : r+h≤H) (late : oblique 1 H≤t) : 136*h≤t-2*r := by
  change 38*H-7≤t at late;omega

/-- From depth two onward a linear growth in the aperture deviation
is dominated uniformly by the geometric clock slope. -/
theorem nextExact {d : ℕ} (positive : 0<d) : slope (d+1)+7=8*slope d := by
  cases d with
  | zero=>omega
  | succ k=>simp [slope,pow_succ];ring

theorem deepSlope (d : ℕ) (deep : 2≤d) : 32*(3*d+1)+12≤4*slope d := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le deep
  clear deep
  induction v with
  | zero=>decide
  | succ v ih=>
    have step:=nextExact (d:=2+v) (by omega)
    change 32*(3*(2+v+1)+1)+12≤4*slope (2+v+1)
    omega

theorem deepHighOb {H r h t d : ℕ} (deep : 2≤d) (size : 2≤h)
    (proper : 4*h≤H) (inside : r+h≤H) (late : oblique d H≤t) :
    32*(3*d+7)*h≤t-2*r := by
  have slopes:=deepSlope d deep
  have ratio:=obSlopeEq d
  have scalar : 32*(3*d+7)+8≤4*(obSlope d-2) := by omega
  have w:=Nat.mul_le_mul_right h scalar
  have mono:=Nat.mul_le_mul_left (obSlope d-2) proper
  have ss : obSlope d-2+2=obSlope d := by omega
  have mH:=congrArg (fun x:ℕ=>x*H) ss
  have top : obSlope d*H≤t+7 := by unfold oblique at late;omega
  have need : 32*(3*d+7)*h+2*r≤t := by nlinarith only [w,mono,mH,top,inside,size]
  omega

theorem deepHighAx {Q r h n d : ℕ} (deep : 2≤d) (size : 2≤h)
    (proper : 4*h≤Q) (inside : r+h≤2*Q) (late : axial d Q≤n+1) :
    32*(3*d-1)*h≤n-(2*r-2) := by
  have slopes:=deepSlope d deep
  have scalar : 32*(3*d-1)+5≤4*(slope d-4) := by omega
  have w:=Nat.mul_le_mul_right h scalar
  have mono:=Nat.mul_le_mul_left (slope d-4) proper
  have ss : slope d-4+4=slope d := by omega
  have mQ:=congrArg (fun x:ℕ=>x*Q) ss
  have top : slope d*Q≤n+5 := by unfold axial at late;omega
  have need : 32*(3*d-1)*h+2*r≤n := by nlinarith only [w,mono,mQ,top,inside,size]
  omega

end ToothpickGrowth.Compact.Clock
end

section
namespace ToothpickGrowth.Compact.Clock

theorem axTop {Q d n : ℕ} (late : axial d Q≤n+1) : slope d*Q≤n+5 := by
  unfold axial at late;omega

theorem axFloor {Q d n : ℕ} (late : axial d Q≤n+1) : 2*Q≤n+5 :=
  le_trans (Nat.mul_le_mul_right Q (slopeMin d)) (axTop late)

theorem wholeUnderAx {Q d t : ℕ} (deep : 2≤d) (size : 2≤Q) (s : ℤ)
    (bounds : -1-3*(d:ℤ)≤ s ∧ s≤2+3*(d:ℤ))
    (small : (Q:ℤ)≤ s ∨ (Q:ℤ)+s≤5) (late : axial d Q≤t) :
    2*Q+(2*Q+1)^2<t := by
  have slopes:=deepSlope d deep
  have scalar : 4*Q+10≤ slope d := by omega
  have prod:=Nat.mul_le_mul_right Q scalar
  have upper : slope d*Q≤t+4 := by unfold axial at late;omega
  nlinarith only [upper,prod,size]

theorem smallUnderAx {Q r h d n : ℕ} (deep : 2≤d) (size : 2≤h)
    (inside : r+h≤2*Q) (older : h≤Q) (s : ℤ)
    (bounds : -1-3*(d:ℤ)≤ s ∧ s≤2+3*(d:ℤ))
    (small : (h:ℤ)≤ s ∨ s<2-2*(h:ℤ)) (late : axial d Q≤n+1) :
    2*h+(2*h+1)^2<n-2*(r+1) := by
  have slopes:=deepSlope d deep
  have scalar : 4*h+13≤ slope d-4 := by omega
  have prod:=Nat.mul_le_mul_right h scalar
  have mono:=Nat.mul_le_mul_left (slope d-4) older
  have ss : slope d-4+4=slope d := by omega
  have mQ:=congrArg (fun x:ℕ=>x*Q) ss
  have upper:=axTop late
  have lt : 2*h+(2*h+1)^2+2*(r+1)<n := by nlinarith only [upper,prod,mono,mQ,inside,size]
  omega

end ToothpickGrowth.Compact.Clock
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace UpperMaskedAxialFacts
end UpperMaskedAxialFacts
open UpperMaskedAxialFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

private abbrev UpperMaskedAxialFacts.axialMask (h : ℕ) (M : Point→Bool) := withCuts (axial h).walls (axialJets h) M

private theorem UpperMaskedAxialFacts.jetMirror {h n : ℕ} {p u : Point} (m : (p,u)∈axialJets h n) :
    (point h p,point h u)∈axialJets h n := by
  unfold axialJets at m ⊢
  split at m
  · rename_i yes;rw [if_pos yes]
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at m ⊢
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right;constructor <;> apply Prod.ext <;> dsimp [point] <;> omega
    · left;constructor <;> apply Prod.ext <;> dsimp [point] <;> omega
  · simp at m

private theorem UpperMaskedAxialFacts.jetSeen {h n : ℕ} {p u : Point} (m : (p,u)∈axialJets h n) :
    visible h (mkEdge p u) ↔ p.2<(h:ℤ) := by
  rw [visibleMk]
  unfold axialJets at m;split at m
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> omega
  · simp at m

private theorem UpperMaskedAxialFacts.symmetry (h : ℕ) (M : Point→Bool) (sym : ∀p,M (point h p)=M p) :
    Symmetric h (axialMask h M) where
  walls := (standardSym h (rearSym h)).walls
  jets n := by
    have f {e : Edge} (mem : e∈(axialMask h M).jetsAt n) : refl h e∈(axialMask h M).jetsAt n := by
      obtain ⟨⟨p,u⟩,hpu,rfl⟩:=Finset.mem_image.mp mem
      obtain ⟨inlet,allow⟩:=Finset.mem_filter.mp hpu
      exact Finset.mem_image.mpr ⟨(point h p,point h u),Finset.mem_filter.mpr ⟨jetMirror inlet,(sym p).trans allow⟩,(reflMk h p u).symm⟩
    exact fun _=>⟨fun h=>by simpa using f h,f⟩
  seeds := by simp [Records,axialMask,withCuts]
  allowed := sym
  allowsEdge _ := rfl

private theorem UpperMaskedAxialFacts.actualLower (h : ℕ) (M : Point→Bool) :
    axialMask h (fun p=>M p && decide (p.2<(h:ℤ)))=half h (axialMask h M) := by
  have jets (n : ℕ) : (axialMask h (fun p=>M p && decide (p.2<(h:ℤ)))).jetsAt n=
      (half h (axialMask h M)).jetsAt n := by
    ext e;constructor
    · intro hit;obtain ⟨⟨p,u⟩,src,rfl⟩:=Finset.mem_image.mp hit
      obtain ⟨j,allow⟩:=Finset.mem_filter.mp src
      have yes : M p=true := (Bool.and_eq_true_iff.mp allow).1
      have low := (Bool.and_eq_true_iff.mp allow).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p,u),Finset.mem_filter.mpr ⟨j,yes⟩,rfl⟩,(jetSeen j).mpr (of_decide_eq_true low)⟩
    · intro hit;obtain ⟨src,vis⟩:=Finset.mem_filter.mp hit
      obtain ⟨⟨p,u⟩,pr,rfl⟩:=Finset.mem_image.mp src
      obtain ⟨j,yes⟩:=Finset.mem_filter.mp pr
      exact Finset.mem_image.mpr ⟨(p,u),Finset.mem_filter.mpr ⟨j,Bool.and_eq_true_iff.mpr ⟨yes,decide_eq_true ((jetSeen j).mp vis)⟩⟩,rfl⟩
  have j:=funext jets
  cases z : half h (axialMask h M) with
  | mk walls jets seeds allowed gate =>
    simp only [half,axialMask,withCuts,Finset.filter_empty,Script.mk.injEq] at z
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=z
    simp only [axialMask,withCuts,half,Script.mk.injEq,Finset.filter_empty] at j ⊢;tauto

/-- Cutting the upper half out of a horizontally symmetric axial mask
preserves all the directed records retained by that half. -/
theorem upperMaskedLivesInFull (h t : ℕ) (M : Point→Bool) (sym : ∀p,M (point h p)=M p)
    {p u : Point} (hot : (p,u)∈(run (axialMask h (fun q=>M q && decide ((h:ℤ)<q.2))) t).live) :
    (p,u)∈(run (axialMask h M) t).live := by
  let a:=axialMask h M
  have sm:=symmetry h M sym
  have eq:=reflectedMask h t (fun p=>M p && decide ((h:ℤ)<p.2)) (fun p=>M p && decide (p.2<(h:ℤ)))
    (by intro p; rw [sym];congr 1;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];dsimp [point];omega)
  have lower:=(eq (point h p) (point h u)).mp (by simpa using hot)
  change _∈(run (axialMask h (fun p=>M p && decide (p.2<(h:ℤ)))) t).live at lower
  rw [actualLower] at lower
  have sub (n : ℕ) {e : Edge} (yes : e∈a.jetsAt n) : e∈unoriented (axialJets h n) := by
    obtain ⟨r,y,eq⟩:=Finset.mem_image.mp yes;exact Finset.mem_image.mpr ⟨r,(Finset.mem_filter.mp y).1,eq⟩
  have fit:=exactHalf sm (by simp [NoAxis,axialMask,withCuts]) (fun n e y=>(jetFacts h n).1 e (sub n y))
    (by simp [Mirror.ShortLive,axialMask,withCuts]) (fun n e y=>(jetFacts h n).2 e (sub n y)) t
  have out:=((fit.live _ _).mp lower).2
  exact ((runSym sm t).2 p u).mp out

theorem centeredCutIntoDouble (h t : ℕ) (c : ℤ) {p u : Point}
    (hot : (p,u)∈(run (withCuts (axial h).walls (axialJets h) (fun p=>decide ((h:ℤ)<p.2 ∧ p.1+p.2<c))) t).live) :
    (p,u)∈(run (axialCut h (axialRear h) c c) t).live := by
  let M:=fun p : Point=>decide (p.1+p.2<c ∧ p.1+2*(h:ℤ)-p.2<c)
  have sym (p : Point) : M (point h p)=M p := by
    apply Bool.eq_iff_iff.mpr;change decide (_ ∧ _)=true ↔ decide (_ ∧ _)=true
    simp only [decide_eq_true_eq];dsimp [point];omega
  have gates : (fun p : Point=>decide ((h:ℤ)<p.2 ∧ p.1+p.2<c))=
      (fun p=>M p && decide ((h:ℤ)<p.2)) := by
    funext p;apply Bool.eq_iff_iff.mpr
    simp only [M,Bool.and_eq_true,decide_eq_true_eq];omega
  rw [gates] at hot
  exact upperMaskedLivesInFull h t M sym hot

end ToothpickGrowth.Room.Frozen.Horizontal
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace TinyCropsFacts
end TinyCropsFacts
open TinyCropsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

def clippedTop (h : ℕ) (c : ℤ) := withCuts (axial h).walls (axialJets h)
    (fun p=>decide ((h:ℤ)<p.2 ∧ p.1+p.2<c))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private theorem TinyCropsFacts.tables (i : Fin 14) :
    (run (actualSumCut 2 i) 12).live=∅ ∧ (run (actualSumCut 4 i) 12).live=∅ ∧
    (run (clippedTop 2 i) 12).live=∅ ∧ (run (clippedTop 4 i) 12).live=∅ := by
  revert i;decide +kernel

theorem tinyCutLate {h t : ℕ} {c : ℤ} (h2 : h=2 ∨ h=4) (range : 0≤c ∧ c≤13) (late : 12≤t) :
    (run (actualSumCut h c) t).live=∅ ∧ (run (clippedTop h c) t).live=∅ := by
  let i : Fin 14:=⟨c.toNat,by omega⟩
  have eq : ((i:ℕ):ℤ)=c:=by dsimp [i];omega
  have tab:=tables i;rw [eq] at tab
  have both : (run (actualSumCut h c) 12).live=∅ ∧ (run (clippedTop h c) 12).live=∅ := by
    rcases h2 with rfl|rfl
    · exact ⟨tab.1,tab.2.2.1⟩
    · exact ⟨tab.2.1,tab.2.2.2⟩
  have step (M : Point→Bool) (start : (run (withCuts (axial h).walls (axialJets h) M) 12).live=∅) :
      (run (withCuts (axial h).walls (axialJets h) M) t).live=∅ := by
    apply noReturnOfNoJets start _ t late
    intro j after;simp [withCuts,axialJets,unoriented,show ¬j≤2*h by omega]
  exact ⟨step _ both.1,step _ both.2⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

theorem oneSideClosed {h t : ℕ} {c : ℤ} (low : c≤4) :
    (run (oneSide h c) t).live=∅ := by
  apply noReturnOfNoJets (t:=0) rfl _ t (by omega)
  intro n _
  change oneJet h n c=∅
  unfold oneJet
  rw [if_neg (by omega)]

theorem isTwoOrFour (j : ℕ) (hp : 2≤(2:ℕ)^j) : 2^j=2 ∨ 4≤(2:ℕ)^j := by
  by_cases ge : 2≤j
  · right; exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ge
  · interval_cases j <;> norm_num at *
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace PristineAddressesFacts
end PristineAddressesFacts
open PristineAddressesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
private theorem PristineAddressesFacts.gridUV (s : Seed) : 2*(s.H:ℤ)∣(s.U:ℤ) ∧ 2*(s.H:ℤ)∣(s.V:ℤ) := by
  constructor
  · exact_mod_cast seedGridU s
  · exact_mod_cast seedGridV s

private theorem PristineAddressesFacts.dyadicNotTriple (k : ℕ) : ¬(3:ℕ)∣2^k := by
  intro yes
  have bad := (Nat.prime_three.dvd_of_dvd_pow yes)
  exact (by decide : ¬(3:ℕ)∣2) bad

private theorem PristineAddressesFacts.rankSides (s : Seed) : s.V+2*s.H ≤ s.U ∨ s.U=s.V ∨ s.U+2*s.H ≤ s.V := by
  have hp : 0<s.H := by dsimp [Seed.H];positivity
  obtain ⟨a,ha⟩:=seedGridU s;obtain ⟨b,hb⟩:=seedGridV s
  rcases lt_trichotomy b a with lower|same|upper
  · left;have l:=Nat.mul_le_mul_left (2*s.H) (show b+1≤a by omega);rw [Nat.mul_add,Nat.mul_one] at l;omega
  · rw [ha,hb,same];simp
  · right;right;have l:=Nat.mul_le_mul_left (2*s.H) (show a+1≤b by omega);rw [Nat.mul_add,Nat.mul_one] at l;omega

theorem northAsSum (s : Seed) (c : ℤ) (east : s.V+2*s.H ≤ s.U) (t : ℕ) :
    run (northChild s c) t=run (actualSumCut s.H (northCut s c)) t := by
  have hp : 0<s.H:=by dsimp [Seed.H];positivity
  have same (p : Point) (pos : 0≤p.2) : northMask s c p=insideCap (northCut s c) p := by
    apply Bool.eq_iff_iff.mpr;rw [northGate];simp [insideCap];omega
  exact agreeingAxialMasks hp _ _ (fun p inn=>same p (by dsimp [sideInside] at inn;omega))
    (fun _ _ j=>same _ (initialAxialJets j).2.2.1) t
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber

def pocket (o : Point) (D : ℕ) (p : Point) := Hull.vInside D (Shift.pull o p)

theorem pocketFence {o : Point} {D : ℕ} {S : Finset Edge}
    (wall : ∀ e∈(full D true).walls, Shift.edge o e∈S) {p q : Point}
    (inside : pocket o D p) (outside : ¬pocket o D q) (near : Adjacent p q) :
    q∈vertices S ∨ Blocked S (mkEdge p q) := by
  obtain ⟨P,rfl⟩ : ∃P,Shift.put o P=p := ⟨_,Shift.putPull _ _⟩
  obtain ⟨Q,rfl⟩ : ∃Q,Shift.put o Q=q := ⟨_,Shift.putPull _ _⟩
  simp only [pocket,Shift.pullPut] at inside outside
  have adj : Adjacent P Q := by dsimp [Adjacent,Shift.put] at *;omega
  rcases Hull.noExitV inside outside adj with site|block
  · left
    have loc:=(Shift.occupied o (full D true).walls Q).mpr site
    obtain ⟨e,has,ep⟩:=Finset.mem_biUnion.mp loc
    obtain ⟨f,old,rfl⟩:=Finset.mem_image.mp has
    exact Finset.mem_biUnion.mpr ⟨_,wall _ old,ep⟩
  · right
    rw [←Shift.edgeMk]
    exact ⟨(Shift.diag _ _).trans block.1,by rw [Shift.opposite];exact wall _ block.2⟩

theorem staysInCage {s : Script} {start : ℕ} {I : Point→Prop}
    (initialAt : ∀p u,(p,u)∈(run s start).live → I p)
    (noJets : ∀n,start<n → s.jetsAt n=∅)
    (unit : ∀t,Mirror.ShortLive (run s t).live)
    (fence : ∀n,start≤n → ∀p q,I p → ¬I q → Adjacent p q →
      q∈vertices (run s n).edges ∨ Blocked (run s n).edges (mkEdge p q))
    (t : ℕ) (late : start≤t) : ∀p u,(p,u)∈(run s t).live → I p := by
  induction t,late using Nat.le_induction with
  | base=>exact initialAt
  | succ t ge ih =>
    intro p u alive
    by_contra out
    obtain ⟨absent,_,_,nbr⟩:=memArrivals.mp alive
    obtain ⟨e,add,ends⟩:=(neighbor_iff _ _ _).mp nbr
    have raw:=Mirror.acceptedOffer add
    rw [offers,noJets _ (by omega),Finset.union_empty] at raw
    obtain ⟨⟨q,v⟩,hot,br⟩:=Finset.mem_biUnion.mp raw
    obtain ⟨d,step,eq⟩:=Finset.mem_image.mp br
    have inside:=ih q v hot
    have either : (q=p ∨ q.1+d.1=p.1 ∧ q.2+d.2=p.2) := by
      rcases mk_cases q (q.1+d.1,q.2+d.2) with order|order <;> rw [order] at eq <;> subst e <;>
        dsimp at ends <;> rcases ends with ⟨h,h'⟩|⟨h,h'⟩ <;> first | exact Or.inl h | exact Or.inl h' | subst p;simp
    rcases either with yes|coords
    · exact out (yes ▸ inside)
    · have fin : (q.1+d.1,q.2+d.2)=p := Prod.ext coords.1 coords.2
      change mkEdge q (q.1+d.1,q.2+d.2)=e at eq
      rw [fin] at eq
      have bound:=direction_bounds (unit t _ _ hot) (List.mem_toFinset.mp step)
      rcases fence t ge q p inside out (by dsimp [Adjacent];omega) with was|block
      · exact absent was
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).2.2.2 (eq ▸ block)

noncomputable def pocketSites (o : Point) (D : ℕ) : Finset Point :=
  ((Finset.Icc (-(D:ℤ)) (2*(D:ℤ))) ×ˢ (Finset.Icc (0:ℤ) (2*(D:ℤ)))).image (Shift.put o)

theorem inPocketSites {o : Point} {D : ℕ} {p : Point} (h : pocket o D p) : p∈pocketSites o D := by
  refine Finset.mem_image.mpr ⟨Shift.pull o p,?_,Shift.putPull _ _⟩
  have v:=Hull.vertical h
  dsimp [pocket,Hull.vInside,ToothpickGrowth.Room.Oblique.vRank] at h
  simp only [Finset.mem_product,Finset.mem_Icc];omega
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber

def anchor (H D : ℕ) : Point := (2*((H:ℤ)-D),(H:ℤ)-D)
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
abbrev delay (m : ℕ) := 2*m+1

theorem maskLocal {H m : ℕ} {a b : ℤ} {p : Point} (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (roof : p.1≤2*p.2 ∧ p.1≤2*(2*(H:ℤ)-p.2)) (off : mask H a b p≠true) :
    box H (2*(m:ℤ)) p := by
  dsimp [mask] at off;simp only [decide_eq_true_eq] at off
  dsimp [box];simp only [abs_le];omega

theorem jetLocal {H t m : ℕ} {a b : ℤ} {p q : Point} (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (jet : (p,q)∈axialJets H t) (off : mask H a b p≠true) :
    2*(H:ℤ)-(delay m:ℕ)≤p.1 ∧ box H (delay m) p ∧ box H (delay m) q := by
  obtain ⟨x,X,levels,time⟩:=nozzle jet
  have even : t%2=0 := by unfold axialJets at jet;split at jet <;> first | omega | simp at jet
  dsimp [mask] at off;simp only [decide_eq_true_eq] at off
  dsimp [box,delay];simp only [abs_le];push_cast;omega

theorem earlyJetsAt (H t m : ℕ) (vee : Bool) {a b : ℤ} (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (early : t+delay m≤2*H) : (trimmed H vee a b).jetsAt t=(full H vee).jetsAt t := by
  apply Finset.Subset.antisymm (jetSubset H t vee a b)
  intro e h;obtain ⟨p,q,j,eq⟩:=fullJets.mp h
  refine trimmedJets.mpr ⟨p,q,j,?_,eq⟩
  by_contra bad
  have pos:=(jetLocal lo hi j bad).1
  have x:=(nozzle j).1
  omega

theorem earlyAt (H t m : ℕ) (vee : Bool) {a b : ℤ} (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (early : t+delay m≤2*H) : run (trimmed H vee a b) t=run (full H vee) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let A:=trimmed H vee a b
    let B:=full H vee
    let z:=run B t
    have jets:=earlyJetsAt H (t+1) m vee lo hi early
    have raw : offers A (t+1) z=offers B (t+1) z := by unfold offers;rw [show A.jetsAt (t+1)=B.jetsAt (t+1) from jets]
    have good : free A (t+1) z=free B (t+1) z := by unfold free;rw [raw];rfl
    have add : accepted A (t+1) z=accepted B (t+1) z := by unfold accepted;rw [good]
    change advance A (t+1) (run A t)=advance B (t+1) z
    rw [ih (by omega)]
    change (⟨z.edges∪accepted A (t+1) z,arrivals A z.edges (accepted A (t+1) z)⟩ : State)=_
    rw [add];congr 1
    ext r;obtain ⟨p,u⟩:=r
    rw [memArrivals,memArrivals];constructor
    · exact fun w=>⟨w.1,rfl,w.2.2⟩
    · intro w
      have hot : (p,u)∈(run B (t+1)).live := memArrivals.mpr w
      refine ⟨w.1,?_,w.2.2⟩
      change mask H a b p=true
      by_contra bad
      have R:=Hull.roofBound H vee (by dsimp [delay] at early;omega) (t+1) hot
      have near:=(maskLocal lo hi R.2.2 bad).1
      have x:=maxX H vee (t+1) hot
      rw [abs_le] at near
      dsimp [delay] at early;omega

theorem farJetsAt (H t m : ℕ) (vee : Bool) {a b r : ℤ} (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (rr : (delay m:ℤ)≤r) {e : Edge} (seen : CornerReplay.visible (fun p=>¬box H r p) e) :
    e∈(trimmed H vee a b).jetsAt t ↔ e∈(full H vee).jetsAt t := by
  refine ⟨fun z=>jetSubset H t vee a b z,?_⟩
  intro z;obtain ⟨p,q,j,rfl⟩:=fullJets.mp z
  refine trimmedJets.mpr ⟨p,q,j,?_,rfl⟩
  by_contra bad
  obtain ⟨_,P,Q⟩:=jetLocal lo hi j bad
  have f:=boxUp rr P
  have g:=boxUp rr Q
  rcases CornerReplay.onMk.mp seen with h|h|h|h
  · exact h f
  · exact h g
  · exact h ⟨f.1,g.2⟩
  · exact h ⟨g.1,f.2⟩

theorem farAt (H n m : ℕ) (vee : Bool) {a b : ℤ} (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b) (large : delay m≤2*H) :
    CornerReplay.Fits (fun p=>¬box H ((delay m:ℤ)+n) p)
      (run (trimmed H vee a b) (2*H-delay m+n)) (run (full H vee) (2*H-delay m+n)) := by
  induction n with
  | zero =>
    rw [earlyAt H _ m vee lo hi (by omega)]
    exact ⟨fun _=>Iff.rfl,fun _=>Iff.rfl⟩
  | succ n ih =>
    apply Influence.step ih
    · intro p q out near inP
      apply out;simpa only [Nat.cast_succ,←add_assoc] using grow inP near
    · intro e seen;exact farJetsAt H _ m vee lo hi (by omega) seen
    · intro p u out possible
      change mask H a b p=true
      rcases possible with clip|hot
      · exact (memArrivals.mp clip).2.1
      · by_contra bad
        have roof:=Hull.roofBound H vee (by dsimp [delay] at large;omega) (2*H-delay m+n+1) hot
        exact out (boxUp (by dsimp [delay];omega) (maskLocal lo hi roof.2.2 bad))
    · intro e w;rfl
    · exact trimShort H vee a b _
    · exact fullShort H vee _

theorem finalBox {H m : ℕ} {vee : Bool} {a b : ℤ} (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (large : delay m≤2*H) (ordinary : (run (full H vee) (2*H)).live=∅)
    {p u : Point} (hot : (p,u)∈(run (trimmed H vee a b) (2*H)).live) : box H (2*(delay m:ℤ)) p := by
  by_contra out
  have fit:=farAt H (delay m) m vee lo hi large
  rw [Nat.sub_add_cancel large,←two_mul] at fit
  have copy:=(fit.live (u:=u) out).mp hot
  rw [ordinary] at copy;exact Finset.notMem_empty _ copy

end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

theorem lateCapacity (s : Script) (C : Finset Point) (last : ℕ) (empty : s.seeds=∅)
    (jets : ∀n,last<n → s.jetsAt n=∅)
    (cage : ∀n,last<n → ∀p u,(p,u)∈(run s n).live → p∈C) (T : ℕ) (late : last+C.card<T) :
    (run s T).live=∅ := by
  classical
  by_contra hot
  let window:=Finset.Icc (last+1) T
  have one (n : ℕ) (i : n∈window) : ∃r,r∈(run s n).live := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro cold
    have bounds:=Finset.mem_Icc.mp i
    exact hot (noReturnOfNoJets cold (fun m after=>jets m (by omega)) T bounds.2)
  let pick (n : ℕ) := if i : n∈window then Classical.choose (one n i) else ((0,0) : Point×Point)
  have on {n : ℕ} (i : n∈window) : pick n∈(run s n).live := by
    simp [pick,i,Classical.choose_spec (one n i)]
  have count:=Finset.card_le_card_of_injOn (s:=window) (t:=C) (fun n=>(pick n).1)
    (fun n i=>cage n (by have h:=(Finset.mem_Icc.mp i).1;omega) _ _ (on i)) (by
      intro a ha b hb eq
      change (pick a).1=(pick b).1 at eq
      have first:=atMostBirth (liveOld empty (on ha)) (p:=(pick a).1)
        (show ((pick a).1,(pick b).2)∈(run s b).live by rw [eq];exact on hb)
      have second:=atMostBirth (liveOld empty (on hb)) (p:=(pick b).1)
        (show ((pick b).1,(pick a).2)∈(run s a).live by rw [←eq];exact on ha)
      omega)
  dsimp [window] at count
  rw [Nat.card_Icc] at count
  omega

theorem nextPower (n : ℕ) (positive : 0<n) : ∃ j : ℕ, n≤2^j ∧ 2^j<2*n := by
  have existsPower : ∃ j : ℕ, n≤2^j := ⟨n,by have := Nat.lt_two_pow_self (n:=n);omega⟩
  let j:=Nat.find existsPower
  refine ⟨j,Nat.find_spec existsPower,?_⟩
  cases h : j with
  | zero=>simp;omega
  | succ k=>
    have below : ¬n≤2^k := Nat.find_min existsPower (by change k<j;omega)
    rw [pow_succ];omega

end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber
theorem afterLastTrim (H : ℕ) (v : Bool) (a b : ℤ) (n : ℕ) (past : 2*H<n) :
    (trimmed H v a b).jetsAt n=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e m;obtain ⟨p,q,jet,_,_⟩:=trimmedJets.mp m
  have time:=(nozzle jet).2.2.2;omega
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SoftAxNorthFacts
end SoftAxNorthFacts
open SoftAxNorthFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
open ToothpickGrowth.Compact Oblique.Pockets
open ToothpickGrowth.Room.Frozen.AxialChamber.PristineAddressesFacts (gridUV rankSides)

theorem softGrid (s : Seed) {k : ℕ} (width : s.H < 2^k) :
    s.h < k ∧ 2*(s.H:ℤ)∣(((2^k:ℕ):ℤ)) := by
  have smaller := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp width
  have dv : 2*s.H∣(2:ℕ)^k := by change 2*2^s.h∣2^k;rw [←pow_succ'];exact pow_dvd_pow _ (by omega)
  exact ⟨smaller,by exact_mod_cast dv⟩

private theorem SoftAxNorthFacts.smallNorthCrop {s : Seed} {c : ℤ} {t : ℕ} (tiny : s.H=2 ∨ s.H=4)
    (late : 12 ≤ t) (old : 3*(s.H:ℤ) < northCut s c → (run (axial s.H) t).live=∅) :
    (run (northChild s c) t).live=∅ := by
  by_cases full : 3*(s.H:ℤ) < northCut s c
  · apply Finset.eq_empty_iff_forall_notMem.mpr; rintro ⟨p,u⟩ hot
    have hit:=fullNorth s full hot;rw [old full] at hit;exact Finset.notMem_empty _ hit
  by_cases off : northCut s c ≤ 4
  · exact closedNorth s off t
  have pair:=tinyCutLate tiny (by omega : 0 ≤ northCut s c ∧ northCut s c ≤ 13) late
  rcases rankSides s with east|same|west
  · rw [northAsSum s c east];exact pair.1
  · rw [upperMaskChild s c same];exact pair.2
  · exact noNorthWestChild s west t
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
open ToothpickGrowth.Compact
open ToothpickGrowth.Room.Frozen.AxialChamber.PristineAddressesFacts (gridUV dyadicNotTriple)

set_option maxHeartbeats 1000000 in
theorem softSlant {k d n : ℕ} {e : ℤ} (bounds : -1-3*(d:ℤ) ≤ e ∧ e ≤ 2+3*(d:ℤ))
    (trim : e < (2^k:ℕ)) (late : Clock.axial d (2^k) ≤ n+1)
    (old : ∀ j < k, 2 ≤ (2:ℕ)^j → ∀t, 2*2^j ≤ t → (run (oblique (2^j)) t).live=∅)
    (turn : ∀j < k, 2 ≤ (2:ℕ)^j → ∀t, Clock.oblique d (2^j) ≤ t →
      (run (obliqueCut (2^j) (obRear (2^j)) (2*((2^j:ℕ):ℤ)+e-2)) t).live=∅)
    (s : Seed) (hp : 2 ≤ s.H) (inside : s.r+s.H ≤ 2*2^k) :
    (run (slantChild s (((2^k:ℕ):ℤ)+e)) (n-2*(s.r+1))).live=∅ := by
  let Q:=2^k
  let h:=s.H
  let c:ℤ:=Q+e
  let t:=n-2*(s.r+1)
  change (run (slantChild s c) t).live=∅
  rw [slantIsCut]
  have fit : s.r+h ≤ 2*Q:=inside
  have small : h ≤ Q := by dsimp [h,Seed.r] at *;omega
  have offset : slantCut s c=(Q:ℤ)-3*((s.U:ℤ)+s.V)-2*h+e-2 := by dsimp [slantCut,c,h];ring
  by_cases strict : h < Q
  case neg =>
    have top : s.U=0 ∧ s.V=0 ∧ h=Q := by dsimp [h,Seed.r] at *;omega
    apply emptySlantCut;change e < (Q:ℤ) at trim;change slantCut s c ≤ (h:ℤ)+3;omega
  obtain ⟨sk,gq⟩:=softGrid s strict
  by_cases irregular : h+5 < e ∨ e < 2-2*(h:ℤ)
  · by_cases deep : 2 ≤ d
    · exact obliqueCapacity h (by change 0 < s.H;omega) (fun z=>decide (z < slantCut s c)) t (Clock.smallUnderAx deep hp fit small e bounds (by omega) late)
    have tiny : h ≤ 3 := by omega
    exact ToothpickGrowth.DiamondPortal.interstitialSilent h tiny (fun p=>decide (p.1+p.2 < slantCut s c)) (by intro p;change decide (p.2+p.1 < _)=_;rw [add_comm p.2 p.1]) t
  obtain ⟨gu,gv⟩:=gridUV s
  obtain ⟨i,eq⟩:=dvd_sub gq (dvd_mul_of_dvd_right (dvd_add gu gv) (3:ℤ))
  change (Q:ℤ)-3*((s.U:ℤ)+s.V)=2*(h:ℤ)*i at eq
  rcases lt_trichotomy i 2 with low|two|high
  · have bound:=mul_le_mul_of_nonneg_left (show i ≤ (1:ℤ) by omega) (show 0 ≤ 2*(h:ℤ) by omega)
    apply emptySlantCut;change slantCut s c ≤ (h:ℤ)+3;omega
  · subst i
    have loc : Q=3*(s.U+s.V)+4*h := by omega
    rw [show slantCut s c=2*(h:ℤ)+e-2 by omega]
    exact turn s.h sk hp t (Clock.slant hp loc late)
  · have diff : i ≠ 3 := by
      rintro rfl
      apply dyadicNotTriple k
      exact ⟨s.U+s.V+2*h,by change Q=_;omega⟩
    have cap:=mul_le_mul_of_nonneg_left (show (4:ℤ) ≤ i by omega) (show 0 ≤ 2*(h:ℤ) by omega)
    rw [fullSlantCut h (by change 0 < s.H;omega) (by omega)]
    apply old s.h sk hp
    change 2*h ≤ n-2*(s.U+s.V+h+1)
    have global:=Clock.axFloor late
    change 2*Q ≤ n+5 at global
    omega

end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace SoftAxialFacts
end SoftAxialFacts
open SoftAxialFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
open ToothpickGrowth.Compact Oblique.Pockets

private theorem SoftAxialFacts.softLowA {k d T : ℕ} {e : ℤ}
    (pos : 2 ≤ (2:ℕ)^k) (tiny : (2:ℕ)^k=2 ∨ (2:ℕ)^k=4) (shifted : 0 < d)
    (bounds : -1-3*(d:ℤ) ≤ e ∧ e ≤ 2+3*(d:ℤ)) (late : Clock.axial d (2^k) ≤ T) :
    (run (actualSumCut (2^k) (((2^k:ℕ):ℤ)+e)) T).live=∅ := by
  let Q:=2^k
  have cap : Q ≤ 4 := by dsimp [Q];omega
  by_cases deep : 2 ≤ d
  · have slopes:=Clock.deepSlope d deep
    have rate : 30 ≤ Clock.slope d := by omega
    have clock : Clock.slope d*Q ≤ T+4 := by change Clock.slope d*Q-4 ≤ T at late;omega
    have b:=Nat.mul_le_mul_right Q rate
    have a:=Nat.mul_le_mul_right Q cap
    apply axialCapacity Q (by omega) (insideCap _) T
    have qPos : 2 ≤ Q:=pos
    nlinarith only [b,a,clock,qPos]
  have one : d=1 := by omega
  have age : 10*Q-4 ≤ T := by simpa [Q,one,Clock.axial,Clock.slope] using late
  by_cases shut : (Q:ℤ)+e ≤ 0
  · change (run (withCuts (axial Q).walls (axialJets Q) (insideCap ((Q:ℤ)+e))) T).live=∅
    rw [(oneSideWithRoof Q ((Q:ℤ)+e) (by omega) T).2]
    exact oneSideClosed (by omega)
  exact (tinyCutLate tiny (by change 0 ≤ (Q:ℤ)+e ∧ (Q:ℤ)+e ≤ 13;omega) (by change 12 ≤ T;omega)).1
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Compact.Clock

theorem obTop {H d t : ℕ} (late : oblique d H≤t) : obSlope d*H≤t+7 := by
  unfold oblique at late;omega

theorem commonOb {H r h d t : ℕ} (size : 2≤h) (inside : r+h≤H) (half : 2*h≤H)
    (late : oblique d H≤t) : (2*obSlope d-2)*h+2*r≤t+7 := by
  have w:=Nat.mul_le_mul_left (obSlope d-2) half
  have id : obSlope d-2+2=obSlope d := by have:=slopeMin d;have:=obSlopeEq d;omega
  have v:=congrArg (fun q:ℕ=>q*H) id
  have z:=congrArg (fun q:ℕ=>q*h) id
  have id' : 2*obSlope d-2+2=2*obSlope d := by omega
  have z':=congrArg (fun q:ℕ=>q*h) id'
  nlinarith only [w,v,z,z',inside,obTop late]

theorem obFloor {H r h d t : ℕ} (size : 2≤h) (inside : r+h≤H) (half : 2*h≤H)
    (late : oblique d H≤t) : 2*h+6≤t-2*r := by
  have u:=commonOb size inside half late
  have b : 10≤2*obSlope d-2 := by have:=slopeMin d; have:=obSlopeEq d;omega
  have v:=Nat.mul_le_mul_right h b
  omega

theorem smallUnderOb {H r h d t : ℕ} (pos : 0<d) (size : 2≤h)
    (inside : r+h≤H) (half : 2*h≤H) (s : ℤ)
    (bounds : -1-3*(d:ℤ)≤ s ∧ s≤2+3*(d:ℤ))
    (small : (h:ℤ)≤ s ∨ (h:ℤ)<8-2*s)
    (late : oblique d H≤t) : 2*h+(2*h+1)^2<t-2*r := by
  have u:=commonOb size inside half late
  have scalar : 4*h+11≤2*obSlope d-2 := by
    by_cases first : d=1
    · subst d
      change 4*h+11≤74
      omega
    · have z:=deepSlope d (by omega)
      have v:=obSlopeEq d
      omega
  have v:=Nat.mul_le_mul_right h scalar
  have needed : 2*h+(2*h+1)^2+2*r<t := by nlinarith only [u,v,size]
  omega

theorem wholeUnderOb {H d t : ℕ} (deep : 2≤d) (size : 1≤H) (s : ℤ)
    (bounds : -1-3*(d:ℤ)≤ s) (narrow : 2*(H:ℤ)≤13-3*s)
    (late : oblique d H≤t) : 2*H+(2*H+1)^2<t := by
  have z:=deepSlope d deep
  have v:=obSlopeEq d
  have scalar : 4*H+15≤obSlope d := by omega
  have w:=Nat.mul_le_mul_right H scalar
  nlinarith only [w,obTop late,size]

end ToothpickGrowth.Compact.Clock
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- The exceptional terminal oblique snapshots for the offset axial
stream calls. These evaluate the actual cut-on-source native script. -/
def cutAt (h : ℕ) (c : ℤ) : Prop :=
    (run (limited h (obRear h) (fun n=>decide (n<c))) (2*h-2)).live=∅
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem earlyEight : cutAt 8 13 := by unfold cutAt;decide +kernel

end ToothpickGrowth.Room.Frozen.Oblique
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliqueCentralScaleFacts
end ObliqueCentralScaleFacts
open ObliqueCentralScaleFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal

private theorem ObliqueCentralScaleFacts.croppedLater {H : ℕ} (size : 2≤H) {C : ℤ} (cap : C≤2*(H:ℤ)+1)
    (empty : (run (obliqueCut H (obRear H) C) (2*H-2)).live=∅) (t : ℕ) (late : 2*H-2≤t) :
    (run (obliqueCut H (obRear H) C) t).live=∅ := by
  apply noReturnOfNoJets empty _ t late
  intro n after
  change unoriented ((obJets H n).filter _)=∅
  have none : ∀ r∈obJets H n, ¬(decide (r.1.1+r.1.2<C)=true) := by
    intro r port;unfold obJets at port
    split at port
    · simp only [Finset.mem_insert,Finset.mem_singleton] at port
      rcases port with rfl|rfl <;> simp only [decide_eq_true_eq] <;> dsimp [obLip] <;> omega
    · simp at port
  have filtered : ((obJets H n).filter fun r=>decide (r.1.1+r.1.2<C))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r yes;exact none r (Finset.mem_filter.mp yes).1 (Finset.mem_filter.mp yes).2
  rw [filtered];rfl
end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique.FullClock
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary AcceptedReplay
open ToothpickGrowth.Room.Frozen.Oblique.FullClock.ObliqueFullPocketFacts (sourceUpper trackBeyond)

/-- The mirror condition on a retained nozzle already bounds its
physical emission clock, even when the chamber is inspected much later. -/
theorem childInputTime {H k : ℕ} {A : ℤ → Bool} (s : Seed) {e : Edge}
    (jet : e∈(placedPocket H s A).jetsAt (k+1)) : 2*s.r+k≤2*H := by
  obtain ⟨f,local',rfl⟩:=Finset.mem_image.mp jet
  obtain ⟨⟨p,q⟩,masked,rfl⟩:=Finset.mem_image.mp local'
  obtain ⟨socket,valid⟩:=Finset.mem_filter.mp masked
  change (decide ((chart H s p).1<(chart H s p).2) && A ((chart H s p).1+(chart H s p).2))=true at valid
  rw [Bool.and_eq_true] at valid
  have up:=of_decide_eq_true valid.1
  unfold axialJets at socket
  split at socket
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at socket
    rcases socket with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [chart,Seed.r,Seed.y] at up ⊢ <;>omega
  · simp at socket

theorem acceptedEntryAlways {H k : ℕ} (rear : Finset Edge) (A : ℤ→Bool) (sym : Mirror.Edges rear)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed)
    (deadline : s.r<H) (cage : ∀ t a u,(a,u)∈(run (limited H rear A) t).live → a.1≤2*(H:ℤ))
    {e} (track : childWatch H s A e) (add : e∈accepted (limited H rear A) (2*s.r+k+1) (run (limited H rear A) (2*s.r+k))) :
    e∈(placedPocket H s A).jetsAt (k+1) ∨ fromInside (childInterior H s A) (run (limited H rear A) (2*s.r+k)) e := by
  let t:=2*s.r+k
  obtain ⟨a,b,rfl,_,cap,origin⟩:=actualOrigin rear A add
  have fam:=limitedFamily H rear A
  obtain ⟨c,d,edge,_,_,phase,_⟩:=acceptedSource fam (runInvariant fam t) add
  have adj : Adjacent a b := by
    have ne:=phase.1
    rcases in_mk_edge edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [Adjacent] at ne ⊢ <;> omega
  let p:=unchart H s a
  let q:=unchart H s b
  have ca : chart H s p=a := chartUnchart _ _ _
  have cb : chart H s q=b := chartUnchart _ _ _
  have near : Adjacent p q := by dsimp [p,q,unchart,Adjacent] at *;omega
  have tracking : childWatch H s A (mkEdge (chart H s p) (chart H s q)) := by rwa [ca,cb]
  have touches:=touchesInterior s A near tracking
  have off : a.1≠a.2 := by
    rcases origin with jet|⟨u,h,_⟩
    · unfold obJets at jet;split at jet
      next time =>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
        rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [obLip] <;> omega
      next => simp at jet
    · exact (mirrorData rear A sym t).2 _ _ h
  have up:=sourceUpper adj off track
  have permitted : Visible A a := ⟨up,cap⟩
  rcases origin with jet|⟨u,hot,dir⟩
  · have absent:=outerNozzleMiss s up jet
    exact (touches.elim absent.1 absent.2).elim
  · by_cases inside : sideInside (2*s.H) p
    · right;refine ⟨a,u,⟨permitted,inside⟩,hot,Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr dir,?_⟩⟩
      congr 1; apply Prod.ext <;> dsimp <;> omega
    · have toChild:=touches.resolve_left inside
      have real : mkEdge (chart H s p) (chart H s q)∈accepted (limited H rear A) (t+1) (run (limited H rear A) t) := by rwa [ca,cb]
      have rim:=trackBeyond rear A down back s deadline real tracking near toChild inside
      have bound : (chart H s p).1≤2*(H:ℤ) := ca ▸ cage t a u hot
      obtain ⟨n,stamp,seen⟩:=rimBorn rear A down back s rim (ca ▸ permitted.1) (ca ▸ permitted.2) bound
      have birth:=AxialChamber.atMostBirth seen (ca ▸ hot)
      have stop : 2*s.r+k≤2*H := by omega
      have script:=entrantJet rear A down back s rim toChild (ca ▸ permitted) stop (ca ▸ hot) (by rwa [ca,cb])
      left
      have place : mkEdge a b=Shift.edge (childOffset H s) (mkEdge p q) := by rw [Shift.edgeMk,axialChart,axialChart,ca,cb]
      rw [place]
      apply (Shift.memEdges _ _ _).mpr
      apply Finset.mem_image.mpr
      refine ⟨(p,q),Finset.mem_filter.mpr ⟨script,?_⟩,rfl⟩
      change (decide ((chart H s p).1<(chart H s p).2) && A ((chart H s p).1+(chart H s p).2))=true
      rw [ca];simp [up,cap]

theorem physicalPocketAlways {H : ℕ} (rear : Finset Edge) (A : ℤ → Bool) (sym : Mirror.Edges rear) (short : Short rear)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) (deadline : s.r<H)
    (cage : ∀ t a u,(a,u)∈(run (limited H rear A) t).live → a.1≤2*(H:ℤ)) (t : ℕ) :
    Fits (childInterior H s A) (childWatch H s A)
      (run (limited H rear A) (2*s.r+t)) (run (placedPocket H s A) t) := by
  let parent:=limited H rear A
  let child:=placedPocket H s A
  apply runFits parent child (2*s.r) (initialPocketFit rear A short back s deadline) _ t
  intro k
  have walls (r : ℕ) : child.walls⊆(run child r).edges := by
    induction r with
    | zero=>exact fun _ h=>h
    | succ _ ih=>exact ih.trans Finset.subset_union_left
  constructor
  · intro p admissible
    have inside:=(localAdmit H s A p).mpr admissible.1
    change A (p.1+p.2)=child.allowed p
    exact admissible.1.2.trans inside.symm
  · intros;rfl
  · intro e tracked dg;exact watchShadow tracked dg
  · exact walls k
  · intro e tr add dg;exact wideWatchCannotCross rear A down back s deadline tr add dg
  · intro e _ freeE
    apply (acceptance (limitedFamily H rear A)).mpr
    exact Finset.mem_filter.mp freeE
  · intro e _ j;exact physicalChildOffer rear A down back s (childInputTime s j) j
  · intro e tr add;exact acceptedEntryAlways rear A sym down back s deadline cage tr add
  · intro e tr o;exact localOffer o
  · intro e p admitted vacant added touches;exact outerArrivalWatched rear A sym s admitted vacant added touches
  · intro e p admitted vacant added touches;exact localArrivalWatched admitted vacant added touches


theorem ordinaryPocketAlways {H : ℕ} (hp : 0<H) (A : ℤ→Bool)
    (down : ∀{x y : ℤ},x≤y → A y=true → A x=true) (s : Seed) (deadline : s.r<H) (t : ℕ) :
    Fits (childInterior H s A) (childWatch H s A) (run (limited H (obRear H) A) (2*s.r+t))
      (run (placedPocket H s A) t) := by
  apply physicalPocketAlways (obRear H) A (Mirror.canonicalRear H) (rearSizes H).1 down (fun _ w=>staticRear w) s deadline _ t
  intro n a u hot
  have inner:=nativeEnclosure hp A n a u hot;dsimp [obInside] at inner;omega

end ToothpickGrowth.Room.Frozen.Oblique.FullClock
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.Room.Oblique (fromRoom)
open ToothpickGrowth.Room.Frozen.Oblique.ObliqueTrappingFacts (monotone)
open ToothpickGrowth.Room.Frozen.Oblique.ObliqueWingRimFacts (historyIncl)
open ToothpickGrowth.Room.Frozen.Oblique.ObliqueAllWakesFacts (recoverRoom jetAtFront)

theorem delayedStaysAlways {H : ℕ} (rear : Finset Edge) (A : ℤ → Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (s : Seed) {q p : Point} {t : ℕ}
    (interior : sideInside (2*s.H) p) (visibleParent : Visible A (chart H s p))
    (visibleChild : Visible A (chart H s q)) (top : (chart H s p).1≤2*(H:ℤ))
    (late : (chart H s q).1≤(t:ℤ)) (maxX : (chart H s q).1≤2*(H:ℤ))
    (live : (chart H s q,chart H s p)∈(run (limited H rear A) (t+1)).live) :
    sideInside (2*s.H) q := by
  let sc:=limited H rear A
  have fam:=limitedFamily H rear A
  have active:=(runInvariant fam (t+1)).active _ _ live
  have adj : Adjacent q p := by have h:=active.timed.1;dsimp [Adjacent,chart] at h ⊢;omega
  obtain ⟨new,_,_,hit⟩:=memArrivals.mp live
  have canon : ∀ e∈accepted sc (t+1) (run sc t), mkEdge e.1 e.2=e := by
    intro e ad
    obtain ⟨a,b,rfl,_⟩:=acceptedSource fam (runInvariant fam t) ad
    exact canon_mk a b
  have edge:=(neighbor_mk canon _ _).mp hit
  rcases retainedOrRim rear A down back s interior adj visibleChild visibleParent ⟨by omega,top⟩ edge with good|rim
  · exact good
  · obtain ⟨a,clock,occupied⟩:=rimBorn rear A down back s rim visibleChild.1 visibleChild.2 (by omega)
    obtain ⟨e,old,ends⟩:=Finset.mem_biUnion.mp occupied
    exact (new (Finset.mem_biUnion.mpr ⟨e,monotone sc (by omega : a≤t) old,ends⟩)).elim

theorem staysInWingAlways {H t : ℕ} (rear : Finset Edge) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (back : ∀ p∈vertices rear, backSite H p) (p q : Point)
    (prev : inWing p) (admitP : Visible A (fromRoom H p)) (admitQ : Visible A (fromRoom H q))
    (left : 3≤q.1) (late : q.1≤(t:ℤ)) (maxX : q.1≤2*(H:ℤ))
    (live : (fromRoom H q,fromRoom H p)∈(run (limited H rear A) (t+1)).live) : inWing q := by
  let sc:=limited H rear A
  have fam:=limitedFamily H rear A
  have headed := ((runInvariant fam (t+1)).active _ _ live).timed.1
  have near : Adjacent q p := by dsimp [Adjacent,fromRoom] at headed ⊢;omega
  obtain ⟨new,_,_,nbr⟩:=memArrivals.mp live
  have canon : ∀ e∈accepted sc (t+1) (run sc t), mkEdge e.1 e.2=e := by
    intro e hit;obtain ⟨a,b,rfl,_⟩:=acceptedSource fam (runInvariant fam t) hit;exact canon_mk a b
  have edge:=(neighbor_mk canon _ _).mp nbr
  rcases wingRetains rear A down back q p prev near admitQ admitP ⟨left,by omega⟩ edge with good|lip
  · exact good
  · have occupied:=lipMarked rear A down back q lip (by omega) (by omega) admitQ
    have bound : q.1.toNat≤t := by omega
    obtain ⟨e,old,site⟩:=Finset.mem_biUnion.mp occupied
    have oldAt := historyIncl sc bound
    exact (new (Finset.mem_biUnion.mpr ⟨e,oldAt old,site⟩)).elim

theorem nativeWingAlways {H t : ℕ} (hp : 0<H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (p q : Point) (prev : inWing p) (ap : Visible A (fromRoom H p)) (aq : Visible A (fromRoom H q))
    (late : q.1≤(t:ℤ)) 
    (live : (fromRoom H q,fromRoom H p)∈(run (limited H (obRear H) A) (t+1)).live) : inWing q := by
  have geo:=nativeEnclosure hp A _ _ _ live
  have lim : q.1≤2*(H:ℤ) := by dsimp [obInside,fromRoom] at geo;omega
  by_cases left : 3≤q.1
  · exact staysInWingAlways _ A down (fun _ w=>staticRear w) p q prev ap aq left late lim live
  · have inn:=nativeEnclosure hp A _ _ _ live
    dsimp [obInside,fromRoom,inWing] at inn ⊢;omega

theorem allTimeWakes {H k : ℕ} (hp : 0<H) (large : H≤2^k) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true) (t : ℕ) :
    ∀ q p, (q,p)∈(run (limited H (obRear H) A) t).live → q.1<q.2 → q.1<(t:ℤ) →
      inWing (fromRoom H q) ∨ InPocket H k q := by
  let R:=obRear H
  have back : ∀ p∈vertices R,backSite H p := fun _ w=>staticRear w
  let fam:=limitedFamily H R A
  induction t with
  | zero=>simp [run,initial,limited,withCuts]
  | succ t ih=>
    intro q p live upper late
    have finalPos:=nativeEnclosure hp A (t+1) q p live
    have xmax : q.1≤2*(H:ℤ) := by dsimp [obInside] at finalPos;omega
    have mir:=mirrorData (H:=H) R A (Mirror.canonicalRear H) t
    have up:=freshUpperOrigin R A live upper mir.2 mir.1
    have ⟨cp,came⟩:=sourceOfFresh R A live
    have vp : Visible A p := ⟨up,cp⟩
    have vq : Visible A q := ⟨upper,(memArrivals.mp live).2.1⟩
    rcases came with nozzle|⟨u,parent,turn⟩
    · have h:=jetAtFront up nozzle;omega
    · have causal:=((runInvariant fam t).active _ _ parent).early
      have early : p.1≤(t:ℤ) := by dsimp [within] at causal;omega
      have oldPos:=nativeEnclosure hp A t p u parent
      have pmax : p.1<2*(H:ℤ) := by dsimp [obInside] at oldPos;omega
      by_cases front : p.1=(t:ℤ)
      · exact frontDeparture R A down back (by omega) (by omega) parent front up (by omega) turn
      · rcases ih p u parent up (by omega) with exterior|⟨s,size,ends,inside⟩
        · left
          apply nativeWingAlways (t:=t) hp A down (fromRoom H p) (fromRoom H q) exterior
          · rwa [recoverRoom]
          · rwa [recoverRoom]
          · dsimp [fromRoom];omega
          · rwa [recoverRoom,recoverRoom]
        · right;refine ⟨s,size,ends,?_⟩
          apply delayedStaysAlways (t:=t) R A down back s (q:=unchart H s q) (p:=unchart H s p) inside
          · rwa [chartUnchart]
          · rwa [chartUnchart]
          · rw [chartUnchart];omega
          · rw [chartUnchart];omega
          · rwa [chartUnchart]
          · rwa [chartUnchart,chartUnchart]


end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
namespace ObliqueWingBeyondFacts
end ObliqueWingBeyondFacts
open ObliqueWingBeyondFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
open ToothpickGrowth.Room.Oblique (fromRoom)
open ToothpickGrowth.Room.Frozen.Oblique.ObliqueWingEntryFacts (undo)

private theorem ObliqueWingBeyondFacts.wingEntryClock {H t : ℕ} (hp : 0<H) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ},x≤y→A y=true→A x=true) {p q u : Point}
    (vp : Visible A p) (vq : Visible A q) (out : ¬inWing (fromRoom H p)) (inn : inWing (fromRoom H q))
    (lit : (p,u)∈(run (limited H (obRear H) A) t).live)
    (new : (q,p)∈(run (limited H (obRear H) A) (t+1)).live) : t<2*H := by
  let sc:=limited H (obRear H) A
  let fam:=limitedFamily H (obRear H) A
  have nei:=((runInvariant fam (t+1)).active _ _ new).timed.1
  have inner:=nativeEnclosure hp A t p u lit
  have bounds : 3≤p.1 ∧ p.1<2*(H:ℤ) := by dsimp [obInside,inWing,fromRoom] at inner out;omega
  have nod : ∀z∈accepted sc (t+1) (run sc t),mkEdge z.1 z.2=z := by
    intro z active;obtain ⟨a,b,rfl,_⟩:=acceptedSource fam (runInvariant fam t) active;exact canon_mk a b
  have edge:=(neighbor_mk nod _ _).mp (memArrivals.mp new).2.2.2
  have lip:=(wingRetains (obRear H) A down (fun _ w=>staticRear w) (fromRoom H p) (fromRoom H q)
    inn (by dsimp [fromRoom,Adjacent] at nei ⊢;omega) (by rwa [undo]) (by rwa [undo])
    (by dsimp [fromRoom];omega) (by rw [undo,undo];exact mk_swap _ _ ▸ edge)).resolve_left out
  have seen:=lipMarked (obRear H) A down (fun _ w=>staticRear w) (fromRoom H p) lip
    (by dsimp [fromRoom];omega) (by dsimp [fromRoom];omega) (by rwa [undo])
  rw [undo] at seen
  have found:=AxialChamber.atMostBirth seen lit
  dsimp [fromRoom] at found;omega

theorem wingStaysEmpty {H : ℕ} (hp : 0<H) (A : ℤ→Bool)
    (down : ∀{x y : ℤ},x≤y→A y=true→A x=true)
    (closed : ∀p u,p.1<p.2 → inWing (fromRoom H p) → (p,u)∉(run (limited H (obRear H) A) (2*H)).live)
    (T : ℕ) (late : 2*H≤T) : ∀p u,p.1<p.2 → inWing (fromRoom H p) →
      (p,u)∉(run (limited H (obRear H) A) T).live := by
  induction T,late using Nat.le_induction with
  | base=>exact closed
  | succ t after ih=>
    intro p u upper wing live
    let R:=obRear H
    have mir:=mirrorData (H:=H) R A (Mirror.canonicalRear H) t
    have high:=freshUpperOrigin R A live upper mir.2 mir.1
    obtain ⟨prior,way⟩:=sourceOfFresh R A live
    rcases way with jet|⟨v,hot,turn⟩
    · simp [obJets,show ¬t+1≤2*H by omega] at jet
    · by_cases old : inWing (fromRoom H u)
      · exact ih u v high old hot
      · have start:=wingEntryClock hp A down ⟨high,prior⟩ ⟨upper,(memArrivals.mp live).2.1⟩ old wing hot live
        omega

end ToothpickGrowth.Room.Frozen.Oblique
end

section

namespace ToothpickGrowth.Room.Frozen.Oblique
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Primary
open ToothpickGrowth.Room.Oblique (fromRoom)

theorem retireBeyondWidth {H k T : ℕ} (size : 4≤H) (afterWidth : 2*H≤T) (large : H≤2^k) (A : ℤ→Bool)
    (down : ∀ {x y : ℤ}, x≤y → A y=true → A x=true)
    (pockets : ∀ s : Seed, 2 ≤ s.H → s.r+s.H≤2^k → s.r<H → 2*s.r≤T →
      (run (axialPocket H s A) (T-2*s.r)).live=∅)
    (wing : ∀ p u, p.1<p.2 → inWing (fromRoom H p) → (p,u)∉(run (limited H (obRear H) A) (2*H)).live) :
    (run (limited H (obRear H) A) T).live=∅ := by
  let sc:=limited H (obRear H) A
  have clear:=wingStaysEmpty (by omega : 0<H) A down wing T afterWidth
  have frontiers : ∀ p u, (p,u)∈(run sc T).live → p.1<p.2 → False := by
    intro p u live upper
    have geom:=nativeEnclosure (by omega) A T p u live
    have late : p.1<(T:ℤ) := by dsimp [obInside] at geom;omega
    rcases allTimeWakes (by omega) large A down T p u live upper late with ext|⟨s,size,ends,inside⟩
    · exact clear p u upper ext live
    · have op : s.r<H := by dsimp [sideInside,unchart] at inside;dsimp [obInside] at geom;omega
      have openTime : 2*s.r≤T := by dsimp [sideInside,unchart] at inside;omega
      let t:=T-2*s.r
      have tc : 2*s.r+t=T := by dsimp [t];omega
      have allowed : A (p.1+p.2)=true := by
        obtain ⟨n,clock⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : T≠0)
        have l : (p,u)∈(run sc (n+1)).live := by rwa [clock] at live
        exact (memArrivals.mp l).2.1
      have loc : childInterior H s A p:=⟨⟨upper,allowed⟩,inside⟩
      have sub:=(FullClock.ordinaryPocketAlways (by omega : 0<H) A down s op t).tips (u:=u) loc
      have placed:=sub.mp (by rwa [tc] : (p,u)∈(run sc (2*s.r+t)).live)
      rw [localTrajectory] at placed
      change (p,u)∈Shift.edges _ (run _ t).live at placed
      have closed : (run (axialPocket H s A) t).live=∅:=pockets s size ends op openTime
      simpa [closed,Shift.edges] using placed
  let P:Point→Bool:=fun p=>A (p.1+p.2)
  have flip : ∀ p : Point,P p.swap=P p := by intro p;dsimp [P];rw [add_comm]
  have clean : Mirror.CleanScript (Mirror.cutRoom H P) :=
    ⟨by intro p u m;simp [Mirror.cutRoom] at m,fun n=>((Mirror.obliqueInlets H n).keep P flip).noLoops⟩
  have paired:= (Mirror.cleanRun (Mirror.cutSymmetric H P flip) clean T).paired
  have axis:=(mirrorData (H:=H) (obRear H) A (Mirror.canonicalRear H) T).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ live
  by_cases pos : p.1<p.2
  · exact frontiers p u live pos
  · have notAxis:=axis _ _ live
    exact frontiers p.swap u.swap (paired p u live) (by dsimp;omega)
end ToothpickGrowth.Room.Frozen.Oblique
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace ObliqueNegativeAgesFacts
end ObliqueNegativeAgesFacts
open ObliqueNegativeAgesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem ObliqueNegativeAgesFacts.eightSmall : (run (obliqueCut 8 (obRear 8) 10) 16).live=∅ ∧
    (run (obliqueCut 8 (obRear 8) 12) 16).live=∅ := by decide +kernel
theorem classifyNegative {h m : ℕ} (mature : 2*m+8≤h) {a b : ℤ}
    (ra : Band h (-(m:ℤ)-3) a) (rb : Band h 1 b) :
    (a≤4 ∨ b≤4 ∨ (a≤2*(h:ℤ)+2 ∧ b≤2*(h:ℤ)+2)) ∨
    Proper h a b (-(m:ℤ)-3) ∨ Proper h b a 1 ∨ (High h a (-(m:ℤ)-3) ∧ High h b 1) := by
  dsimp [Band] at ra rb
  dsimp [Proper,High]
  rcases ra with q|q|q|q <;> rcases rb with r|r|r|r <;> omega

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
namespace SoftObliqueFacts
end SoftObliqueFacts
open SoftObliqueFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Compact
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueCentralScaleFacts (croppedLater)
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueNegativeAgesFacts (eightSmall)

set_option maxHeartbeats 900000 in
private theorem SoftObliqueFacts.softNarrow {k d T : ℕ} {s : ℤ} (pos : 4 ≤ (2:ℕ)^k)
    (range : -1-3*(d:ℤ) ≤ s ∧ s ≤ 2+3*(d:ℤ)) (phase : s%3 ≠ 0)
    (narrow : 2*((2^k:ℕ):ℤ) ≤ 13-3*s) (late : Clock.oblique d (2^k) ≤ T) :
    (run (obliqueCut (2^k) (obRear (2^k)) (2*((2^k:ℕ):ℤ)+s-2)) T).live=∅ := by
  let H:=2^k
  change (run (obliqueCut H (obRear H) (2*(H:ℤ)+s-2)) T).live=∅
  by_cases deep : 2 ≤ d
  · exact obliqueCapacity H (by omega) (fun x=>decide (x < 2*(H:ℤ)+s-2)) T (Clock.wholeUnderOb deep (by omega) s range.1 narrow late)
  have cap : H ≤ 12 := by change 2*(H:ℤ) ≤ 13-3*s at narrow;omega
  have exp : k < 4 := by by_contra! ge;exact (by omega : ¬16 ≤ H) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ge)
  have widths : H=4 ∨ H=8 := by change 2^k=4 ∨ 2^k=8;interval_cases k <;> norm_num at *
  have slope : 6 ≤ Clock.obSlope d := by have:=Clock.obSlopeEq d;have:=Clock.slopeMin d;omega
  have upper:=Clock.obTop late
  change Clock.obSlope d*H ≤ T+7 at upper
  have times:=Nat.mul_le_mul_right H slope
  change 2*(H:ℤ) ≤ 13-3*s at narrow
  rcases widths with a|a
  · apply emptySlantCut;omega
  · rw [a]
    have sel : s= -4 ∨ s= -2 ∨ s= -1 := by omega
    rcases sel with rfl|rfl|rfl
    · apply noReturnOfNoJets (t:=16) (by exact eightSmall.1) _ _ (by omega)
      intro j past;simp [obliqueCut,withCuts,obJets,unoriented,show ¬j ≤ 2*8 by omega]
    · apply noReturnOfNoJets (t:=16) (by exact eightSmall.2) _ _ (by omega)
      intro j past;simp [obliqueCut,withCuts,obJets,unoriented,show ¬j ≤ 2*8 by omega]
    · exact croppedLater (by decide) (by decide) earlyEight T (by omega)
end ToothpickGrowth.Room.Frozen.Oblique.Pockets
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

namespace CutInterface.FixedCages
open OMA.S_oeis_a194433

/-- If all admitted late daughter families retire at their observed clocks,
the fixed outer oblique and cropped straight terminal snapshots follow. -/
def H4 : Prop :=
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
let S o h c:=R o h (fun p=>c=0 || cap c p)
let Q o h c:=(S o h c (2*h-if o || c=0 then 0 else 4)).2=∅
let fixed(h:ℕ):=let w:=h-2;let a:ℤ:=2*w+2
 (2≤h→Q true h 0)∧(4≤h→∀e∈({0,a,a+2}:Finset ℤ),Q true w e)∧(8≤h→∀e∈({-1,1,2}:Finset ℤ),Q false h (h+e))
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (cap c) T).2=∅)→
∀k:ℕ,(∀j<k,let h:=2^j;fixed h∧(2≤h→Q false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
 let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
 ∀i:ℕ,i<2*d-1→E (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→
 (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀p u:Point,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(S true h c (2*h)).2)→fixed (2^k)
end CutInterface.FixedCages
end

section

namespace ToothpickGrowth.NativeSplit.Complete
open OMA.S_oeis_a194433
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Room.Frozen.ChamberSnapshots.ChamberSnapshotsFacts (rearAx rearOb nozzlesAx nozzlesOb)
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
end ToothpickGrowth.NativeSplit.Complete

end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.High
namespace RearLinksFacts
end RearLinksFacts
open RearLinksFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber

private theorem RearLinksFacts.earlierRoof {h d : ℕ} (fits : d≤h) {e : Edge} (yes : e∈axialRoofs d) :
    Shift.edge (anchor h d) e∈axialRoofs h := by
  obtain ⟨i,idx,member⟩:=Finset.mem_biUnion.mp yes
  have lt:=Finset.mem_range.mp idx
  have placed (b : Bool) (i : ℕ) :
      Shift.put (anchor h d) (sideLip d b i)=sideLip h b (2*(h-d)+i) := by
    cases b <;> apply Prod.ext <;> dsimp [Shift.put,anchor,sideLip] <;> omega
  apply Finset.mem_biUnion.mpr
  refine ⟨2*(h-d)+i,Finset.mem_range.mpr (by omega),?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at member ⊢
  rcases member with rfl|rfl
  · left; simp only [Shift.edgeMk,placed,Nat.add_assoc]
  · right; simp only [Shift.edgeMk,placed,Nat.add_assoc]

/-- The lower staircase has an upward edge at each point and a rightward
edge at all but its first point. Reflection supplies the upper staircase.
The translated upper and lower roofs already belong to the initial history. -/
theorem rearLinksIff (h d t : ℕ) (fits : d≤h) :
    (∀ e∈(full d true).walls, Shift.edge (anchor h d) e∈(run (Frozen.axial h) t).edges) ↔
    (∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      let p : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
      mkEdge p (p+z)∈(run (Frozen.axial h) t).edges) := by
  let localPoint (i : ℕ) : Point := (1-(i:ℤ),i)
  let physical (i : ℕ) : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
  let place := Shift.put (anchor h d)
  have loc (i : ℕ) : place (localPoint i)=physical i := by
    apply Prod.ext <;> dsimp [place,Shift.put,anchor,localPoint,physical] <;> omega
  have add (i : ℕ) (z : Point) : place (localPoint i+z)=physical i+z := by
    apply Prod.ext <;> dsimp [place,Shift.put,anchor,localPoint,physical] <;> omega
  have mk (i : ℕ) (z : Point) : Shift.edge (anchor h d) (mkEdge (localPoint i) (localPoint i+z))=
      mkEdge (physical i) (physical i+z) := by rw [Shift.edgeMk]; change mkEdge (place _) (place _)=_; rw [loc,add]
  have both (i : ℕ) : localPoint (i+1)+(1,0)=localPoint i+(0,1) := by
    apply Prod.ext <;> dsimp [localPoint] <;> omega
  have flip (v : Point) : place (point d v)=point h (place v) := by
    apply Prod.ext <;> dsimp [place,anchor,Shift.put,point] <;> omega
  change _ ↔ ∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
    mkEdge (physical i) (physical i+z)∈(run (Frozen.axial h) t).edges
  constructor
  · intro wall i small z step
    rw [←mk]
    apply wall
    change _∈vRear d∪axialRoofs d
    apply Finset.mem_union_left
    rcases step with rfl|⟨positive,rfl⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_range.mpr small,?_⟩
      dsimp only
      split <;> simp [localPoint]
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_range.mpr (by omega),?_⟩
      dsimp only
      have ceq : localPoint (j+1)=(-(j:ℤ),(j:ℤ)+1) := by
        apply Prod.ext <;> dsimp [localPoint] <;> omega
      have beq : localPoint j+(0,1)=(1-(j:ℤ),(j:ℤ)+1) := by
        apply Prod.ext <;> dsimp [localPoint] <;> omega
      rw [if_pos small,both,ceq,beq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (mk_swap _ _)))
  · intro link e member
    rcases Finset.mem_union.mp member with rear|roof
    · have listed (i : ℕ) (small : i<d) (z : Point) (step : z=(0,1) ∨ (0 < i ∧ z=(1,0))) :
          mkEdge (place (localPoint i)) (place (localPoint i+z))∈(run (Frozen.axial h) t).edges := by
        rw [loc,add];exact link i small z step
      have reflected {a b : Point} (hit : mkEdge (place a) (place b)∈(run (Frozen.axial h) t).edges) :
          mkEdge (place (point d a)) (place (point d b))∈(run (Frozen.axial h) t).edges := by
        rw [flip,flip,←reflMk]
        exact ((runSym (standardSym h (rearSym h)) t).1 _).mpr hit
      obtain ⟨i,idx,seg⟩:=Finset.mem_biUnion.mp rear
      have small:=Finset.mem_range.mp idx
      let a : Point := (1-(i:ℤ),i)
      let b : Point := (1-(i:ℤ),(i:ℤ)+1)
      let c : Point := (-(i:ℤ),(i:ℤ)+1)
      have ceq : localPoint (i+1)=c := by apply Prod.ext <;> dsimp [c,localPoint] <;> omega
      have beq : localPoint i+(0,1)=b := by apply Prod.ext <;> dsimp [b,localPoint] <;> omega
      have up : mkEdge (place a) (place b)∈(run (Frozen.axial h) t).edges := by
        simpa only [beq] using listed i small (0,1) (Or.inl rfl)
      have across (next : i+1<d) : mkEdge (place b) (place c)∈(run (Frozen.axial h) t).edges := by
        have hit:=listed (i+1) next (1,0) (Or.inr ⟨by omega,rfl⟩)
        rw [both,beq,ceq] at hit
        exact mk_swap _ _ ▸ hit
      change e∈(if i+1<d then
        {mkEdge a b,mkEdge b c,mkEdge (point d a) (point d b),mkEdge (point d b) (point d c)}
        else {mkEdge a b,mkEdge (point d a) (point d b)}) at seg
      split at seg <;> rename_i next <;> simp only [Finset.mem_insert,Finset.mem_singleton] at seg
      · rcases seg with rfl|rfl|rfl|rfl <;> rw [Shift.edgeMk]
        · exact up
        · exact across next
        · exact reflected up
        · exact reflected (across next)
      · rcases seg with rfl|rfl <;> rw [Shift.edgeMk]
        · exact up
        · exact reflected up
    · exact wallsRemain (Frozen.axial h) t (Finset.mem_union_right _ (earlierRoof fits roof))

end ToothpickGrowth.Room.Frozen.Horizontal.High

namespace CutInterface.RearLinks
open OMA.S_oeis_a194433
def proposedH4 : Prop :=
  let R (o:Bool) (h:ℕ) (c:ℤ) t :=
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
     Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
      let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
    (2≤h → (R true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (R true w c (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (R false h ((h:ℤ)+e) (2*h-4)).2=∅)
  ∀ k:ℕ, (∀ j<k, let h:ℕ:=2^j; stopped j ∧ (2≤h → (R false h 0 (2*h)).2=∅) ∧
    ∀ l<j,let d:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
      mkEdge p (p+z)∈(R false h 0 (2*(h-d)+2)).1) →
    (∀ i≤k, ∀ h:ℕ, 4≤h → (h=2^i ∨ h+2=2^i) → ∀ c:ℤ, (c=0 ∨ (h:ℤ)+7<3*(c-h)) →
      ∀ p u:Point, p.1<p.2 → p.1≤2*((h:ℤ)+1-p.2) → (p,u)∉(R true h c (2*h)).2) →
    stopped k

end CutInterface.RearLinks


namespace ToothpickGrowth.NativeSplit.CageCoordinates
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
end ToothpickGrowth.NativeSplit.CageCoordinates
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber

/-- A point this far back from the apex must also be at least twice
its vertical displacement from the roof. -/
theorem tighterPocket {H D m : ℕ} {a b : ℤ} (hp : 0 < H) (wide : 2*(m+1) ≤ D)
    {p u : Point} (loc : box H (2*(delay m:ℤ)) p) (hot : (p,u)∈(run (trimmed H false a b) (2*H)).live) :
    pocket (anchor H D) D p := by
  have roof:=(Oblique.capturedAxial H hp (mask H a b) (2*H) p u hot).1
  dsimp [sideInside] at roof
  dsimp [box,delay] at loc
  simp only [abs_le] at loc
  dsimp [pocket,Hull.vInside,ToothpickGrowth.Room.Oblique.vRank,anchor,Shift.pull]
  omega

noncomputable def cageSites (D : ℕ) : Finset Point :=
  ((Finset.Icc (-(D:ℤ)) (2*(D:ℤ))) ×ˢ (Finset.Icc (0:ℤ) (2*(D:ℤ)))).filter fun p=>
    2 < p.1+min p.2 (2*(D:ℤ)-p.2) ∧ p.1 ≤ 2*p.2 ∧ p.1 ≤ 2*(2*(D:ℤ)-p.2)

theorem smallCageTotals : (cageSites 4).card=34 ∧ (cageSites 8).card=162 ∧ (cageSites 16).card=706 := by
  decide +kernel

theorem inTightCage {o : Point} {D : ℕ} {p : Point} (inside : pocket o D p) :
    p∈(cageSites D).image (Shift.put o) := by
  obtain ⟨z,inRect,eq⟩:=Finset.mem_image.mp (inPocketSites inside)
  apply Finset.mem_image.mpr
  refine ⟨z,Finset.mem_filter.mpr ⟨inRect,?_⟩,eq⟩
  rw [←eq] at inside
  change Hull.vInside D (Shift.pull o (Shift.put o z)) at inside
  rw [Shift.pullPut] at inside
  exact inside
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High.Check44
namespace TrimPrefixFacts
end TrimPrefixFacts
open TrimPrefixFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 CapIndex Primary Forward AxialChamber

def scene := trimmed 32 false (-4) 1
def program := mask 32 (-4) 1
def listing := sourceClock (lines 32 false) (jetsList 32 program) program 44

/-- Site occupancy of the straight room at the pre-crop checkpoint. -/
def occupiedBits : ℕ := (0x30000000000000000000000000000000c80000000000000000000000000000035000000000000000000000000000000db8000000000000000000000000000034b00000000000000000000000000000db7800000000000000000000000000034d30000000000000000000000000000db6c80000000000000000000000000034b2b000000000000000000000000000db4d68000000000000000000000000034d34500000000000000000000000000db6dbb800000000000000000000000034af4ab0000000000000000000000000db5bb7d80000000000000000000000034d16d3d000000000000000000000000db6ed6ca8000000000000000000000034b2b32b300000000000000000000000db4d54d6c800000000000000000000034d343344b0000000000000000000000db6db4dbb680000000000000000000034af4b34aad000000000000000000000db5bb4db7da8000000000000000000034d12d34d39300000000000000000000c06ededb6c6c80000000000000000003002ab34b2bab0000000000000000000c00d561b4d6d680000000000000000030004040d34445000000000000000000c00000006dbbbb8000000000000000030000000034aaab00000000000000000c000000001b7ff5800000000000000030000000000d33310000000000000000c00000000006ccc08000000000000001000000000002aaa10000000000000000c00000000006ccc0800000000000000030000000000d333100000000000000000c000000001b7ff58000000000000000030000000034aaab000000000000000000c00000006dbbbb80000000000000000030004040d344450000000000000000000c00d561b4d6d680000000000000000003002ab34b2bab00000000000000000000c06ededb6c6c8000000000000000000034d12d34d393000000000000000000000db5bb4db7da80000000000000000000034af4b34aad0000000000000000000000db6db4dbb6800000000000000000000034d343344b00000000000000000000000db4d54d6c8000000000000000000000034b2b32b3000000000000000000000000db6ed6ca80000000000000000000000034d16d3d0000000000000000000000000db5bb7d800000000000000000000000034af4ab00000000000000000000000000db6dbb8000000000000000000000000034d345000000000000000000000000000db4d680000000000000000000000000034b2b0000000000000000000000000000db6c800000000000000000000000000034d300000000000000000000000000000db78000000000000000000000000000034b000000000000000000000000000000db800000000000000000000000000000350000000000000000000000000000000c80000000000000000000000000000003 <<< 297)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem check : (listing.ok && (listing.sites==occupiedBits)) = true := by decide +kernel

private theorem TrimPrefixFacts.unpack (ok : Bool) (x y : ℕ) (h : (ok && (x==y))=true) : ok=true ∧ x=y := by
  simpa only [Bool.and_eq_true,beq_iff_eq] using h

theorem occupied : CapIndex.Fits pt (vertices (run scene 44).edges) occupiedBits := by
  obtain ⟨good,same⟩:=unpack listing.ok listing.sites occupiedBits check
  have pair := sourceCorrect scene (lines 32 false) (jetsList 32 program) (linesEq 32 false)
      (jetsExact 32 program) rfl (fun _=>rfl) 44 good
  exact Eq.mp (congrArg (CapIndex.Fits pt (vertices (run scene 44).edges)) same) pair.seen

noncomputable def candidates := (cageSites 16).filter fun q=>
  !pt.lookup occupiedBits (Shift.put (anchor 32 16) q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem remaining : candidates.card=610 := by decide +kernel

end ToothpickGrowth.Room.Frozen.Horizontal.High.Check44
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
namespace OldCageSitesFacts
end OldCageSitesFacts
open OldCageSitesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber
private theorem OldCageSitesFacts.oldTip {s : Script} {t n b : ℕ} {p u : Point}
    (bits : CapIndex.Fits CapIndex.pt (vertices (run s t).edges) b)
    (yes : CapIndex.pt.lookup b p=true) (tip : (p,u)∈(run s n).live) : n≤t :=
  atMostBirth ((bits p).mpr yes) tip
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.High
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- These are the two actual inherited lifetime allowances for near-full
axial pockets in the relaxed induction. -/
def Slack (h : ℕ) (a b : ℤ) (t : ℕ) : Prop :=
  (-1 ≤ a ∧ -1 ≤ b ∧ 6*h-4 ≤ t) ∨ (-4 ≤ a ∧ -4 ≤ b ∧ 22*h-7 ≤ t)
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

/-- A nonterminal dyadic chamber ends at least one full stride before the
last chamber, including in the off-dyadic parent of half-width 2^k−2. -/
theorem nonfinalSlack {k H T : ℕ} (s : Seed) (early : s.r+s.H < 2^k)
    (defect : 2^k≤ H+2) (past : 2*H≤T) : 6*s.H-4 ≤ T-2*s.r := by
  have exponent:=childSmaller s early.le
  have endGrid : (2*s.H) ∣ s.r+s.H := by
    obtain ⟨u,eu⟩:=seedGridU s
    obtain ⟨v,ev⟩:=seedGridV s
    exact ⟨u+v+1,by rw [Seed.r,eu,ev];ring⟩
  have totalGrid : (2*s.H) ∣ 2^k := by
    change 2*2^s.h ∣ (2:ℕ)^k
    rw [←pow_succ'];exact pow_dvd_pow _ exponent
  obtain ⟨a,eqA⟩:=endGrid
  obtain ⟨b,eqB⟩:=totalGrid
  have ord : a<b := by
    rw [eqA,eqB] at early
    exact Nat.lt_of_mul_lt_mul_left early
  have space:=Nat.mul_le_mul_left (2*s.H) (Nat.succ_le_of_lt ord)
  rw [Nat.mul_succ,←eqA,←eqB] at space
  omega

/-- At depth zero a nontrivial high far cut has four child half-widths in
the width identity. Its inherited scalar budget has leading slope six. -/
theorem firstFarSlack {H U V h r T : ℕ} (width : H=3*U+V+4*h) (origin : r=U+V+h)
    (due : ToothpickGrowth.Compact.Clock.oblique 0 H≤T) : 22*h-7≤T-2*r := by
  change 6*H-7≤T at due
  omega

end ToothpickGrowth.Room.Frozen.Oblique.Pockets
end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueScaleInputsFacts (smallFull smallSharp)
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueScaleClosureFacts (smallOrdinary smallOffset)
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueCanonicalPocketsFacts (tailClamp)

structure CageFacts (k : ℕ) : Prop where
  axial (j : ℕ) : j<k → 4≤(2:ℕ)^j → (run (Frozen.axial (2^j)) (2*2^j)).live=∅
  minus (j : ℕ) : j<k → 8≤(2:ℕ)^j →
    (run (oneSide (2^j) (((2^j:ℕ):ℤ)-1)) (softTime (2^j))).live=∅
  plus (j : ℕ) : j<k → 8≤(2:ℕ)^j →
    (run (oneSide (2^j) (((2^j:ℕ):ℤ)+1)) (softTime (2^j))).live=∅

theorem CageFacts.fullAt {k} (w : CageFacts k) (j t : ℕ) (older : j<k) (late : 2*2^j≤t) :
    (run (Frozen.axial (2^j)) t).live=∅ := by
  have base : (run (Frozen.axial (2^j)) (2*2^j)).live=∅ := by
    by_cases big : 4≤(2:ℕ)^j
    · exact w.axial j older big
    · have bound : j<2 := by by_contra! no;exact big (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) no)
      exact smallFull ⟨j,bound⟩
  apply noReturnOfNoJets base _ t late
  intro n after;simp [Frozen.axial,axialJets,unoriented,show ¬n≤2*2^j by omega]


theorem CageFacts.cropAt {k} (w : CageFacts k) (j : ℕ) (older : j<k)
    (e : ℤ) (pair : e= -1 ∨ e=1) (t : ℕ) (late : softTime (2^j)≤t) :
    (run (oneSide (2^j) (((2^j:ℕ):ℤ)+e)) t).live=∅ := by
  let h:=2^j
  have late' : max (h+1) (2*h-4)≤t:=late
  have no (i : ℕ) (ge : h < i) : oneJet h i ((h:ℤ)+e)=∅ := by
    unfold oneJet;rw [if_neg (by omega)]
  by_cases big : 8≤h
  · have done : (run (oneSide h ((h:ℤ)+e)) (softTime h)).live=∅ := by
      rcases pair with rfl|rfl
      · simpa only [h,sub_eq_add_neg] using w.minus j older big
      · exact w.plus j older big
    apply noReturnOfNoJets done _ t late
    intro i hi;apply no;unfold softTime at hi;omega
  · have exp : j<3 := by by_contra! high;exact big (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high)
    have lim : h<5 := by change 2^j<5;interval_cases j <;> decide
    have facts:=smallSharp ⟨h,lim⟩
    have done : (run (oneSide h ((h:ℤ)+e)) (h+1)).live=∅ := by
      rcases pair with rfl|rfl
      · simpa [sub_eq_add_neg] using facts.1
      · exact facts.2
    apply noReturnOfNoJets done _ t (by omega)
    intro i hi;exact no i (by omega)
theorem cagePockets {k H T : ℕ} (finite : Bool) (f : ℤ)
    (shape : H=2^k ∨ H+2=2^k) (complete : 2*H≤T)
    (fmin : -4≤f) (uncut : finite=false → f=1)
    (oddOff : H≠2^k → f= -1 ∨ f=1)
    (ordinary : ∀ g<k, ∀ t,2*2^g≤t → (run (axial (2^g)) t).live=∅)
    (mirror : ∀ g<k, ∀ t,softTime (2^g)≤t →
      (run (oneSide (2^g) (((2^g:ℕ):ℤ)+mirrorOffset k H)) t).live=∅)
    (proper : ∀ s : Seed, s.h<k → 2 ≤ s.H → 2^k=3*s.U+s.V+2*s.H → s.V+2*s.H≤ s.U →
      10*s.H≤T-2*s.r+2+2*(2^k-H) → f<(s.H:ℤ) →
      (run (oneSide s.H ((s.H:ℤ)+f)) (T-2*s.r)).live=∅)
    (nearFull : ∀ g<k, 4≤2^g → ∀ a b t, Tail (2^g) f a → Tail (2^g) (mirrorOffset k H) b →
      (a≤3*((2^g:ℕ):ℤ) ∨ b≤3*((2^g:ℕ):ℤ)) → 2*2^g+2≤t →
      (H=2^k → 2*2^g+6≤t) → 6*2^g-4≤t → (run (cut (2^g) a b) t).live=∅)
    (largeOffset : ∀ s : Seed, 2≤ s.H → s.h<k → (s.H:ℤ)≤f →
      (run (cut s.H (input k finite f s) (near (2^k) s (mirrorOffset k H))) (T-2*s.r)).live=∅) :
    ∀ s : Seed, 2 ≤ s.H → s.r+s.H≤2^k → s.r<H → 2*s.r≤T →
      (run (axialPocket H s (program k H finite f)) (T-2*s.r)).live=∅ := by
  have start : 2*H≤T+2 := by omega
  intro s sz finish opens arrived
  rw [physical]
  let P:ℕ:=2^k
  let m:=mirrorOffset k H
  let a:=input k finite f s
  let b:=near P s m
  let t:=T-2*s.r
  change (run (cut s.H a b) t).live=∅
  have sk:=childSmaller s finish
  have hp : 0<s.H := by omega
  have mm : -1≤ m ∧ m≤1 := by change -1≤(H:ℤ)-((2^k:ℕ):ℤ)+1 ∧ (H:ℤ)-((2^k:ℕ):ℤ)+1≤1;omega
  have ra : Band s.H f a:=inputBand finite f uncut s finish
  have rb : Band s.H m b:=(bands s finish f m).2
  have finalBound (l : s.r+s.H=P) : b≤(s.H:ℤ)+1 := by
    change near (2^k) s ((H:ℤ)-((2^k:ℕ):ℤ)+1)≤(s.H:ℤ)+1
    rw [lastPair s l];omega
  rcases widths s sz with two|sz4
  · by_cases last : s.r+s.H=P
    · apply asleep _ t;have h:=finalBound last;omega
    · have bud:=earlyBudget s sz (by dsimp [P] at last;omega) shape start
      rw [two];apply sizeTwo (by dsimp [t];omega)
      intro six
      by_cases dyadic : H=2^k
      · have hi:=bud.2 dyadic;dsimp [t];omega
      · have ofst:=oddOff dyadic;have bLow : m= -1 := by change (H:ℤ)-((2^k:ℕ):ℤ)+1= -1;omega
        dsimp [Band] at ra rb;omega
  by_cases small : (s.H:ℤ)≤f
  · exact largeOffset s sz sk small
  rcases classify sz4 fmin (lt_of_not_ge small) mm ra rb with closed|one|opposite|⟨fa,fb⟩
  · exact asleep closed t
  · by_cases shut : b≤2*(s.H:ℤ)+2
    · apply asleep _ t;have:=one.2.1;omega
    have enabled : finite=true := by
      cases finite
      · have q:=one.1;change 3*(s.H:ℤ)+1=(s.H:ℤ)+f at q;omega
      · rfl
    have eq : far P s f=(s.H:ℤ)+f := by simpa [a,input,enabled] using one.1
    have bud:=farAge s eq (lt_of_not_ge shut) mm.2 (by omega : H≤2^k) start
    apply singleEmpty hp a b one.2.1 one.2.2
    rw [one.1];exact proper s sk sz (farProperAddress s eq) bud.1 bud.2.1 (lt_of_not_ge small)
  · by_cases closed : b≤4
    · exact asleep (Or.inr (Or.inl closed)) t
    apply swapEmpty
    apply singleEmpty hp b a opposite.2.1 opposite.2.2
    rw [opposite.1]
    apply mirror s.h sk
    change max (s.H+1) (2*s.H-4)≤T-2*s.r
    apply max_le _ (by omega)
    by_cases last : s.r+s.H=P
    · exact lastMirrorBudget s sz4 last shape start (lt_of_not_ge closed)
    · have bud:=(earlyBudget s sz (by dsimp [P] at last;omega) shape start).1;omega
  · have last : s.r+s.H≠P := by
      intro l;have endB:=finalBound l
      dsimp [High] at fb;omega
    have bud:=earlyBudget s sz (by dsimp [P] at last;omega) shape start
    by_cases high : 3*(s.H:ℤ)<a ∧ 3*(s.H:ℤ)<b
    · rw [fullRun hp high.1 high.2];exact ordinary s.h sk t (by change 2*s.H≤t;dsimp [t];omega)
    · rw [clampRun hp]
      exact nearFull s.h sk (by change 4≤ s.H;omega) _ _ t (tailClamp fa) (tailClamp fb)
        (by change clamp s.H a≤3*(s.H:ℤ) ∨ clamp s.H b≤3*(s.H:ℤ);unfold clamp;omega) bud.1 bud.2 (nonfinalSlack (k:=k) (H:=H) (T:=T) s (by dsimp [P] at last;omega) (by omega) complete)
theorem cageUnit {k H T : ℕ} (older : CageFacts k) {f : ℤ} (offset : f= -1 ∨ f=1)
    (shape : H=2^k ∨ H+2=2^k) : FarDue k H T f := by
  intro s under size _ _ clock
  apply older.cropAt s.h under _ offset
  change max (s.H+1) (2*s.H-4)≤_
  omega
end ToothpickGrowth.Room.Frozen.Oblique.Pockets

namespace ToothpickGrowth.Room.Frozen.Global
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Horizontal AxialChamber ToothpickGrowth.DiamondPortal Oblique.Pockets
end ToothpickGrowth.Room.Frozen.Global
end

section
namespace ToothpickGrowth.Room.Frozen.Horizontal.High
namespace SixteenTailFacts
end SixteenTailFacts
open SixteenTailFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary AxialChamber

private theorem SixteenTailFacts.cageBound (D : ℕ) : (cageSites D).card≤(3*D+1)*(2*D+1) := by
  unfold cageSites
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
  have dx : (2*(D:ℤ)+1-(-(D:ℤ))).toNat=3*D+1 := by omega
  have dy : (2*(D:ℤ)+1-0).toNat=2*D+1 := by omega
  rw [dx,dy]
end ToothpickGrowth.Room.Frozen.Horizontal.High
end

section

namespace ToothpickGrowth.NativeSplit.Cage
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open AxialChamber Oblique Oblique.Pockets
open ToothpickGrowth.Room.Frozen.ChamberSnapshots.ChamberSnapshotsFacts (rearAx nozzlesAx)

def board (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) :=
  let P (p : Point):=decide (c=0 ∨ p.1+p.2<c)
  ChamberSnapshots.evolve (ChamberSnapshots.rear o h ∪ ChamberSnapshots.crown o h) ∅
    (fun n=>((ChamberSnapshots.nozzles o h n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P t

theorem live (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) :
    (board o h c t).2=ChamberSnapshots.room o h c t := rfl

theorem edges (h t : ℕ) : (board false h 0 t).1=(run (Frozen.axial h) t).edges := by
  let s := withCuts (ChamberSnapshots.rear false h ∪ ChamberSnapshots.crown false h)
    (ChamberSnapshots.nozzles false h) (fun p=>decide ((0:ℤ)=0 ∨ p.1+p.2<0))
  have prior : (board false h 0 t).1=(run s t).edges :=
    congrArg Prod.fst (ChamberSnapshots.scriptState s rfl t)
  have script : s=Frozen.axial h := by
    dsimp only [s]
    rw [rearAx,show ChamberSnapshots.nozzles false h=axialJets h from funext (nozzlesAx h)]
    change withCuts (axialRear h ∪ axialRoofs h) (axialJets h) _ = Frozen.axial h
    simp [withCuts,Frozen.axial,unoriented]
  rwa [script] at prior

def Stopped (j : ℕ) : Prop :=
  let h:ℕ:=2^j; let w:=h-2
  (2≤h → (board true h 0 (2*h)).2=∅) ∧
  (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (board true w c (2*w)).2=∅) ∧
  (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (board false h ((h:ℤ)+e) (2*h-4)).2=∅)

def Old (k : ℕ) : Prop := ∀ j<k, let h:ℕ:=2^j
  Stopped j ∧ (2≤h → (board false h 0 (2*h)).2=∅) ∧
  ∀ l<j,let d:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
    let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
    mkEdge p (p+z)∈(board false h 0 (2*(h-d)+2)).1

def Observation (i : ℕ) : Prop := ∀ h:ℕ,4≤h → (h=2^i ∨ h+2=2^i) → ∀ c:ℤ,
  (c=0 ∨ (h:ℤ)+7<3*(c-h)) → ∀ p u:Point,p.1<p.2 → p.1≤2*((h:ℤ)+1-p.2) →
  (p,u)∉(board true h c (2*h)).2

theorem literalIff : CutInterface.RearLinks.proposedH4 ↔ ∀ k:ℕ,Old k →
    (∀ i≤k,Observation i) → Stopped k := Iff.rfl

def Wing (k : ℕ) : Prop := ∀ h : ℕ,4≤h → (h=2^k ∨ h+2=2^k) → ∀ finite f,
  (finite=true → (h:ℤ)+7<3*(((2^k:ℕ):ℤ)+1+f)) → ∀ p u : Point, p.1<p.2 →
  p.1≤2*((h:ℤ)+1-p.2) → (p,u)∉(run (limited h (obRear h) (program k h finite f)) (2*h)).live

theorem wing {k : ℕ} (obs : Observation k) : Wing k := by
  intro h big shape finite f wide p u up ang
  cases finite
  · have no:=obs h big shape 0 (Or.inl rfl) p u up ang
    rw [live,ChamberSnapshots.full] at no
    change (p,u)∉(run (limited h (obRear h) (fun _=>true)) (2*h)).live
    rw [noLimit];exact no
  · let c : ℤ:=((2^k:ℕ):ℤ)+h+1+f
    have far:=(wide rfl)
    have same : c-(h:ℤ)=((2^k:ℕ):ℤ)+1+f := by dsimp only [c];ring
    have enough : (h:ℤ)+7<3*(c-h) := by rw [same];exact far
    have pos : 0<c := by omega
    have no:=obs h big shape c (Or.inr enough) p u up ang
    rw [live,Complete.clippedO _ _ (by omega)] at no
    exact no

theorem originalOb {K : ℕ} (old : Old K) (j : ℕ) (lt : j<K) (big : 2≤(2:ℕ)^j) :
    (run (oblique (2^j)) (2*2^j)).live=∅ := by
  have done:=(old j lt).1.1 big
  rw [live,ChamberSnapshots.full] at done
  exact done

theorem facts {K : ℕ} (old : Old K) (k : ℕ) (le : k≤K) : CageFacts k := by
  have trim (j : ℕ) (lt : j<k) (big : 8≤(2:ℕ)^j) (e : ℤ) (small : e= -1 ∨ e=1) :
      (run (oneSide (2^j) (((2^j:ℕ):ℤ)+e)) (softTime (2^j))).live=∅ := by
    let h:ℕ:=2^j
    have done:=(old j (by omega)).1.2.2 big e (by rcases small with rfl|rfl <;> simp)
    have positive : 0<(h:ℤ)+e := by change 8≤h at big;omega
    have depth : (h:ℤ)+e≤2*(h:ℤ)-1 := by change 8≤h at big;omega
    rw [live,Complete.clippedA _ _ (ne_of_gt positive)] at done
    change (run (withCuts (Frozen.axial h).walls (axialJets h) (insideCap ((h:ℤ)+e))) (2*h-4)).live=∅ at done
    rw [(oneSideWithRoof h _ depth _).2] at done
    have tm : softTime h=2*h-4 := by unfold softTime;change 8≤h at big;omega
    rw [show 2^j=h by rfl,tm];exact done
  refine ⟨?_,?_,?_⟩
  · intro j lt big
    have done:=(old j (by omega)).2.1 (by omega : 2≤(2:ℕ)^j)
    rw [live,ChamberSnapshots.full] at done;exact done
  · intro j lt big
    simpa only [sub_eq_add_neg] using trim j lt big (-1) (Or.inl rfl)
  · intro j lt big
    exact trim j lt big 1 (Or.inr rfl)

end ToothpickGrowth.NativeSplit.Cage
end

section

namespace ToothpickGrowth.NativeSplit.CageCoordinates
open OMA.S_oeis_a194433
/-- Resolving each daughter address into its parent coordinates converts the
two cap thresholds in the bit-addressed statement into their original placed
thresholds. The argument applies to any room observation on the native grid. -/
theorem lateInPlacedCoordinates
    (room : Bool → ℕ → (Point → Bool) → ℕ → Finset Edge)
    (alive : ℕ → ℕ → Prop)
    (bits : ∀ i j : ℕ, i &&& j=0 → alive i j)
    (numeric : ∀ (k T : ℕ) (c : ℤ), let Q : ℕ := 2^k
      8≤Q → 5<c → c<2*(Q:ℤ) → c+2≤(T:ℤ) →
      (∀ n, T-1≤n → n≤T → ∀ a i j : ℕ, i &&& j=0 →
        let h := 2^a; let U := 2*h*i; let V := 2*h*j; let r := U+V+h
        2≤h → r+h≤2*Q →
        (3 ≤ r → 2*r-2<n → room false h (fun p => decide
          (V+(h:ℤ)<U+p.2 ∧ p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))=∅) ∧
        (2*r+2<n → room true h (fun p => decide
          (p.1+p.2<c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))=∅)) →
      room false Q (fun p => decide (p.1+p.2<c)) T=∅) :
    ∀ (k T : ℕ) (c : ℤ), let Q : ℕ := 2^k
      8≤Q → 5<c → c<2*(Q:ℤ) → c+2≤(T:ℤ) →
      (∀ n, T-1≤n → n≤T → ∀ a i j : ℕ, alive i j →
        let w := 2^a; let U := i*2^(a+1); let V := j*2^(a+1); let r := U+V+w
        2≤w → r+w≤2*Q →
        (3 ≤ r → 2*r-2<n → room false w (fun p =>
          let x := 1+((U:ℤ)-V-w)+p.2; let y := 2*(r:ℤ)-4+p.1
          decide (1<x ∧ x+y<c)) (n-(2*r-2))=∅) ∧
        (2*(r+1)<n → room true w (fun p =>
          let x := 2*(U:ℤ)+V+w+2+p.1; let y := (U:ℤ)+2*V+w+p.2
          decide (x+y<c)) (n-2*(r+1))=∅)) →
      room false Q (fun p => decide (p.1+p.2<c)) T=∅ := by
  intro k T c Q span bottom top time windows
  apply numeric k T c span bottom top time
  intro n near last a i j disjoint
  let w : ℕ := 2^a
  let U : ℕ := 2*w*i
  let V : ℕ := 2*w*j
  let r : ℕ := U+V+w
  dsimp only
  intro size fit
  have same (l : ℕ) : l*2^(a+1)=2*w*l := by dsimp only [w]; rw [pow_succ']; ac_rfl
  have old := windows n near last a i j (bits i j disjoint)
  dsimp only at old
  rw [same i,same j] at old
  have nodes := old size fit
  have north :
      (fun p : Point => decide ((V:ℤ)+w<U+p.2 ∧ p.1+p.2<c-3*U-V-w+3)) =
      (fun p : Point => decide (1<1+((U:ℤ)-V-w)+p.2 ∧
        (1+((U:ℤ)-V-w)+p.2)+(2*(r:ℤ)-4+p.1)<c)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,r,Nat.cast_add]
    omega
  have slant :
      (fun p : Point => decide (p.1+p.2<c-3*(U:ℤ)-3*V-2*w-2)) =
      (fun p : Point => decide ((2*(U:ℤ)+V+w+2+p.1)+((U:ℤ)+2*V+w+p.2)<c)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  constructor
  · intro age opens
    change room false w _ (n-(2*r-2))=∅
    rw [north]
    exact nodes.1 age opens
  · intro opens
    change room true w _ (n-(2*r+2))=∅
    rw [slant,show 2*r+2=2*(r+1) by omega]
    exact nodes.2 (by change 2*r+2<n at opens; omega)

end ToothpickGrowth.NativeSplit.CageCoordinates

namespace ToothpickGrowth.NativeSplit.CageCoordinates
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1

/-- An unbroken run of staircase edges is equivalent to the upward and
rightward links at its lower corners, for any physical edge history. -/
theorem zigzagLinks (h d : ℕ) (S : Finset Edge) :
    (let q (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
     ∀ i : ℕ, i<2*d-1 → mkEdge (q i) (q (i+1))∈S) ↔
    (∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
     let p : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
     mkEdge p (p+z)∈S) := by
  let q (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
  let p (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
  change (∀ i : ℕ, i<2*d-1 → mkEdge (q i) (q (i+1))∈S) ↔
    (∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      mkEdge (p i) (p i+z)∈S)
  have even (i : ℤ) : q (2*i)=p i := by apply Prod.ext <;> dsimp [p,q] <;> omega
  have up (i : ℤ) : q (2*i+1)=p i+(0,1) := by apply Prod.ext <;> dsimp [p,q] <;> omega
  have left (i : ℤ) : q (2*i-1)=p i+(1,0) := by apply Prod.ext <;> dsimp [p,q] <;> omega
  constructor
  · intro chain i lt z dir
    rcases dir with rfl|⟨pos,rfl⟩
    · have edge := chain (2*i) (by omega)
      simpa only [Nat.cast_mul,Nat.cast_ofNat,even,up] using edge
    · have edge := chain (2*i-1) (by omega)
      rw [show ((2*i-1:ℕ):ℤ)=2*(i:ℤ)-1 by omega,
        show 2*(i:ℤ)-1+1=2*(i:ℤ) by omega,left,even,mk_swap] at edge
      exact edge
  · intro links i idx
    by_cases parity : i%2=0
    · let j : ℕ := i/2
      have same : (i:ℤ)=2*(j:ℤ) := by dsimp [j]; omega
      rw [same,even,up]
      exact links j (by dsimp [j]; omega) (0,1) (Or.inl rfl)
    · let j : ℕ := i/2+1
      have same : (i:ℤ)=2*(j:ℤ)-1 := by dsimp [j]; omega
      rw [same,show 2*(j:ℤ)-1+1=2*(j:ℤ) by omega,left,even,mk_swap]
      exact links j (by dsimp [j]; omega) (1,0) (Or.inr ⟨by dsimp [j];omega,rfl⟩)

end ToothpickGrowth.NativeSplit.CageCoordinates
end

section

namespace ToothpickGrowth.Room.Frozen.Horizontal.High.WithWall
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber
open ToothpickGrowth.Room.Frozen.Horizontal.High.OldCageSitesFacts (oldTip)
open ToothpickGrowth.Room.Frozen.Horizontal.High.SixteenTailFacts (cageBound)

/-- All earlier dyadic walls required at this straight-room width. -/
def WallAtWidth (k : ℕ) : Prop :=
  ∀ j, 2≤(2:ℕ)^j → j<k → ∀ {e : Edge}, e∈(full (2^j) true).walls →
    Shift.edge (anchor (2^k) (2^j)) e∈(run (axial (2^k)) (2*(2^k-2^j)+2)).edges
theorem trappedInCount {k j m : ℕ} {a b : ℤ} (installed : WallAtWidth k) (lo : -(m:ℤ) ≤ a) (hi : -(m:ℤ) ≤ b)
    (sub : j < k) (wide : 2*(m+1) ≤ (2:ℕ)^j)
    (ordinary : (run (axial (2^k)) (2*2^k)).live=∅) (t : ℕ)
    (late : 2*2^k ≤ t) {p u : Point} (live : (p,u)∈(run (trimmed (2^k) false a b) t).live) :
    p∈(cageSites (2^j)).image (Shift.put (anchor (2^k) (2^j))) := by
  let H:ℕ:=2^k
  let D:ℕ:=2^j
  change 2*(m+1) ≤ D at wide
  have smaller : D < H:=Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) sub
  have hp : 0 < H:=by dsimp [H];positivity
  let o:=anchor H D
  let s:=trimmed H false a b
  let start:=2*(H-D)+2
  have prefixEq:=earlyAt H start m false lo hi (by dsimp [start,delay];omega)
  have wall (n : ℕ) (past : 2*H ≤ n) (e : Edge) (w : e∈(full D true).walls) :
      Shift.edge o e∈(run s n).edges := by
    have atStart:=installed j (by change 2 ≤ D;omega) sub w
    change Shift.edge o e∈(run (full H false) start).edges at atStart
    rw [←prefixEq] at atStart
    have keep:=currentSubset s start (n-start) atStart
    rwa [Nat.add_sub_of_le (by dsimp [start];omega : start ≤ n)] at keep
  have noJets:=afterLastTrim H false a b
  have contained:=staysInCage (s:=s) (start:=2*H) (I:=pocket o D)
    (fun _ _ hot=>tighterPocket hp wide (finalBox (H:=H) (vee:=false) lo hi (by dsimp [delay];omega) ordinary hot) hot)
    noJets (trimShort H false a b) (fun n ge _ _ p q adj=>pocketFence (wall n ge) p q adj)
  exact inTightCage (contained t late p u live)

theorem countTimeout {k j m : ℕ} {a b : ℤ} (installed : WallAtWidth k) (lo : -(m:ℤ) ≤ a) (hi : -(m:ℤ) ≤ b)
    (sub : j < k) (wide : 2*(m+1) ≤ (2:ℕ)^j) (ordinary : (run (axial (2^k)) (2*2^k)).live=∅)
    (t : ℕ) (late : 2*2^k+(cageSites (2^j)).card < t) :
    (run (trimmed (2^k) false a b) t).live=∅ := by
  apply lateCapacity _ ((cageSites (2^j)).image (Shift.put (anchor (2^k) (2^j)))) (2*2^k) rfl
      (afterLastTrim _ _ _ _) (fun n ge p u live=>trappedInCount installed lo hi sub wide ordinary n (by omega) live) t
  exact lt_of_le_of_lt (Nat.add_le_add_left Finset.card_image_le _) late

theorem thirtyTwoAll {a b : ℤ} (installed : WallAtWidth 5) (lo : -4≤a) (hi : -4≤b) (ordinary : (run (axial 32) 64).live=∅) (t : ℕ) (late : 675 ≤ t) :
    (run (trimmed 32 false a b) t).live=∅ := by
  have shared : run (trimmed 32 false a b) 44=run Check44.scene 44 :=
    (earlyAt 32 44 4 false lo hi (by decide)).trans (earlyAt 32 44 4 false (a:=-4) (b:=1) (by decide) (by decide) (by decide)).symm
  have known : CapIndex.Fits CapIndex.pt (vertices (run (trimmed 32 false a b) 44).edges) Check44.occupiedBits := by
    rw [shared];exact Check44.occupied
  let o:=anchor 32 16
  refine lateCapacity _ (Check44.candidates.image (Shift.put o)) 64 rfl (afterLastTrim 32 false a b) ?_ t ?_
  · intro n ge p u live
    have ins:=trappedInCount (k:=5) (j:=4) (m:=4) (a:=a) (b:=b) installed lo hi (by decide)
      (by decide) ordinary n (by change 64 ≤ n;omega) live
    obtain ⟨q,member,equal⟩:=Finset.mem_image.mp ins
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨member,?_⟩,equal⟩
    change (!CapIndex.pt.lookup Check44.occupiedBits (Shift.put o q))=true
    rw [show Shift.put o q=p from equal]
    cases hit : CapIndex.pt.lookup Check44.occupiedBits p with
    | false=>rfl
    | true=>have birth:=oldTip (s:=trimmed 32 false a b) (t:=44) (n:=n) (b:=Check44.occupiedBits) (p:=p) (u:=u) known hit live
            omega
  · have bound:=Finset.card_image_le (s:=Check44.candidates) (f:=Shift.put o)
    rw [Check44.remaining] at bound
    omega

theorem tailSixteen (k m : ℕ) {a b : ℤ} (installed : WallAtWidth k) (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (ordinary : (run (axial (2^k)) (2*2^k)).live=∅)
    (t : ℕ) (late : 16*(m+1)*2^k≤t) :
    (run (trimmed (2^k) false a b) t).live=∅ := by
  let H:ℕ:=2^k
  obtain ⟨j,wide,near⟩:=nextPower (2*(m+1)) (by omega)
  let D:ℕ:=2^j
  change 2*(m+1)≤D at wide
  change D<2*(2*(m+1)) at near
  change 16*(m+1)*H≤t at late
  have Hpos : 0<H := by dsimp [H];positivity
  have ge : 1≤j := by
    by_contra! small
    have zero : j=0:=by omega
    simp [D,zero] at wide; omega
  have even : 2∣D := by change 2^(1:ℕ)∣2^j;exact pow_dvd_pow _ ge
  obtain ⟨half,twice⟩:=even
  have gap : D+2≤4*(m+1) := by omega
  by_cases whole : H≤D
  · have sq:=Nat.mul_le_mul_right H (show H+2 ≤ 4*(m+1) by omega)
    exact axialCapacity H Hpos (mask H a b) t (by nlinarith)
  have below : j<k := by
    by_contra! h
    exact whole (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)
  have doubleH : 2*D≤H := by
    change 2*2^j≤2^k
    rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) below
  apply countTimeout (j:=j) (m:=m) installed lo hi below wide ordinary
  change 2*H+(cageSites D).card<t
  have card:=cageBound D
  have sc:=Nat.mul_le_mul_right H gap
  have sq:=Nat.mul_le_mul_right D doubleH
  nlinarith

theorem linearFromSixteen (k m : ℕ) {a b : ℤ} (installed : WallAtWidth k) (lo : -(m:ℤ)≤a) (hi : -(m:ℤ)≤b)
    (ordinary : (run (axial (2^k)) (2*2^k)).live=∅)
    (t : ℕ) (late : 32*(m+1)*2^k≤t) : (run (trimmed (2^k) false a b) t).live=∅ := by
  apply tailSixteen k m installed lo hi ordinary t
  exact (Nat.mul_le_mul_right _ (by omega : 16*(m+1)≤32*(m+1))).trans late

theorem sevenFromSixteen (k : ℕ) {a b : ℤ} (installed : WallAtWidth k) (lo : -7≤a) (hi : -7≤b)
    (ordinary : (run (axial (2^k)) (2*2^k)).live=∅)
    (t : ℕ) (late : 136*2^k≤t) : (run (trimmed (2^k) false a b) t).live=∅ :=
  tailSixteen k 7 installed lo hi ordinary t (by omega)

theorem sumLinear (k m : ℕ) {c : ℤ} (installed : WallAtWidth k) (low : 3*((2^k:ℕ):ℤ)-(m:ℤ)≤c)
    (ordinary : (run (axial (2^k)) (2*2^k)).live=∅) (t : ℕ) (late : 32*(m+1)*2^k≤t) :
    (run (actualSumCut (2^k) c) t).live=∅ := by
  let H : ℕ:=2^k
  have eq:=Oblique.Pockets.singleRun (h:=H) (by dsimp [H];positivity) c (3*(H:ℤ)+1) (Or.inl (by omega)) t
  change (run (Oblique.Pockets.mono H c) t).live=∅
  rw [←eq]
  have q:=linearFromSixteen k m installed (a:=c-3*(H:ℤ)) (b:=1) (by change 3*(H:ℤ)-m≤c at low;omega) (by omega) ordinary t late
  change (run (Oblique.Pockets.cut H (3*(H:ℤ)+(c-3*(H:ℤ))) (3*(H:ℤ)+1)) t).live=∅ at q
  rwa [show 3*(H:ℤ)+(c-3*(H:ℤ))=c by ring] at q

theorem centeredLinear (k m : ℕ) {c : ℤ} (installed : WallAtWidth k) (low : 3*((2^k:ℕ):ℤ)-(m:ℤ)≤c)
    (ordinary : (run (axial (2^k)) (2*2^k)).live=∅) (t : ℕ) (late : 32*(m+1)*2^k≤t) :
    let H : ℕ:=2^k
    (run (withCuts (axial H).walls (axialJets H) (fun p=>decide ((H:ℤ)<p.2 ∧ p.1+p.2<c))) t).live=∅ := by
  let H : ℕ:=2^k
  have bound : -(m:ℤ)≤c-3*(H:ℤ) := by change 3*(H:ℤ)-m≤c at low;omega
  have q:=linearFromSixteen k m installed bound bound ordinary t late
  change (run (axialCut H (axialRear H) (3*(H:ℤ)+(c-3*(H:ℤ))) (3*(H:ℤ)+(c-3*(H:ℤ)))) t).live=∅ at q
  rw [show 3*(H:ℤ)+(c-3*(H:ℤ))=c by ring] at q
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ yes
  have also:=centeredCutIntoDouble H t c yes
  rw [q] at also;exact Finset.notMem_empty _ also

theorem slackTail {k t : ℕ} {a b : ℤ} (installed : WallAtWidth k) (size : 4≤(2:ℕ)^k) (ok : CapPair a b)
    (ordinary : (run (axial (2^k)) (2*2^k)).live=∅)
    (geo : Slack (2^k) a b t) : (run (trimmed (2^k) false a b) t).live=∅ := by
  let h:ℕ:=2^k
  have kg : 2≤k := by by_contra! small;interval_cases k <;> norm_num at size
  by_cases small : k≤4
  · have close:=finiteCaps.straight k kg small a b ok
    refine noReturnOfNoJets close ?_ t ?_
    · intro n later;exact afterLastTrim (2^k) false a b n (by omega)
    · rcases geo with ⟨_,_,age⟩|⟨_,_,age⟩ <;> omega
  have h32 : 32≤h:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 5≤k)
  rcases geo with ⟨al,bl,age⟩|⟨al,bl,age⟩
  · apply countTimeout (j:=2) (m:=1) installed al bl (by omega) (by decide) ordinary
    change 2*h+(cageSites 4).card<t
    rw [smallCageTotals.1];change 6*h-4≤t at age;omega
  · by_cases low : k=5
    · subst k;exact thirtyTwoAll installed al bl ordinary t (by norm_num at age;omega)
    · have h64 : 64≤h:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 6≤k)
      apply countTimeout (j:=4) (m:=4) installed al bl (by omega) (by decide) ordinary
      change 2*h+(cageSites 16).card<t
      rw [smallCageTotals.2.2];change 22*h-7≤t at age;omega
end ToothpickGrowth.Room.Frozen.Horizontal.High.WithWall

namespace ToothpickGrowth.Room.Frozen.Horizontal.High.WithWall
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary Forward AxialChamber

theorem wallAtWidthOfLinks {k : ℕ}
    (links : ∀ j<k, let d : ℕ := 2^j
      2≤d → ∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
        let p : Point := (2*((2^k:ℕ):ℤ)-2*d+1-i,((2^k:ℕ):ℤ)-d+i)
        mkEdge p (p+z)∈(run (axial (2^k)) (2*(2^k-d)+2)).edges) : WallAtWidth k := by
  intro j big earlier e member
  have span : (2:ℕ)^j≤2^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) earlier.le
  exact (rearLinksIff (2^k) (2^j) (2*(2^k-2^j)+2) span).mpr (links j earlier big) e member

end ToothpickGrowth.Room.Frozen.Horizontal.High.WithWall

namespace ToothpickGrowth.Room.Frozen.Horizontal.High.WithWall
open OMA.S_oeis_a194433
end ToothpickGrowth.Room.Frozen.Horizontal.High.WithWall
end

section
namespace ToothpickGrowth.NativeSplit.Cage
open ToothpickGrowth.Room.Frozen
def Walls (k : ℕ) := ∀ j<k,Horizontal.High.WithWall.WallAtWidth j
end ToothpickGrowth.NativeSplit.Cage

namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Compact ToothpickGrowth.NativeSplit.Cage
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueScaleClosureFacts (smallOrdinary smallOffset)

theorem CageFacts.tailFrom {k} (walls : Walls k) (w : CageFacts k) (j : ℕ) (older : j<k) (size : 4≤(2:ℕ)^j)
    (f m a b : ℤ) (fLow : -4≤f) (paired : m=1 ∨ (m= -1 ∧ (f= -1 ∨ f=1))) (lower : Tail (2^j) f a)
    (upper : Tail (2^j) m b) (t : ℕ) (margin : (-1≤f ∧ 6*2^j-4≤t) ∨ 22*2^j-7≤t) : (run (cut (2^j) a b) t).live=∅ := by
  let h:=2^j
  have valid {n : ℕ} {x y : ℤ} (lo : Tail n f x) (hi : Tail n m y) :
      Horizontal.High.CapPair (x-3*(n:ℤ)) (y-3*(n:ℤ)) := by
    unfold Horizontal.High.CapPair Tail at *;omega
  have bounds : Horizontal.High.Slack h (a-3*(h:ℤ)) (b-3*(h:ℤ)) t := by
    unfold Horizontal.High.Slack
    unfold Tail at lower upper
    change (-1≤f ∧ 6*h-4≤t) ∨ 22*h-7≤t at margin
    omega
  have prior:=Horizontal.High.WithWall.slackTail (walls j older) size (valid lower upper) (w.axial j older size) bounds
  change (run (cut h (3*(h:ℤ)+(a-3*h)) (3*(h:ℤ)+(b-3*h))) t).live=∅ at prior
  rwa [show 3*(h:ℤ)+(a-3*h)=a by ring,show 3*(h:ℤ)+(b-3*h)=b by ring] at prior

theorem programFromWing {k H T : ℕ} (walls : Walls k) (finite : Bool) (f delta : ℤ)
    (big : 4≤H) (shape : H=2^k ∨ H+2=2^k) (start : 2*H≤T) (stop : T≤2*H)
    (large : 4≤(2:ℕ)^k) (time : 2^k-2≤T-2) (off : delta=0 ∨ delta=2)
    (cap : (H:ℤ)+2=((2^k:ℕ):ℤ)+delta)
    (fmin : -1≤f) (fmax : f≤1) (uncut : finite=false → f=1)
    (offset : H≠2^k → f= -1 ∨ f=1) (wide : finite=true → (H:ℤ)+7<3*(((2^k:ℕ):ℤ)+1+f))
    (earlier : CageFacts k) (wing : Wing k) (farDue : FarDue k H T f) :
    (run (limited H (obRear H) (program k H finite f)) T).live=∅ := by
  have mpair : mirrorOffset k H= -1 ∨ mirrorOffset k H=1 := by
    unfold mirrorOffset
    rcases shape with h|h
    · right;rw [h];ring
    · left;rw [←h];push_cast;ring
  have endTime : T=2*H := by omega
  subst T
  apply retireBeyondWidth big le_rfl (by omega : H≤2^k) _ _ _ _
  · intro x y xy yes;cases finite
    · rfl
    · change decide (_<_)=true at yes ⊢;exact decide_eq_true (lt_of_le_of_lt xy (of_decide_eq_true yes))
  · apply cagePockets finite f shape start (by omega) uncut offset
    · exact fun j hj t late=>earlier.fullAt j t hj late
    · exact fun j hj t late=>earlier.cropAt j hj _ mpair t late
    · exact fun s sk sz addr apart time _=>farDue s sk sz addr apart time
    · intro j hj hs a b t lo hi _ _ _ late
      have phases : mirrorOffset k H=1 ∨ (mirrorOffset k H= -1 ∧ (f= -1 ∨ f=1)) := by
        by_cases reg : H=2^k
        · left;unfold mirrorOffset;rw [reg];ring
        · right;refine ⟨?_,offset reg⟩
          unfold mirrorOffset;obtain eq|eq:=shape
          · contradiction
          · rw [←eq];push_cast;ring
      exact earlier.tailFrom walls j hj hs f _ a b (by omega) phases lo hi t (Or.inl ⟨fmin,late⟩)
    · intro s sz _ tiny;omega
  · exact wing H big shape finite f wide

theorem ordinaryFromWing {k : ℕ} (walls : Walls k) (positive : 2≤(2:ℕ)^k) (earlier : CageFacts k)
    (wing : Wing k) :
    (run (oblique (2^k)) (2*2^k)).live=∅ := by
  by_cases big : 4≤(2:ℕ)^k
  · have call:=programFromWing (k:=k) (H:=2^k) (T:=2*2^k) walls false 1 2 big (Or.inl rfl)
      (by omega) (by omega) big (by omega) (Or.inr rfl) rfl (by decide) (by decide)
      (fun _=>rfl) (by simp) (by simp) earlier wing
      (cageUnit earlier (Or.inr rfl) (Or.inl rfl))
    change (run (limited (2^k) (obRear (2^k)) (fun _=>true)) _).live=∅ at call
    rwa [noLimit] at call
  · have lo : k<2 := by by_contra! nge;exact big (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) nge)
    have one : k=1 := by
      by_contra! neq
      have z : k=0 := by omega
      simp [z] at positive
    subst k; exact smallOrdinary

theorem offsetFromWing {k : ℕ} (walls : Walls k) (large : 4≤(2:ℕ)^k) (earlier : CageFacts k)
    (wing : Wing k) : OffRooms k := by
  by_cases big : 8≤(2:ℕ)^k
  · let H:=2^k-2
    have shape : H+2=2^k := by dsimp [H];omega
    have hs : 4≤H := by omega
    have cap : (H:ℤ)+2=((2^k:ℕ):ℤ)+0 := by omega
    constructor
    · have call:=programFromWing (k:=k) (H:=H) (T:=2*H) walls false 1 0 hs (Or.inr shape)
        (by omega) (by omega) large (by omega) (Or.inl rfl) cap (by decide) (by decide)
        (fun _=>rfl) (fun _=>Or.inr rfl) (by simp) earlier wing
        (cageUnit earlier (Or.inr rfl) (Or.inr shape))
      change (run (limited H (obRear H) (fun _=>true)) _).live=∅ at call
      rwa [noLimit] at call
    · intro delta off
      let f:=delta-1
      have choice : f= -1 ∨ f=1 := by dsimp [f];omega
      have cut : ((2^k:ℕ):ℤ)+H+1+f=2*(H:ℤ)+2+delta := by change ((2^k:ℕ):ℤ)+H+1+(delta-1)=_;omega
      have call:=programFromWing (k:=k) (H:=H) (T:=2*H) walls true f 0 hs (Or.inr shape)
        (by omega) (by omega) large (by omega) (Or.inl rfl) cap (by omega) (by omega)
        (by simp) (fun _=>choice) (fun _=>by omega) earlier wing
        (cageUnit earlier choice (Or.inr shape))
      change (run (obliqueCut H (obRear H) (((2^k:ℕ):ℤ)+H+1+f)) _).live=∅ at call
      rwa [cut] at call
  · have lo : k<3 := by by_contra! nge;exact big (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) nge)
    have eq : k=2 := by interval_cases k <;> norm_num at *
    subst k;exact smallOffset

end ToothpickGrowth.Room.Frozen.Oblique.Pockets

end

section

namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NativeLateDaughtersFacts
end NativeLateDaughtersFacts
open NativeLateDaughtersFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary

private def NativeLateDaughtersFacts.twoRoofProgram (h : ℕ) (oblique : Bool) (inside : Point → Bool) : Script :=
   let mirror (p : Point) : Point := if oblique then p.swap else (p.1,2*(h:ℤ)-p.2)
   let both (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (mirror p) (mirror q)}
   let lip (i : ℕ) : Point := if oblique then (i,(h:ℤ)+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
   let roof := (Finset.range (2*h)).biUnion fun i => both (lip i) (lip (i+1))
   let rear := (Finset.range h).biUnion fun i =>
     let y : ℤ := i
     if oblique then
       let p : Point := (y,(h:ℤ)-1-y)
       {mkEdge p (p.1+1,p.2),mkEdge p (p.1,p.2+1)}
     else
       let z := 2*y+1
       {mkEdge (0,z) (1,z-1),mkEdge (0,z) (1,z+1)}
   let nozzles (t : ℕ) : Finset Edge :=
     if (if oblique then 3≤t ∧ t≤2*h ∧ t%2=1 else 4≤t ∧ t≤2*h ∧ t%2=0) then
       let p : Point := if oblique then lip (t-1) else ((t:ℤ)-1,(t:ℤ)/2-1)
       let q : Point := if oblique then (p.1+1,p.2-1) else (p.1,p.2+1)
       {(p,q),(mirror p,mirror q)}
     else ∅
   withCuts (rear ∪ roof) nozzles inside

private theorem NativeLateDaughtersFacts.axialProgram (h : ℕ) (mask : Point → Bool) :
    twoRoofProgram h false mask = withCuts (Frozen.axial h).walls (axialJets h) mask := by
  unfold twoRoofProgram
  simp only [Frozen.axial,axialRoofs,axialRear,sideLip,Bool.false_eq_true,if_false,sub_add_eq_sub_sub]
  rfl

private theorem NativeLateDaughtersFacts.obliqueProgram (h : ℕ) (mask : Point → Bool) :
    twoRoofProgram h true mask = withCuts (Frozen.oblique h).walls (obJets h) mask := by rfl

private def NativeLateDaughtersFacts.observed (s : Script) : ℕ → Finset Edge × Finset Edge :=
  Nat.rec (motive := fun _ => Finset Edge × Finset Edge) (s.walls,s.seeds)
    (fun n z => let next := advance s (n+1) ⟨z.1,z.2⟩; (next.edges,next.live))

private theorem NativeLateDaughtersFacts.snapshot (s : Script) (n : ℕ) :
    observed s n = ((run s n).edges,(run s n).live) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (let z:=observed s n; let next:=advance s (n+1) ⟨z.1,z.2⟩; (next.edges,next.live))=_
    rw [ih]
    rfl
end ToothpickGrowth.Room.Frozen.AxialChamber
end

section
namespace ToothpickGrowth.Room.Frozen.AxialChamber.CageCut
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary
open ToothpickGrowth.Room.Frozen.AxialChamber.NativeLateDaughtersFacts (twoRoofProgram observed snapshot axialProgram obliqueProgram)

/-- The original two-clocks retirement statement expressed on the official lattice. -/
def LateInput : Prop :=
 let E:=mkEdge
 let run (w s:Finset Edge) (j:ℕ→Finset Edge) (P:Point→Bool) t :=
   (Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (w,s) (fun n z=>
     let ok e (S:Finset Edge):=¬(isDiag e=true ∧ oppDiag e∈S)
     let c:=((z.2.biUnion fun z=>(branchDirs (z.1-z.2)).toFinset.image fun d=>E z.1 (z.1+d))∪j (n+1)).filter fun e=>true=true ∧ e∉z.1 ∧ ok e z.1
     let d:=c.filter fun e=>ok e c
     let v:=(vertices d\vertices z.1).filter fun p=>P p ∧ (neighbors d p).card=1
     (z.1∪d,v.biUnion fun p=>(neighbors d p).image fun u=>(p,u))) t).2
 let room (h : ℕ) (oblique : Bool) (inside : Point → Bool) :=
   let mirror (p : Point) : Point := if oblique then p.swap else (p.1,2*(h:ℤ)-p.2)
   let both (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (mirror p) (mirror q)}
   let lip (i : ℕ) : Point := if oblique then (i,(h:ℤ)+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
   let roof := (Finset.range (2*h)).biUnion fun i => both (lip i) (lip (i+1))
   let rear := (Finset.range h).biUnion fun i =>
     let y : ℤ := i
     if oblique then
       let p : Point := (y,(h:ℤ)-1-y)
       {mkEdge p (p.1+1,p.2),mkEdge p (p.1,p.2+1)}
     else
       let z := 2*y+1
       {mkEdge (0,z) (1,z-1),mkEdge (0,z) (1,z+1)}
   let nozzles (t : ℕ) : Finset Edge :=
     if (if oblique then 3≤t ∧ t≤2*h ∧ t%2=1 else 4≤t ∧ t≤2*h ∧ t%2=0) then
       let p : Point := if oblique then lip (t-1) else ((t:ℤ)-1,(t:ℤ)/2-1)
       let q : Point := if oblique then (p.1+1,p.2-1) else (p.1,p.2+1)
       {(p,q),(mirror p,mirror q)}
     else ∅
   let jets t := ((nozzles t).filter fun e => inside e.1).image fun e => mkEdge e.1 e.2
   run (rear ∪ roof) ∅ jets inside
 let parity := Nat.rec (motive := fun _ => ℤ → ZMod 2)
   (fun y => if y=0 then 1 else 0) (fun _ prev y => prev (y-1)+prev (y+1))
 ∀ (k T : ℕ) (c : ℤ), let Q : ℕ := 2^k
   8≤Q → 5<c → c<2*(Q:ℤ) → c+2≤(T:ℤ) →
   (∀ n, T-1≤n → n≤T → ∀ (a i j : ℕ), parity (i+j) ((i:ℤ)-j)≠0 →
     let w := 2^a; let U := i*2^(a+1); let V := j*2^(a+1); let r := U+V+w
     2≤w → r+w≤2*Q →
     (3≤r → 2*r-2<n → room w false (fun p =>
       let x := 1+((U:ℤ)-V-w)+p.2; let y := 2*(r:ℤ)-4+p.1
       decide (1<x ∧ x+y<c)) (n-(2*r-2))=∅) ∧
     (2*(r+1)<n → room w true (fun p =>
       let x := 2*(U:ℤ)+V+w+2+p.1; let y := (U:ℤ)+2*V+w+p.2
       decide (x+y<c)) (n-2*(r+1))=∅)) →
   room Q false (fun p => decide (p.1+p.2<c)) T=∅

def Late : Prop := ∀ (k T : ℕ) (c : ℤ), let Q : ℕ:=2^k
  8≤Q → 5<c → c<2*(Q:ℤ) → c+2≤(T:ℤ) →
  (∀ n,T-1≤n → n≤T → ∀s : Seed,3≤ s.r → 2≤ s.H → s.r+s.H≤2*Q → 2*s.r-2<n →
    (run (northChild s c) (n-(2*s.r-2))).live=∅) →
  (∀ n,T-1≤n → n≤T → ∀s : Seed,2≤ s.H → s.r+s.H≤2*Q → 2*(s.r+1)<n →
    (run (slantChild s c) (n-2*(s.r+1))).live=∅) →
  (run (actualSumCut Q c) T).live=∅

theorem decodeLate (port : LateInput) : Late := by
  let records (h : ℕ) (ob : Bool) (mask : Point → Bool) (t : ℕ) :=
    (observed (twoRoofProgram h ob mask) t).2
  change ∀ (k T : ℕ) (c : ℤ), let Q : ℕ := 2^k
    8≤Q → 5<c → c<2*(Q:ℤ) → c+2≤(T:ℤ) →
    (∀ n, T-1≤n → n≤T → ∀ (a i j : ℕ) (alive : cell i j≠0),
      let s : Seed := ⟨a,i,j,alive⟩
      2 ≤ s.H → s.r+s.H≤2*Q →
        (3 ≤ s.r → 2*s.r-2<n →
          records s.H false (northMask s c) (n-(2*s.r-2))=∅) ∧
        (2*(s.r+1)<n →
          records s.H true (slantMask s c) (n-2*(s.r+1))=∅)) →
    records Q false (insideCap c) T=∅ at port
  intro k T c Q size base cut time north south
  have endp:=port k T c size base cut time
  have actual:=endp (by
    intro n near last a i j alive
    dsimp only
    let s : Seed := ⟨a,i,j,alive⟩
    intro big fits
    constructor
    · intro age started
      change (observed (twoRoofProgram s.H false (northMask s c)) _).2=∅
      rw [snapshot,axialProgram]
      exact north n near last s age big fits started
    · intro started
      change (observed (twoRoofProgram s.H true (slantMask s c)) _).2=∅
      rw [snapshot,obliqueProgram]
      exact south n near last s big fits started)
  change (observed (twoRoofProgram Q false (insideCap c)) T).2=∅ at actual
  rw [snapshot,axialProgram] at actual
  exact actual

end ToothpickGrowth.Room.Frozen.AxialChamber.CageCut
end

section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace CageNorthBranchesFacts
end CageNorthBranchesFacts
open CageNorthBranchesFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Compact ToothpickGrowth.NativeSplit.Cage
open Oblique.Pockets
open ToothpickGrowth.Room.Frozen.AxialChamber.PristineAddressesFacts (gridUV rankSides)
open ToothpickGrowth.Room.Frozen.AxialChamber.SoftAxNorthFacts (smallNorthCrop)
open ToothpickGrowth.Room.Frozen.AxialChamber.SoftAxialFacts (softLowA)

private theorem CageNorthBranchesFacts.minusFromWall {k j t : ℕ} (walls : Walls k) (old : CageFacts k) (prev : j < k)
    (hp : 2 ≤ (2:ℕ)^j) (late : 6*2^j-4 ≤ t) (afterTwelve : 12 ≤ t) :
    let h:=2^j
    (run (actualSumCut h (3*(h:ℤ)-1)) t).live=∅ ∧ (run (clippedTop h (3*(h:ℤ)-1)) t).live=∅ := by
  let h:=2^j
  let c:=3*(h:ℤ)-1
  change (run (actualSumCut h c) t).live=∅ ∧ (run (clippedTop h c) t).live=∅
  rcases isTwoOrFour j hp with two|wide
  · change h=2 at two;exact tinyCutLate (Or.inl two) (by dsimp [c];omega) afterTwelve
  have cut1 : Tail h (-1) c:=Or.inr ⟨by decide,by dsimp [c];ring⟩
  have full : Tail h 1 (3*(h:ℤ)+1):=Or.inl rfl
  have pair:=old.tailFrom walls j prev wide (-1) 1 c (3*(h:ℤ)+1) (by decide) (Or.inl rfl) cut1 full t (Or.inl ⟨by decide,late⟩)
  have mid:=old.tailFrom walls j prev wide (-1) (-1) c c (by decide) (Or.inr ⟨rfl,Or.inl rfl⟩) cut1 cut1 t (Or.inl ⟨by decide,late⟩)
  constructor
  · change (run (mono h c) t).live=∅
    rw [←singleRun (h:=h) (by dsimp [h];positivity) c (3*(h:ℤ)+1) (Or.inl (by omega)) t]
    exact pair
  · apply Finset.eq_empty_iff_forall_notMem.mpr;rintro ⟨p,u⟩ hot
    have copy:=Horizontal.centeredCutIntoDouble h t c hot
    rw [mid] at copy;exact Finset.notMem_empty _ copy

theorem northFromWall {k d n : ℕ} (walls : Walls k) {e : ℤ} (bounds : -1-3*(d:ℤ) ≤ e ∧ e ≤ 2+3*(d:ℤ))
    (phase : e%3 ≠ 0) (width : 8 ≤ (2:ℕ)^k) (trim : e < (2^k:ℕ))
    (late : Clock.axial d (2^k) ≤ n+1) (old : CageFacts k)
    (grow : ∀j < k, 2 ≤ (2:ℕ)^j → ∀t,Clock.axial (d+1) (2^j) ≤ t →
      (run (actualSumCut (2^j) (((2^j:ℕ):ℤ)+(e+3))) t).live=∅)
    (s : Seed) (hp : 2 ≤ s.H) (inside : s.r+s.H ≤ 2*2^k) :
    (run (northChild s (((2^k:ℕ):ℤ)+e)) (n-(2*s.r-2))).live=∅ := by
  let Q:=2^k
  let h:=s.H
  let c:ℤ:=Q+e
  let t:=n-(2*s.r-2)
  change (run (northChild s c) t).live=∅
  have fit : s.r+h ≤ 2*Q:=inside
  have small : h ≤ Q := by dsimp [h,Seed.r] at *;omega
  have global:=Clock.axFloor late
  change 2*Q ≤ n+5 at global
  by_cases strict : h < Q
  case neg =>
    have top : s.U=0 ∧ s.V=0 ∧ h=Q := by dsimp [Seed.r,h] at *;omega
    apply closedCenterNorth s (by omega);dsimp [northCut,c];change e < (Q:ℤ) at trim;dsimp [h] at top;omega
  obtain ⟨sk,gq⟩:=softGrid s strict
  have full (lim : 3*(h:ℤ) < northCut s c) (time : 2*h ≤ t) : (run (northChild s c) t).live=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr;rintro ⟨p,u⟩ hot
    have copy:=fullNorth s lim hot;rw [show (run (axial s.H) t).live=∅ from old.fullAt s.h t sk time] at copy;exact Finset.notMem_empty _ copy
  by_cases immature : (h:ℤ) ≤ e ∧ 0 < d
  · by_cases deep : 2 ≤ d
    · exact axialCapacity h (by change 0 < s.H;omega) _ t (by
        have:=Clock.smallUnderAx deep hp fit small e bounds (Or.inl immature.1) late
        change 2*h+(2*h+1)^2 < n-2*(s.r+1) at this;dsimp [t];omega)
    have one : d=1 := by omega
    have bound : 10*Q-4 ≤ n+1 := by simpa [Clock.axial,Clock.slope,one,Q] using late
    have time : 12 ≤ t := by dsimp [t];omega
    have tiny : s.H=2 ∨ s.H=4 := by rcases widths s hp with h2|h4|h8 <;> dsimp [h] at * <;> omega
    exact smallNorthCrop tiny time (fun _=>old.fullAt s.h t sk (by change 2*s.H ≤ t;omega))
  have sh : e ≤ (h:ℤ) := by omega
  obtain ⟨gu,gv⟩:=gridUV s
  obtain ⟨i,eq⟩:=dvd_sub (dvd_sub gq (dvd_mul_of_dvd_right gu (3:ℤ))) gv
  change (Q:ℤ)-3*s.U-s.V=2*(h:ℤ)*i at eq
  have offset : northCut s c=(Q:ℤ)-3*s.U-s.V-h+e+3 := by dsimp [northCut,c,h];ring
  rcases lt_trichotomy i 1 with low|one|high
  · have le:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(h:ℤ) by omega) (show i ≤ 0 by omega)
    exact closedNorth s (by omega) t
  · subst i;rw [mul_one] at eq
    have loc : Q=3*s.U+s.V+2*h := by omega
    have cap : northCut s c=(h:ℤ)+(e+3) := by omega
    rcases rankSides s with east|same|west
    · rw [northAsSum s c east,cap];exact grow s.h sk hp t (Clock.north hp loc east late)
    · by_cases shut : northCut s c ≤ 2*(h:ℤ)+2
      · exact closedCenterNorth s same shut t
      have base : d=0 := by omega
      have two : h=2 := by omega
      apply full (by omega)
      change 2*h ≤ n-(2*(s.U+s.V+h)-2)
      change 8 ≤ Q at width
      omega
    · exact noNorthWestChild s west t
  · have ge:=mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ i by omega) (show 0 ≤ 2*(h:ℤ) by omega)
    have room : 3*s.U+s.V+4*h ≤ Q := by omega
    have time : 2*h+2 ≤ t := by change 2*h+2 ≤ n-(2*(s.U+s.V+h)-2);omega
    by_cases free : 3*(h:ℤ) < northCut s c
    · exact full free (by omega)
    have pair : (run (actualSumCut h (northCut s c)) t).live=∅ ∧ (run (clippedTop h (northCut s c)) t).live=∅ := by
      by_cases deep : 2 ≤ d
      · let m:=3*d-2
        have lim : 3*(h:ℤ)-(m:ℕ) ≤ northCut s c := by dsimp [m];omega
        have endp := Clock.deepHighAx deep hp (by omega : 4*h ≤ Q) fit late
        have age : 32*(m+1)*h ≤ t := by rw [show m+1=3*d-1 by dsimp [m];omega];exact endp
        have ordinary:=old.fullAt s.h (2*h) sk le_rfl
        exact ⟨Horizontal.High.WithWall.sumLinear s.h m (walls s.h sk) lim ordinary t age,Horizontal.High.WithWall.centeredLinear s.h m (walls s.h sk) lim ordinary t age⟩
      have first : d=1 := by omega
      have neg : e= -4 := by omega
      have idx : i=2 := by
        by_contra neq
        have jump:=mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ i by omega) (show 0 ≤ 2*(h:ℤ) by omega)
        omega
      rw [show northCut s c=3*(h:ℤ)-1 by subst i;omega]
      have bound : 10*Q-4 ≤ n+1 := by simpa [Clock.axial,Clock.slope,first,Q] using late
      apply minusFromWall walls old sk hp
      · change 6*h-4 ≤ n-(2*(s.U+s.V+h)-2);omega
      · change 12 ≤ n-(2*(s.U+s.V+h)-2);omega
    rcases rankSides s with east|same|west
    · rw [northAsSum s c east];exact pair.1
    · rw [upperMaskChild s c same];exact pair.2
    · exact noNorthWestChild s west t

theorem axialFromDaughters {k d T : ℕ} (walls : Walls k) (retire : CageCut.Late) {e : ℤ} (bounds : -1-3*(d:ℤ) ≤ e ∧ e ≤ 2+3*(d:ℤ))
    (phase : e%3 ≠ 0) (pos : 2 ≤ (2:ℕ)^k) (eligible : 8 ≤ (2:ℕ)^k ∨ 0 < d)
    (late : Clock.axial d (2^k) ≤ T) (old : CageFacts k)
    (ordinary : ∀j < k, 2 ≤ (2:ℕ)^j → ∀t, 2*2^j ≤ t → (run (oblique (2^j)) t).live=∅)
    (north : ∀j < k, 2 ≤ (2:ℕ)^j → ∀t, Clock.axial (d+1) (2^j) ≤ t →
      (run (actualSumCut (2^j) (((2^j:ℕ):ℤ)+(e+3))) t).live=∅)
    (south : ∀j < k, 2 ≤ (2:ℕ)^j → ∀t, Clock.oblique d (2^j) ≤ t →
      (run (obliqueCut (2^j) (obRear (2^j)) (2*((2^j:ℕ):ℤ)+e-2)) t).live=∅) :
    (run (actualSumCut (2^k) (((2^k:ℕ):ℤ)+e)) T).live=∅ := by
  let Q:=2^k
  by_cases width : 8 ≤ Q
  case neg =>
    have exp : k < 3 := by by_contra! high;exact width (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high)
    have tiny : (2:ℕ)^k=2 ∨ (2:ℕ)^k=4 := by interval_cases k <;> norm_num at *
    apply softLowA pos tiny _ bounds late
    rcases eligible with wide|deep
    · contradiction
    · exact deep
  by_cases mature : 5 < (Q:ℤ)+e ∧ e < (Q:ℤ)
  case neg =>
    by_cases deep : 2 ≤ d
    · exact axialCapacity Q (by omega) (insideCap _) T (Clock.wholeUnderAx deep pos e bounds (by omega) late)
    have even : ∃v,Q=2*v := by
      cases k with
      | zero=>norm_num [Q] at width
      | succ j=>exact ⟨2^j,by dsimp [Q];rw [pow_succ']⟩
    obtain ⟨v,ev⟩:=even
    have closed : (Q:ℤ)+e ≤ 4 := by omega
    change (run (withCuts (axial Q).walls (axialJets Q) (insideCap _)) T).live=∅
    rw [(oneSideWithRoof Q ((Q:ℤ)+e) (by omega) T).2]
    exact oneSideClosed closed
  have deadline : (Q:ℤ)+e+2 ≤ (T:ℤ) := by
    by_cases base : d=0
    · have age : 2*Q-4 ≤ T := by simpa [Q,base,Clock.axial,Clock.slope] using late
      omega
    · obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero base
      have z : 0 < (8:ℕ)^r := by positivity
      have speed : 10 ≤ Clock.slope (r+1) := by dsimp [Clock.slope];omega
      have room:=Nat.mul_le_mul_right Q speed
      have top : Clock.slope (r+1)*Q ≤ T+4 := by change Clock.slope (r+1)*Q-4 ≤ T at late;omega
      omega
  change (run (withCuts (axial Q).walls (axialJets Q) (insideCap ((Q:ℤ)+e))) T).live=∅
  apply retire k T ((Q:ℤ)+e) width mature.1 (by omega) deadline
  · intro n minN maxN s age hp fits start
    exact northFromWall walls bounds phase width mature.2 (by omega) old north s hp (by omega)
  · intro n minN maxN s hp fits start
    exact softSlant bounds mature.2 (by omega) ordinary south s hp (by omega)

end ToothpickGrowth.Room.Frozen.AxialChamber

end

section
namespace ToothpickGrowth.Room.Frozen.Oblique.Pockets
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 AxialChamber Primary ToothpickGrowth.DiamondPortal
open ToothpickGrowth.Compact ToothpickGrowth.NativeSplit.Cage
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.SoftObliqueFacts (softNarrow)
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueCentralScaleFacts (croppedLater)
open ToothpickGrowth.Room.Frozen.Oblique.Pockets.ObliqueNegativeAgesFacts (eightSmall)

theorem obliqueFromWing {k d T : ℕ} (walls : Walls k) {s : ℤ} (range : -1-3*(d:ℤ) ≤ s ∧ s ≤ 2+3*(d:ℤ))
    (phase : s%3 ≠ 0) (late : Clock.oblique d (2^k) ≤ T) (earlier : CageFacts k)
    (wing : Wing k)
    (child : ∀j < k, 2 ≤ (2:ℕ)^j → ∀t,Clock.axial (d+1) (2^j) ≤ t →
      (run (actualSumCut (2^j) (((2^j:ℕ):ℤ)+(s-3))) t).live=∅) :
    (run (obliqueCut (2^k) (obRear (2^k)) (2*((2^k:ℕ):ℤ)+s-2)) T).live=∅ := by
  let H:=2^k
  let f:=s-3
  by_cases big : 4 ≤ H
  case neg => exact interstitialSilent H (by omega) (fun p=>decide (p.1+p.2 < 2*(H:ℤ)+s-2)) (by intro p;change decide (p.2+p.1 < _)=_;rw [add_comm p.2 p.1]) T
  by_cases narrow : 2*(H:ℤ) ≤ 13-3*s
  · exact softNarrow big range phase narrow late
  have clock : 2*H ≤ T := by
    have bound : 6 ≤ Clock.obSlope d:=by have:=Clock.slopeMin d;have:=Clock.obSlopeEq d;omega
    have prod:=Nat.mul_le_mul_right H bound
    have top:=Clock.obTop late
    change Clock.obSlope d*H ≤ T+7 at top;omega
  have cap : (H:ℤ)+H+1+f=2*(H:ℤ)+s-2 := by dsimp [f];ring
  change (run (obliqueCut H (obRear H) _) T).live=∅
  rw [←cap]
  change (run (limited H (obRear H) (program k H true f)) T).live=∅
  apply retireBeyondWidth big clock le_rfl _ _ _ _
  · intro x y xy yes;change decide (_ < _)=true at yes ⊢;exact decide_eq_true (lt_of_le_of_lt xy (of_decide_eq_true yes))
  · intro seed hp finish opens arrived
    rw [physical]
    let h:=seed.H
    let a:=input k true f seed
    let b:=near H seed (mirrorOffset k H)
    let t:=T-2*seed.r
    change (run (cut h a b) t).live=∅
    have sk:=childSmaller seed finish
    have hpos : 0 < h := by change 0 < seed.H;omega
    have fits : seed.r+h ≤ H := finish
    have half : 2*h ≤ H := by dsimp [Seed.r] at fits;dsimp [h] at *;omega
    have floor : 2*h+6 ≤ t := Clock.obFloor hp fits half late
    rcases widths seed hp with two|large
    · change h=2 at two
      rw [two];apply sizeTwo (by omega) (by intro _;omega)
    have mir : mirrorOffset k H=1 := by unfold mirrorOffset;dsimp [H];ring
    have ra : Band h f a := (bands seed finish f 1).1
    have rb : Band h 1 b := by dsimp only [b];rw [mir];exact (bands seed finish f 1).2
    have split :
        (a ≤ 4 ∨ b ≤ 4 ∨ (a ≤ 2*(h:ℤ)+2 ∧ b ≤ 2*(h:ℤ)+2)) ∨
        Proper h a b f ∨ Proper h b a 1 ∨ (High h a f ∧ High h b 1) ∨
        2*h+(2*h+1)^2 < t := by
      by_cases base : d=0
      · have gen:=classify large (by dsimp [f];omega : -4 ≤ f) (by dsimp [f];omega : f < (h:ℤ))
          (by decide : -1 ≤ (1:ℤ) ∧ (1:ℤ) ≤ 1) ra rb
        exact gen.imp_right (Or.imp_right (Or.imp_right Or.inl))
      by_cases immature : (h:ℤ) ≤ s ∨ (h:ℤ) < 8-2*s
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Clock.smallUnderOb (by omega) hp fits half s range immature late))))
      by_cases bounded : -4 ≤ f
      · have gen:=classify large bounded (by dsimp [f];omega : f < (h:ℤ)) (by decide : -1 ≤ (1:ℤ) ∧ (1:ℤ) ≤ 1) ra rb
        exact gen.imp_right (Or.imp_right (Or.imp_right Or.inl))
      let m:=(-s).toNat
      have cast : (m:ℤ)= -s := by dsimp [m,f] at *;omega
      have value : -(m:ℤ)-3=f := by dsimp [f];omega
      have mature : 2*m+8 ≤ h := by omega
      have gen:=classifyNegative (m:=m) mature (by simpa only [value] using ra) rb
      rw [value] at gen;exact gen.imp_right (Or.imp_right (Or.imp_right Or.inl))
    rcases split with shut|one|other|⟨highA,highB⟩|small
    · exact asleep shut t
    · by_cases silent : b ≤ 2*(h:ℤ)+2
      · exact asleep (Or.inr (Or.inr ⟨by have:=one.2.1;omega,silent⟩)) t
      have addr : far H seed f=(h:ℤ)+f := one.1
      have place:=farProperAddress seed addr
      have apart : seed.V+2*seed.H ≤ seed.U := (farAge (m:=1) seed addr (by dsimp [b] at silent;rw [mir] at silent;change 2*(h:ℤ)+2 < near H seed 1;omega)
        (by decide) (H:=H) le_rfl (T:=2*H) (by omega)).1
      rw [singleRun hpos a b one.2.2,one.1]
      exact child seed.h sk hp t (Clock.far hp place apart late)
    · apply swapEmpty;apply singleEmpty hpos b a other.2.1 other.2.2
      rw [other.1];exact earlier.cropAt seed.h sk 1 (Or.inr rfl) t (by change max (h+1) (2*h-4) ≤ t;omega)
    · have bhi : 3*(h:ℤ) < b := by unfold High at highB;omega
      by_cases fully : 3*(h:ℤ) < a
      · rw [fullRun hpos fully bhi];exact earlier.fullAt seed.h t sk (by change 2*h ≤ t;omega)
      have actual : a=3*(h:ℤ)+f := by unfold High at highA;omega
      have shrinks : 4*h ≤ H := by change (H:ℤ)-3*seed.U-seed.V-h+f=3*(h:ℤ)+f at actual;omega
      rw [clampRun hpos]
      have ca : clamp h a=3*(h:ℤ)+f := by unfold clamp;omega
      have cb : clamp h b=3*(h:ℤ)+1 := by unfold clamp;omega
      rw [ca,cb]
      have ord:=earlier.fullAt seed.h (2*h) sk le_rfl
      by_cases base : d=0
      · exact earlier.tailFrom walls seed.h sk (by change 4 ≤ h;omega) f 1 _ _ (by dsimp [f];omega) (Or.inl rfl)
          (Or.inr ⟨by omega,rfl⟩) (Or.inl rfl) t (Or.inr (firstFarSlack (H:=H) (U:=seed.U) (V:=seed.V) (h:=h) (r:=seed.r) (T:=T) (by change (H:ℤ)-3*seed.U-seed.V-h+f=3*(h:ℤ)+f at actual;omega) (by rfl) (by simpa only [base] using late)))
      by_cases first : d=1
      · have avail:=Clock.firstHigh hp shrinks fits (first ▸ late)
        exact Horizontal.High.WithWall.sevenFromSixteen seed.h (walls seed.h sk) (by dsimp [f];omega) (by decide) ord t avail
      · exact Horizontal.High.WithWall.linearFromSixteen seed.h (3*d+6) (walls seed.h sk) (by dsimp [f];push_cast;omega)
          (by push_cast;omega) ord t (by rw [show 3*d+6+1=3*d+7 by omega];exact Clock.deepHighOb (by omega) hp shrinks fits late)
    · exact axialCapacity h hpos (mask h a b) t small
  · apply wing H big (Or.inl rfl) true f
    intro _
    change (H:ℤ)+7<3*((H:ℤ)+1+f)
    dsimp [f];omega

end ToothpickGrowth.Room.Frozen.Oblique.Pockets

end

section

namespace ToothpickGrowth.NativeSplit.Cage
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room ToothpickGrowth.Room.Frozen
open Primary AxialChamber Oblique.Pockets ToothpickGrowth.Compact

theorem walls {K : ℕ} (old : Old K) (k : ℕ) (le : k≤K) : Walls k := by
  intro j sm
  apply Horizontal.High.WithWall.wallAtWidthOfLinks
  intro l tiny d size i idx z step
  have wall:=(old j (by omega)).2.2 l tiny size i idx z step
  rwa [edges] at wall

/-- Earlier-scale retirement is used only on a strict descent.  Oblique runs
read the observed outer wing at their own width, including the current one. -/
theorem crops {K : ℕ} (retire : CageCut.Late) (old : Old K) (angle : ∀ i≤K,Observation i) :
    ∀k ≤ K, ∀d : ℕ, ∀e : ℤ, -1-3*(d:ℤ) ≤ e ∧ e ≤ 2+3*(d:ℤ) → e%3 ≠ 0 →
    (∀t, 2 ≤ (2:ℕ)^k → (8 ≤ (2:ℕ)^k ∨ 0 < d) → Clock.axial d (2^k) ≤ t →
      (run (actualSumCut (2^k) (((2^k:ℕ):ℤ)+e)) t).live=∅) ∧
    (∀t, Clock.oblique d (2^k) ≤ t →
      (run (obliqueCut (2^k) (obRear (2^k)) (2*((2^k:ℕ):ℤ)+e-2)) t).live=∅) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro bound d e range off
    have prior:=facts old k bound
    have nested:=walls old k bound
    constructor
    · intro t size active late
      apply axialFromDaughters nested retire range off size active late prior
      · intro j lt hp n time
        apply noReturnOfNoJets (originalOb old j (by omega) hp) _ n time
        intro u far; simp [oblique,obJets,unoriented,show ¬u ≤ 2*2^j by omega]
      · intro j lt hp n due
        exact (ih j lt (by omega) (d+1) (e+3) (by push_cast;omega) (by omega)).1 n hp (Or.inr (by omega)) due
      · intro j lt hp n due
        exact (ih j lt (by omega) d e range off).2 n due
    · intro t due
      apply obliqueFromWing nested range off due prior (wing (angle k bound))
      intro j lt hp n deadline
      exact (ih j lt (by omega) (d+1) (e-3) (by push_cast;omega) (by omega)).1 n hp (Or.inr (by omega)) deadline

/-- The only supplied theorem beyond the native scale premises is retirement
of a late dyadic roofed room from its actual earlier daughter snapshots. -/
theorem ofRetirement (retire : CageCut.Late) : CutInterface.RearLinks.proposedH4 := by
  apply literalIff.mpr
  intro k old angle
  let h:ℕ:=2^k
  let w:=h-2
  have wall:=walls old k le_rfl
  have previous:=facts old k le_rfl
  have exterior:=wing (angle k le_rfl)
  refine ⟨?_,?_,?_⟩
  · intro large
    rw [live,ChamberSnapshots.full]
    exact ordinaryFromWing wall large previous exterior
  · intro large c listed
    have off:=offsetFromWing wall large previous exterior
    change c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ) at listed
    simp only [Finset.mem_insert,Finset.mem_singleton] at listed
    rcases listed with rfl | rfl | rfl
    · rw [live,ChamberSnapshots.full]; exact off.full
    · rw [live,Complete.clippedO _ _ (by change 2*(w:ℤ)+2≠0;omega)]
      have stop:=off.cut 0 (Or.inl rfl)
      change (run (obliqueCut w (obRear w) (2*(w:ℤ)+2+0)) (2*w)).live=∅ at stop
      rw [add_zero] at stop
      exact stop
    · rw [live,Complete.clippedO _ _ (by change 2*(w:ℤ)+4≠0;omega)]
      have stop:=off.cut 2 (Or.inr rfl)
      change (run (obliqueCut w (obRear w) (2*(w:ℤ)+2+2)) (2*w)).live=∅ at stop
      rw [show 2*(w:ℤ)+2+2=2*(w:ℤ)+4 by ring] at stop
      exact stop
  · intro big e member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    have lo : -1-3*((0:ℕ):ℤ)≤e ∧ e≤2+3*((0:ℕ):ℤ):=by omega
    have phase : e%3≠0 := by omega
    have pos : 0<(h:ℤ)+e := by change 8≤h at big;omega
    rw [live,Complete.clippedA _ _ (ne_of_gt pos)]
    exact (crops retire old angle k le_rfl 0 e lo phase).1 (2*h-4) (by omega) (Or.inl big) rfl.le

theorem ofLate (port : CageCut.LateInput) : CutInterface.RearLinks.proposedH4 :=
  ofRetirement (CageCut.decodeLate port)
end ToothpickGrowth.NativeSplit.Cage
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

namespace ToothpickGrowth.Room.Frozen.AxialChamber.CageCut
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1 Primary ChamberSnapshots
open ToothpickGrowth.Room.Frozen.AxialChamber.NativeLateDaughtersFacts (twoRoofProgram observed snapshot axialProgram obliqueProgram)

/-- The physical last-two-snapshots premise entails the placed daughter
criterion after calibrating the two physical room charts at the same clock. -/
theorem ofMaskedWindows
    (physical : ∀ (k T : ℕ) (c : ℤ), let Q : ℕ := 2^k
      8≤Q → 5<c → c<2*(Q:ℤ) → c+2≤(T:ℤ) →
      (∀ n, T-1≤n → n≤T → ∀ a i j : ℕ, i &&& j=0 →
        let h := 2^a; let U := 2*h*i; let V := 2*h*j; let r := U+V+h
        2≤h → r+h≤2*Q →
        (3 ≤ r → 2*r-2<n → masked false h (fun p => decide
          (V+(h:ℤ)<U+p.2 ∧ p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))=∅) ∧
        (2*r+2<n → masked true h (fun p => decide
          (p.1+p.2<c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))=∅)) →
      masked false Q (fun p => decide (p.1+p.2<c)) T=∅) : LateInput := by
  let records (o : Bool) (h : ℕ) (P : Point → Bool) (t : ℕ) :=
    (observed (twoRoofProgram h o P) t).2
  have same : records=masked := by
    funext o h P t
    dsimp only [records]
    rw [snapshot]
    cases o
    · rw [axialProgram,maskedAx]
    · rw [obliqueProgram,maskedOb]
  have original := ToothpickGrowth.NativeSplit.CageCoordinates.lateInPlacedCoordinates masked
    (fun i j => cell i j≠0) (fun i j => (cellBitAddress i j).mpr) physical
  rw [←same] at original
  exact original

end ToothpickGrowth.Room.Frozen.AxialChamber.CageCut
end

section

namespace ToothpickGrowth.NativeSplit.Cage
namespace CageLateWindowsFacts
end CageLateWindowsFacts
open CageLateWindowsFacts
open OMA.S_oeis_a194433 OMA.R_oeis_a194433_R1
open ToothpickGrowth.Room.Frozen ChamberSnapshots AxialChamber
open ToothpickGrowth.NativeSplit.CageCoordinates (zigzagLinks)

def cap (c : ℤ) (p : Point) := decide (p.1+p.2<c)
def compactRead (o : Bool) (h : ℕ) (c : ℤ) := compactState o h (fun p=>c=0 || cap c p)
def quiet (o : Bool) (h : ℕ) (c : ℤ) := (compactRead o h c (2*h-if o || c=0 then 0 else 4)).2=∅
def fixed (h : ℕ) : Prop :=
 let w:=h-2;let a:ℤ:=2*w+2
 (2≤h→quiet true h 0)∧(4≤h→∀e∈({0,a,a+2}:Finset ℤ),quiet true w e)∧
 (8≤h→∀e∈({-1,1,2}:Finset ℤ),quiet false h (h+e))

def TwoClocks : Prop :=
∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(compactState false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(compactState true h (cap (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(compactState false d (cap c) T).2=∅

def checkedWindows : Prop :=
 TwoClocks →
∀k:ℕ,(∀j<k,let h:=2^j;fixed h∧(2≤h→quiet false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
 let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
 ∀i:ℕ,i<2*d-1→mkEdge (p i) (p (i+1))∈(compactRead false h 0 (2*(h-d)+2)).1)→
 (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀p u:Point,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(compactRead true h c (2*h)).2)→fixed (2^k)

theorem proposed : CutInterface.FixedCages.H4 ↔ checkedWindows := Iff.rfl

theorem compactReadEq (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) : compactRead o h c t=board o h c t := by
  have gate : (fun p=>c=0 || cap c p) = (fun p:Point=>decide (c=0 ∨ p.1+p.2<c)) := by
    funext p;by_cases zero : c=0 <;> simp [cap,zero]
  unfold compactRead
  rw [gate,compactStateEq]
  rfl

private theorem CageLateWindowsFacts.fullQuiet (o : Bool) (h : ℕ) : quiet o h 0 ↔ (board o h 0 (2*h)).2=∅ := by
  simp [quiet,compactReadEq]

private theorem CageLateWindowsFacts.obliqueQuiet (h : ℕ) (c : ℤ) : quiet true h c ↔ (board true h c (2*h)).2=∅ := by
  simp [quiet,compactReadEq]

private theorem CageLateWindowsFacts.axialQuiet (h : ℕ) (c : ℤ) (ne : c≠0) : quiet false h c ↔
    (board false h c (2*h-4)).2=∅ := by simp [quiet,compactReadEq,ne]

theorem fixedIff (j : ℕ) : fixed (2^j) ↔ Stopped j := by
  let h:ℕ:=2^j
  let w:=h-2
  have keys : 2*(w:ℤ)+2+2=2*(w:ℤ)+4 := by ring
  have two (e:ℤ) (member : e∈({-1,1,2}:Finset ℤ)) (big : 8≤h) : (h:ℤ)+e≠0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    omega
  change ( (2≤h→quiet true h 0) ∧
     (4≤h→∀c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+2+2}:Finset ℤ),quiet true w c) ∧
     (8≤h→∀e∈({-1,1,2}:Finset ℤ),quiet false h ((h:ℤ)+e))) ↔ _
  rw [keys]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun big=>(obliqueQuiet _ _).mp (a big),
      fun big i mem=>(obliqueQuiet _ _).mp (b big i mem),
      fun big i mem=>(axialQuiet _ _ (two i mem big)).mp (c big i mem)⟩
  · rintro ⟨a,b,c⟩
    exact ⟨fun big=>(obliqueQuiet _ _).mpr (a big),
      fun big i mem=>(obliqueQuiet _ _).mpr (b big i mem),
      fun big i mem=>(axialQuiet _ _ (two i mem big)).mpr (c big i mem)⟩

private theorem CageLateWindowsFacts.maskedLive (o : Bool) (h : ℕ) (P : Point→Bool) (t : ℕ) :
    (compactState o h P t).2=masked o h P t := congrArg Prod.snd (compactStateEq o h P t)

theorem readLate (native : TwoClocks) : CageCut.LateInput := by
  apply CageCut.ofMaskedWindows
  intro k T c Q size base cut time earlier
  have done:=native k T c size base cut time (by
    intro n side a i j lights
    simp only [List.mem_cons,List.not_mem_nil,or_false] at side
    have old:=earlier n (by omega) (by omega) a i j lights
    dsimp only at old ⊢
    intro big fits
    obtain ⟨north,slant⟩:=old big fits
    constructor
    · intro age passed
      rw [maskedLive]
      exact north age passed
    · intro passed
      rw [maskedLive]
      exact slant passed)
  rw [maskedLive] at done
  exact done

theorem fixedCageStep : CutInterface.FixedCages.H4 := by
  apply proposed.mpr
  intro native k old angle
  apply (fixedIff k).mpr
  apply (literalIff.mp (ofLate (readLate native))) k
  · intro j lt
    obtain ⟨prior,straight,nested⟩:=old j lt
    refine ⟨(fixedIff j).mp prior,fun big=>(fullQuiet _ _).mp (straight big),?_⟩
    intro l depth d big
    apply (zigzagLinks _ _ _).mp
    intro vertex i idx
    have edge:=nested l depth big i idx
    rwa [compactReadEq] at edge
  · intro i le h span shape c far p u upper slope
    have member : h∈[2^i,2^i-2] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have forbidden:=angle i le h member span c far p u upper slope
    rwa [compactReadEq] at forbidden

end ToothpickGrowth.NativeSplit.Cage
end

theorem leafSol : OMA.R_oeis_a194433_R1_H2_R1.H4 := by
  exact ToothpickGrowth.NativeSplit.Cage.fixedCageStep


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

private def p7_P4 (E : OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Point → OMA.S_oeis_a194433.Edge) (D : OMA.S_oeis_a194433.Edge → Bool) (O : OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Edge) (B : OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (V : Finset OMA.S_oeis_a194433.Edge → Finset OMA.S_oeis_a194433.Point) (N : Finset OMA.S_oeis_a194433.Edge → OMA.S_oeis_a194433.Point → Finset OMA.S_oeis_a194433.Point) (R : Bool → ℕ → (OMA.S_oeis_a194433.Point → Bool) → ℕ → Finset OMA.S_oeis_a194433.Edge × Finset OMA.S_oeis_a194433.Edge) : Prop :=
  let P := OMA.S_oeis_a194433.Point; let G := OMA.S_oeis_a194433.Edge; let F : Type → Type := Finset; let W(c:ℤ)(p:P):=decide (p.1+p.2<c);let S o h c:=R o h (fun p=>c=0||W c p);let X o h c:=(S o h c (2*h-if o||c=0 then 0 else 4)).2=∅;let r(h:ℕ):=let w:=h-2;(2≤h→X true h 0)∧(4≤h→∀ e∈[0,2*(w:ℤ)+2,2*w+4],X true w e)∧(8≤h→∀ e∈[-1,1,2],X false h (h+e));(∀ k(T:ℕ)(c:ℤ),let d:ℕ:=2^k;8≤d→5<c→c<2*d→c+2≤T→(∀ n∈[T-1,T],∀ a i j,i&&&j=0→let h:ℕ:=2^a;let u:=2*h*i;let y:=2*h*j;let t:=u+y+h;2≤h→t+h≤2*d→(3≤t→2*t-2<n→(R false h (fun p=>decide (y+h<u+p.2∧p.1+p.2<c-3*u-y-h+3)) (n-(2*t-2))).2=∅)∧(2*t+2<n→(R true h (W (c-3*u-3*y-2*h-2)) (n-(2*t+2))).2=∅))→(R false d (W c) T).2=∅)→∀ k:ℕ,(∀ j<k,let h:=2^j;r h∧(2≤h→X false h 0)∧∀ l<j,let d:ℕ:=2^l;2≤d→let p(i:ℤ):P:=(2*h-2*d+1-i/2,h-d+(i+1)/2);∀ i,i<2*d-1→E (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→(∀ i≤k,∀ h∈[(2:ℕ)^i,2^i-2],4≤h→∀ c:ℤ,c=0∨h+7<3*(c-h)→∀ p u:P,p.1<p.2→p.1≤2*(h+1-p.2)→(p,u)∉(S true h c (2*h)).2)→ r (2^k)

private lemma p7_h4_iff :
    p7_P4 p7_E p7_D p7_O p7_B p7_V p7_N (fun o h Q t => let b : ℤ := o.toNat; let m (p : OMA.S_oeis_a194433.Point) := if o then p.swap else (p.1, 2 * h - p.2); let q (i : ℤ) : OMA.S_oeis_a194433.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2); Nat.rec ((Finset.range h).biUnion (fun i => let p : OMA.S_oeis_a194433.Point := if o then ((i : ℤ), h - 1 - i) else (0, 2 * i + 1); {p7_E p (p + (1, b - 1)), p7_E p (p + (1 - b, 1))}) ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {p7_E p w, p7_E (m p) (m w)}, ∅) (fun n z => let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b); let c u v := if Q u then {p7_E u v} else ∅; let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun v => p7_E e.1 (e.1 + v)) ∪ if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then c p g ∪ c (m p) (m g) else ∅; let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t) ↔
    (p7_P4 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_R_tgt) := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P4 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_R_src ↔ _
  rw [p7_hR]
theorem OMA.solution : OMA.R_oeis_a194696_R1_H2_R1.H4 := by
  have h : OMA.R_oeis_a194433_R1_H2_R1.H4 := leafSol
  have hL1 : ∀ (x a b c : ℤ), (x ∈ ([a, b, c] : List ℤ)) ↔ (x ∈ ({a, b, c} : Finset ℤ)) := fun _ _ _ _ => by simp
  have h0 : p7_P4 OMA.S_oeis_a194433.mkEdge OMA.S_oeis_a194433.isDiag OMA.S_oeis_a194433.oppDiag (fun d => (OMA.S_oeis_a194433.branchDirs d).toFinset) OMA.S_oeis_a194433.vertices OMA.S_oeis_a194433.neighbors p7_R_tgt := by
    dsimp only [p7_P4, OMA.R_oeis_a194433_R1_H2_R1.H4] at h ⊢
    simp only [hL1]
    exact h
  exact p7_h4_iff.mpr h0
end P7Bridge
