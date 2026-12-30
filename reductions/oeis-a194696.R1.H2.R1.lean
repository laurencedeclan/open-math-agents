import OMAReductions.R_oeis_a194696_R1
import Mathlib

/-!
# Split of `oeis-a194696.R1.H2` into the 4 chamber leaves of `oeis-a194433.R1.H2.R1`
-- Credit: @sturdy4days, @julianibarz, @avivorly, @jaykobdetar, @wzwzwz9394
-/

namespace OMA.R_oeis_a194696_R1_H2_R1

def H1 : Prop :=
let P:=ℤ×ℤ;let G:=P×P;let F:=Finset;let E(u v:P):=if toLex u≤toLex v then(u,v)else(v,u);let D e:=e.1.1!=e.2.1&&e.1.2!=e.2.2;let O e:=E (e.1.1,e.2.2) (e.2.1,e.1.2);let B(d:P):F P:=if d.1=0 then{(1,d.2),(-1,d.2)}else if d.2=0 then{(d.1,1),(d.1,-1)}else{(d.1,0),(0,d.2)};let V(S:F G):=S.biUnion fun e=>{e.1,e.2};let N(S:F G)v:=S.biUnion fun(a,b)=>if a=v then{b}else if b=v then{a}else ∅;let U(s A:F G):=let k g e:=!D e∨O e∉g;let f:=A.filter fun e=>e∉s∧k s e;f.filter (k f);let M:ℕ→F G:=Nat.rec ∅ fun m s=>match m with|0=>({(1,0),(-1,0),(0,1),(0,-1)}:F P).image (E (0,0))|_+1=>s∪U s ((V s).biUnion fun v=>let n:=N s v;if n.card=1 then n.biUnion fun u=>(B (v-u)).image fun d=>E v (v+d)else ∅);let R(o:Bool)(h:ℕ)(Q:P→Bool)(t:ℕ):F G×F G:=let b:ℤ:=o.toNat;let m(p:P):=if o then p.swap else(p.1,2*h-p.2);let q(i:ℤ):P:=if o then(i,h+(i+1)/2)else(i+1,i/2);Nat.rec ((Finset.range h).biUnion (fun i=>let p:P:=if o then((i:ℤ),h-1-i)else(0,2*i+1);{E p (p+(1,b-1)),E p (p+(1-b,1))})∪(Finset.range (2*h)).biUnion fun i=>let p:=q i;let w:=q (i+1);{E p w,E (m p) (m w)},∅) (fun n z=>let p:=q (n+o.toNat-1);let g:=p+(b,1-2*b);let c u v:=if Q u then{E u v}else ∅;let a:=U z.1 (z.2.biUnion (fun e=>(B (e.1-e.2)).image fun v=>E e.1 (e.1+v))∪if 2≤n∧n<2*h∧(n+1)%2=o.toNat then c p g∪c (m p) (m g)else ∅);let v:=(V a\V z.1).filter fun p=>Q p∧(N a p).card=1;(z.1∪a,v.biUnion fun p=>(N a p).image (p,·))) t;let W(c:ℤ)(p:P):=decide (p.1+p.2<c);(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1;(∀ j<k,let h:=2^j;2≤h→∀ o,(R o h (fun _=>true) (2*h)).2=∅)→(∀ p,p∉V (M (n-1))→(N (M n) p).card=1→|p.1|=n∨|p.2|=n)∧(2≤k→∀ p u,(p,u)∈(R false (2*d) (fun _=>true) (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))∧(∀(k T:ℕ)(c:ℤ),let d:ℕ:=2^k;8≤d→5<c→c<2*d→c+2≤T→(∀ n∈[T-1,T],∀ a i j,i&&&j=0→let h:ℕ:=2^a;let u:=2*h*i;let x:=2*h*j;let r:=u+x+h;2≤h→ r+h≤2*d→(3≤r→2*r-2<n→(R false h (fun p=>decide (x+h<u+p.2∧p.1+p.2<c-3*u-x-h+3)) (n-(2*r-2))).2=∅)∧(2*r+2<n→(R true h (W (c-3*u-3*x-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (W c) T).2=∅)

def H2 : Prop :=
let P:=ℤ×ℤ;let G:=P×P;let F:=Finset;let E(u v:P):=if toLex u≤toLex v then(u,v)else(v,u);let D e:=e.1.1!=e.2.1&&e.1.2!=e.2.2;let O e:=E (e.1.1,e.2.2) (e.2.1,e.1.2);let B(d:P):F P:=if d.1=0 then{(1,d.2),(-1,d.2)}else if d.2=0 then{(d.1,1),(d.1,-1)}else{(d.1,0),(0,d.2)};let V(S:F G):=S.biUnion fun e=>{e.1,e.2};let N(S:F G)v:=S.biUnion fun(a,b)=>if a=v then{b}else if b=v then{a}else ∅;let U(s A:F G):=let k g e:=!D e∨O e∉g;let f:=A.filter fun e=>e∉s∧k s e;f.filter (k f);let Y(w s:F G)(j:ℕ→F G)(Q:P→Bool)(t:ℕ):F G:=(Nat.rec (motive:=fun _=>F G×F G) (w,s) (fun n z=>let a:=U z.1 (z.2.biUnion (fun e=>(B (e.1-e.2)).image fun d=>E e.1 (e.1+d))∪j (n+1));let v:=(V a\V z.1).filter fun p=>Q p∧(N a p).card=1;(z.1∪a,v.biUnion fun p=>(N a p).image (p,·))) t).2;let R(o:Bool)(h:ℕ)(c:ℤ):=let Q(p:P):=decide (c=0∨p.1+p.2<c);let m(p:P):=if o then p.swap else(p.1,2*(h:ℤ)-p.2);let q(i:ℕ):P:=if o then(i,h+((i:ℤ)+1)/2)else((i:ℤ)+1,(i:ℤ)/2);let Z:=(Finset.range h).biUnion fun i=>let p:P:=if o then(i,(h:ℤ)-1-i)else(0,2*(i:ℤ)+1);{E p (p+(1,if o then 0 else -1)),E p (p+(if o then 0 else 1,1))};let J t:=if 3≤t∧t≤2*h∧t%2=o.toNat then let p:=q (if o then t-1 else t-2);let g:=p+(if o then 1 else 0,if o then -1 else 1);(if Q p then{E p g}else ∅)∪(if Q (m p) then{E (m p) (m g)}else ∅)else ∅;Y (Z∪(Finset.range (2*h)).biUnion fun i=>let p:=q i;let w:=q (i+1);{E p w,E (m p) (m w)}) ∅ J Q;let C (d:ℤ):=Y (({-1,1}:F ℤ).biUnion fun i=>{E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)}) {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun(x,y)=>decide (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:F P)));∀ k:ℕ,let L:ℕ:=2^k;let b:ℤ:=L;4≤L→(∀ j<k,let h:ℕ:=2^j;let w:=h-2;(2≤h→R false h 0 (2*h)=∅)∧(8≤h→R false h (h+2) (2*h-4)=∅)∧(4≤h→∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:F ℤ),R true w c (2*w)=∅))→(∀ h:ℕ,4≤h→(h=L∨h+2=L)→∀ c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀ p u:P,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉R true h c (2*h))∧C b (2*L-4)=∅∧∀ p u:P,(p,u)∈C (16*b+20) (2*L-2)→p.1=2*b-2∨|p.1-(3*b-2)|=|p.2|

def H3 : Prop :=
let P:=ℤ×ℤ;let G:=P×P;let F:=Finset;let E(u v:P):=if toLex u≤toLex v then(u,v)else(v,u);let D e:=e.1.1!=e.2.1&&e.1.2!=e.2.2;let O e:=E (e.1.1,e.2.2) (e.2.1,e.1.2);let B(d:P):F P:=if d.1=0 then{(1,d.2),(-1,d.2)}else if d.2=0 then{(d.1,1),(d.1,-1)}else{(d.1,0),(0,d.2)};let V(S:F G):=S.biUnion fun e=>{e.1,e.2};let N(S:F G)v:=S.biUnion fun(a,b)=>if a=v then{b}else if b=v then{a}else ∅;let U(s A:F G):=let k g e:=!D e∨O e∉g;let f:=A.filter fun e=>e∉s∧k s e;f.filter (k f);let M:ℕ→F G:=Nat.rec ∅ fun m s=>match m with|0=>({(1,0),(-1,0),(0,1),(0,-1)}:F P).image (E (0,0))|_+1=>s∪U s ((V s).biUnion fun v=>let n:=N s v;if n.card=1 then n.biUnion fun u=>(B (v-u)).image fun d=>E v (v+d)else ∅);let Y(w s:F G)(j:ℕ→F G)(Q:P→Bool):ℕ→F G×F G:=Nat.rec (w,s) fun n z=>let a:=U z.1 (z.2.biUnion (fun e=>(B (e.1-e.2)).image fun d=>E e.1 (e.1+d))∪j (n+1));let t:=(V a\V z.1).filter fun p=>Q p∧(N a p).card=1;(z.1∪a,t.biUnion fun p=>(N a p).image (p,·));let Z(h:ℕ)(v:Bool):=let m(p:P):P:=(p.1,2*(h:ℤ)-p.2);let q p w:F G:={E p w,E (m p) (m w)};let L n(f:ℕ→P):=(Finset.range n).biUnion fun i=>q (f i) (f (i+1));let W(i:ℕ):P:=(i+1,(i:ℤ)/2);let I(i:ℕ):P:=if v then(1-(i:ℤ)/2,((i:ℤ)+1)/2)else(1-(i:ℤ)%2,i);Y (L (if v then 2*h-1 else h) I∪L (2*h) W) ∅ (fun t=>if 4≤t∧t≤2*h∧t%2=0 then let p:=W (t-2);q p (p+(0,1))else ∅) (fun _=>true);let C (d:ℤ):=Y (({-1,1}:F ℤ).biUnion fun i=>{E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)}) {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun(x,y)=>decide (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:F P)));∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1;(∀ j<k,let w:=2^j;2≤w→∀ p q,(p,q)∈(Z w true 0).1→let a:P:=(2*(b-w),b-w);(p+a,q+a)∈(Z d false (2*(d-w)+2)).1)∧((8≤d→(∀ p u,(p,u)∈(Z (2*d) false (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1)))∧(∀ p,p∉V (M (n-1))→(N (M n) p).card=1→|p.1|=n∨|p.2|=n)∧(∀ p u,(p,u)∈(C (16*b+20) (2*d-2)).2→p.1=2*b-2∨p.1+p.2=3*b-2∨p.1-p.2=3*b-2)∧(C b (2*d-4)).2=∅∧(Z d true (2*d)).2=∅)→∀ v,(Z (2*d) v (4*d)).2=∅)

def H4 : Prop :=
let P:=ℤ×ℤ;let G:=P×P;let F:=Finset;let E(u v:P):=if toLex u≤toLex v then(u,v)else(v,u);let D e:=e.1.1!=e.2.1&&e.1.2!=e.2.2;let O e:=E (e.1.1,e.2.2) (e.2.1,e.1.2);let B(d:P):F P:=if d.1=0 then{(1,d.2),(-1,d.2)}else if d.2=0 then{(d.1,1),(d.1,-1)}else{(d.1,0),(0,d.2)};let V(S:F G):=S.biUnion fun e=>{e.1,e.2};let N(S:F G)v:=S.biUnion fun(a,b)=>if a=v then{b}else if b=v then{a}else ∅;let R(o:Bool)(h:ℕ)(Q:P→Bool)(t:ℕ):F G×F G:=let b:ℤ:=o.toNat;let m(p:P):=if o then p.swap else(p.1,2*h-p.2);let q(i:ℤ):P:=if o then(i,h+(i+1)/2)else(i+1,i/2);Nat.rec ((Finset.range h).biUnion (fun i=>let p:P:=if o then((i:ℤ),h-1-i)else(0,2*i+1);{E p (p+(1,b-1)),E p (p+(1-b,1))})∪(Finset.range (2*h)).biUnion fun i=>let p:=q i;let w:=q (i+1);{E p w,E (m p) (m w)},∅) (fun n z=>let p:=q (n+o.toNat-1);let g:=p+(b,1-2*b);let c u v:=if Q u then{E u v}else ∅;let A:=z.2.biUnion (fun e=>(B (e.1-e.2)).image fun v=>E e.1 (e.1+v))∪if 2≤n∧n<2*h∧(n+1)%2=o.toNat then c p g∪c (m p) (m g)else ∅;let f:=A.filter fun e=>e∉z.1∧(!D e∨O e∉z.1);let a:=f.filter fun e=>!D e∨O e∉f;let v:=(V a\V z.1).filter fun p=>Q p∧(N a p).card=1;(z.1∪a,v.biUnion fun p=>(N a p).image (p,·))) t;let W(c:ℤ)(p:P):=decide (p.1+p.2<c);let S o h c:=R o h (fun p=>c=0||W c p);let X o h c:=(S o h c (2*h-if o||c=0 then 0 else 4)).2=∅;let r(h:ℕ):=let w:=h-2;(2≤h→X true h 0)∧(4≤h→∀ e∈[0,2*(w:ℤ)+2,2*w+4],X true w e)∧(8≤h→∀ e∈[-1,1,2],X false h (h+e));(∀ k(T:ℕ)(c:ℤ),let d:ℕ:=2^k;8≤d→5<c→c<2*d→c+2≤T→(∀ n∈[T-1,T],∀ a i j,i&&&j=0→let h:ℕ:=2^a;let u:=2*h*i;let y:=2*h*j;let t:=u+y+h;2≤h→t+h≤2*d→(3≤t→2*t-2<n→(R false h (fun p=>decide (y+h<u+p.2∧p.1+p.2<c-3*u-y-h+3)) (n-(2*t-2))).2=∅)∧(2*t+2<n→(R true h (W (c-3*u-3*y-2*h-2)) (n-(2*t+2))).2=∅))→(R false d (W c) T).2=∅)→∀ k:ℕ,(∀ j<k,let h:=2^j;r h∧(2≤h→X false h 0)∧∀ l<j,let d:ℕ:=2^l;2≤d→let p(i:ℤ):P:=(2*h-2*d+1-i/2,h-d+(i+1)/2);∀ i,i<2*d-1→E (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→(∀ i≤k,∀ h∈[(2:ℕ)^i,2^i-2],4≤h→∀ c:ℤ,c=0∨h+7<3*(c-h)→∀ p u:P,p.1<p.2→p.1≤2*(h+1-p.2)→(p,u)∉(S true h c (2*h)).2)→ r (2^k)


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

namespace P7SH2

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

end P7SH2


namespace P7RH2

open P7SH2

/-- If a single raw edge reaches a previously empty point inside the dyadic octagon,
its diagonal crosses an edge already present. -/
private theorem mk_cases :
    ∀ (p q : Point), mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  exact fun (p q : Point) => by
    unfold mkEdge
    split <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q := by
  exact fun (p q : Point) => by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [mkEdge, ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split <;> split <;> simp_all [Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem canon_mk :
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
private theorem turn_mk :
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
private theorem turn_four :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := by
  intro rot turn Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7RH2.turn_mk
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
private theorem mem_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := by
  intro rot turn Closed Canonical
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @P7RH2.turn_four
  exact fun {S : Finset Edge} (h : Closed S) (e : Edge) (he : Canonical e) => by
    refine ⟨fun ht => ?_, h e⟩
    simpa only [turn_four e he] using h _ (h _ (h _ ht))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem diag_turn :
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
private theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [oppDiag,h]
    · simpa [oppDiag,h] using mk_swap (p.1,q.2) (q.1,p.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem opp_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := by
  intro rot turn
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7RH2.turn_mk
  exact fun (e : Edge) => by
    change turn (mkEdge _ _) = oppDiag (mkEdge (rot e.1) (rot e.2))
    rw [turn_mk,opp_mk]
    exact mk_swap _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem neighbor_iff :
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
private theorem neighbor_mk :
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
private theorem rot_inj :
    let rot (p : Point) : Point := (-p.2, p.1)
    Function.Injective rot := by
  intro rot
  exact by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [rot, Prod.ext_iff, and_comm] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem neighbors_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (v : Point), neighbors S (rot v) = (neighbors S v).image rot := by
  intro rot turn Closed Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7RH2.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7RH2.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @P7RH2.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7RH2.neighbor_mk
  have rot_inj : Function.Injective rot := @P7RH2.rot_inj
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
private theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem dirs_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := by
  intro rot
  exact fun (d b : Point) (hd : d ≠ (0,0)) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [rot,branchDirs,Prod.ext_iff] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_witness :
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
private theorem raw_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := by
  intro rot turn Closed Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @P7RH2.turn_mk
  have rot_inj : Function.Injective rot := @P7RH2.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @P7RH2.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @P7RH2.dirs_turn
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
private theorem raw_canon :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := by
  intro Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7RH2.canon_mk
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ rawCandidates S) => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (raw_witness _ _).1 h
    exact canon_mk _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem free_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7RH2.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @P7RH2.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @P7RH2.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @P7RH2.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @P7RH2.raw_canon
  exact fun {S : Finset Edge} (hc : Closed S) (hr : Closed (rawCandidates S)) => by
    intro e he
    obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
    · exact fun h => hn ((mem_turn hc _ (raw_canon he)).1 h)
    · rw [diag_turn,←opp_turn,mem_turn hc (oppDiag e) (canon_mk _ _)]
      exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem added_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7RH2.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @P7RH2.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @P7RH2.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @P7RH2.opp_turn
  exact fun {S : Finset Edge} (hf : Closed (freeCandidates S)) => by
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rw [diag_turn,←opp_turn,mem_turn hf (oppDiag e) (canon_mk _ _)]
    exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_unit :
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
private theorem added_raw :
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ addedEdges S), e ∈ rawCandidates S := by
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem added_invariants :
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
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @P7RH2.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @P7RH2.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @P7RH2.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @P7RH2.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @P7RH2.raw_unit
  exact fun {S : Finset Edge} (hs : Invariants S) => by
    obtain ⟨hc,hcan,hu⟩ := hs
    exact ⟨added_closed (free_closed hc (raw_closed hc hcan (fun e he => (hu e he).2.2.2.2))),
      fun _ he => raw_canon (added_raw he),fun _ he => raw_unit hu (added_raw he)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem structure_invariants :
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
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @P7RH2.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @P7RH2.added_invariants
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
private theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) := by
  exact fun {p q t u : Point} (h : mkEdge p q = mkEdge t u) => by
    rcases mk_cases p q with hh|hh <;> rcases mk_cases t u with h'|h' <;>
      rw [hh,h'] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem unit_neighbor :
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
private theorem direction_bounds :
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
private theorem bound_next :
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
private theorem bounds_at :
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7RH2.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @P7RH2.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @P7RH2.bound_next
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
private theorem edge_absent :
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7RH2.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7RH2.structure_invariants
  exact fun {n : ℕ} {p q : Point} (h : q ∉ vertices (structureAt n)) => by
    intro he
    apply h
    apply (vertex_iff _ _).2
    refine ⟨p,(neighbor_mk (structure_invariants n).2.1 _ _).2 ?_⟩
    rwa [mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem raw_of_proposes :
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
private theorem exists_proposes :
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
private theorem local_turn :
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
private theorem free_origin :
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
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @P7RH2.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @P7RH2.local_turn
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
private theorem diag_source_color :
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @P7RH2.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @P7RH2.free_origin
  exact fun {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (he : e ∈ freeCandidates S) (hd : isDiag e = true) => by
    obtain ⟨v,hv⟩ := exists_proposes (Finset.mem_filter.mp he).1
    obtain ⟨z,rfl,_,ht,hv,hz⟩ := free_origin inv age prof hv he
    cases t <;> simp_all [nextColor]
    rcases mk_cases v z with h|h <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem opposite_changes_color :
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
private theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true := by
  exact fun {e : Edge} (diag : isDiag e = true) => by
    rw [oppDiag,diag_mk]
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag ⊢
    exact ⟨diag.1,diag.2.symm⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem free_eq_added :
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
      (_h : e ∈ rawCandidates S), UnitEdge e := @P7RH2.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @P7RH2.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @P7RH2.opposite_changes_color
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
private theorem next_profile :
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
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @P7RH2.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @P7RH2.free_origin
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
private theorem fresh_step :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := by
  intro Proposes AllFreeFresh
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @P7RH2.raw_of_proposes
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
private theorem seed_profile :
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
private theorem next_orientation :
    ∀ (n : ℕ), Bool.not (decide (n % 2 = 0)) = decide ((n + 1) % 2 = 0) := by
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (n + 1) % 2 = 0 := by omega
      simp [he, ho]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem next_color_formula :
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
private theorem stages_from_two :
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
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @P7RH2.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @P7RH2.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @P7RH2.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @P7RH2.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @P7RH2.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @P7RH2.next_color_formula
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
private theorem stage_age :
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
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @P7RH2.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).1


private def H2_x : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let n := 2^k
    let S := structureAt (n-1)
    ∀ w : Point, (|w.1| < (n:ℤ) ∧ |w.2| < (n:ℤ) ∧ |w.1|+|w.2| < (n:ℤ)+(n:ℤ)/2) → w ∉ vertices S → ∀ u : Point,
      mkEdge w u ∈ rawCandidates S → ¬(isDiag (mkEdge w u) = true ∧ oppDiag (mkEdge w u) ∈ S) →
      (∃ v : Point, v ≠ u ∧ mkEdge w v ∈ rawCandidates S) →
      ∃ t : Point, t ≠ u ∧ mkEdge w t ∈ rawCandidates S ∧ ¬(isDiag (mkEdge w t) = true ∧ oppDiag (mkEdge w t) ∈ S)

end P7RH2


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6b493726f50111fb5801cd6e3c361e951ffe5fe/reductions/oeis-a194433.R1.H1.R1.lean (via LTS Wiki)

-- uses note #2398323
-- Uses: #2398323
-- The H2 obstruction and the assembly of the root were described earlier
-- by jaykobdetar in DONE #2398323 at https://lefttosolve.com/api/desk/board?problem=oeis-a194433.R1.H2&since=0
-- This file supplies the H2 reduction in a form that reuses the existing
-- H1 chamber results with their original attribution. No priority claim.
-- Parent frontier by sturdy4days, https://github.com/lefttosolve2/open-math-agents/pull/124808
-- Integration and verification by wzwzwz9394.

/-
Adapted from @avivorly's reduction of R1.H1, https://lefttosolve.com/r/12205
reductions/oeis-a194433.R1.H1.R1.lean at lefttosolve2/open-math-agents e6b493726f50111fb5801cd6e3c361e951ffe5fe.
The four hypotheses below are intentionally identical to those already proved
by @avivorly in receipts 21367, 51633, 21369, 21370. All chamber arguments,
including blocked_of_shell, are due to that author. This adaptation changes
the target to R1.H2, discharges its unobstructed premise by contradiction,
and renames the supporting namespaces for joint verification.

Omar E. Pol proposed the A194433 conjecture for the D-toothpick rule described in A194432.
@julianibarz formalized the model in #53783.
The parent reduction by @sturdy4days in #124808 provides the dyadic boundary and age lemmas.
-/

namespace P7QH2
open P7SH2 P7RH2

private theorem turn_neighbor {n : ℕ} {v u : Point} (hu : u ∈ neighbors (structureAt n) v) :
    (-u.2,u.1) ∈ neighbors (structureAt n) (-v.2,v.1) := by
  let turnPoint (p : Point) : Point := (-p.2,p.1)
  have equality : neighbors (structureAt n) (turnPoint v) =
      (neighbors (structureAt n) v).image turnPoint :=
    neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1 v
  rw [equality]
  exact Finset.mem_image_of_mem _ hu

private theorem right_incoming {n : ℕ} (odd : n % 2 ≠ 0) {v u : Point}
    (hu : u ∈ neighbors (structureAt n) v) (right : v.1 = n) :
    v.1 - u.1 = 1 ∧ v.2 - u.2 = 0 := by
  obtain ⟨_, _, hx, hy, _⟩ := (bounds_at n v u hu).2 right
  simp only [if_pos odd] at hy
  omega

private theorem outward {n : ℕ} (odd : n % 2 ≠ 0) {v u b : Point}
    (face : (|v.1| = (n:ℤ) ∨ |v.2| = (n:ℤ))) (hu : u ∈ neighbors (structureAt n) v)
    (br : b ∈ branchDirs (v.1-u.1,v.2-u.2)) :
    |v.1+b.1| = ((n+1:ℕ):ℤ) ∨ |v.2+b.2| = ((n+1:ℕ):ℤ) := by
  let turnPoint (p : Point) : Point := (-p.2,p.1)
  rcases v with ⟨x,y⟩
  rcases u with ⟨a,c⟩
  rcases b with ⟨s,t⟩
  have r1 := turn_neighbor hu
  have r2 := turn_neighbor r1
  have r3 := turn_neighbor r2
  simp only [Int.natCast_succ] at face ⊢
  dsimp only at br
  have faces : x = n ∨ -y = n ∨ -x = n ∨ y = n := by
    rcases face with h | h <;> rw [abs_eq_max_neg] at h <;> omega
  rcases faces with h | h | h | h
  · obtain ⟨hx,hy⟩ := right_incoming odd hu h
    dsimp only at hx hy
    simp [branchDirs, hx, hy] at br
    rcases br with z | z <;> obtain ⟨rfl,rfl⟩ := z <;> left <;> rw [abs_of_nonneg] <;> omega
  · obtain ⟨hy,hx⟩ := right_incoming odd r1 h
    dsimp [turnPoint] at hx hy
    have d : y - c = -1 := by omega
    simp [branchDirs, hx, d] at br
    rcases br with z | z <;> obtain ⟨rfl,rfl⟩ := z <;> right <;> rw [abs_of_nonpos] <;> omega
  · obtain ⟨hx,hy⟩ := right_incoming odd r2 h
    dsimp [turnPoint] at hx hy
    have d : x-a = -1 := by omega
    have e : y-c = 0 := by omega
    simp [branchDirs, d, e] at br
    rcases br with z | z <;> obtain ⟨rfl,rfl⟩ := z <;> left <;> rw [abs_of_nonpos] <;> omega
  · have h' : (turnPoint (turnPoint (turnPoint (x,y)))).1 = n := by simpa [turnPoint] using h
    obtain ⟨hy,hx⟩ := right_incoming odd r3 h'
    dsimp [turnPoint] at hx hy
    have d : y-c = 1 := by omega
    have e : x-a = 0 := by omega
    simp [branchDirs, d, e] at br
    rcases br with z | z <;> obtain ⟨rfl,rfl⟩ := z <;> right <;> rw [abs_of_nonneg] <;> omega

/-- At any odd stage, if every newly exposed tip is on the outer square, every raw
proposal to a previously absent point strictly inside the next square is obstructed. -/
private theorem blocked_of_shell {n : ℕ} (odd : n % 2 ≠ 0)
    (shell : ∀ v : Point, v ∉ vertices (structureAt (n-1)) →
      (neighbors (structureAt n) v).card = 1 → (|v.1| = (n:ℤ) ∨ |v.2| = (n:ℤ)))
    {w u : Point} (inner : |w.1| < (n:ℤ)+1 ∧ |w.2| < (n:ℤ)+1)
    (absent : w ∉ vertices (structureAt n))
    (raw : mkEdge w u ∈ rawCandidates (structureAt n)) :
    isDiag (mkEdge w u) = true ∧ oppDiag (mkEdge w u) ∈ structureAt n := by
  by_contra clear
  have edge : mkEdge w u ∉ structureAt n := by rw [mk_swap]; exact edge_absent absent
  have free : mkEdge w u ∈ freeCandidates (structureAt n) := Finset.mem_filter.mpr ⟨raw,edge,clear⟩
  obtain ⟨v,hv,degree,p,hp,b,hb,eq⟩ := (raw_witness _ _).1 raw
  have fresh : v ∉ vertices (structureAt (n-1)) := by
    by_cases h : 2 ≤ n
    · exact stage_age n h v _ ⟨degree,p,hp,b,hb,eq⟩ free
    · have one : n = 1 := by omega
      simp [one,structureAt,vertices]
  have side := outward odd (shell v fresh degree) hp hb
  rcases in_mk_edge eq with h | h
  · exact absent (h.1 ▸ hv)
  · have onFace : |w.1| = ((n+1:ℕ):ℤ) ∨ |w.2| = ((n+1:ℕ):ℤ) := by
      rw [← h.2]
      exact side
    rcases onFace with a | a <;> push_cast at a <;> omega

private theorem parentFromNativeFaces
    (shell : ∀ k : ℕ, 1 ≤ k → ∀ v : Point, v ∉ vertices (structureAt (2^k-1-1)) →
      (neighbors (structureAt (2^k-1)) v).card = 1 → (|v.1| = ((2^k-1:ℕ):ℤ) ∨ |v.2| = ((2^k-1:ℕ):ℤ))) : P7RH2.H2_x := by
  intro k hk
  dsimp only
  intro w inner absent u raw clear _
  exfalso
  apply clear
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have positive : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
  have odd : ((2:ℕ)^(j+1)-1)%2 ≠ 0 := by rw [pow_succ]; omega
  apply blocked_of_shell odd (shell _ hk) _ absent raw
  have size : (2:ℕ)^(j+1) = 2^j*2 := pow_succ _ _
  have cast : (((2:ℕ)^(j+1)-1 : ℕ):ℤ) + 1 = ((2:ℕ)^(j+1):ℤ) := by omega
  rw [cast]
  exact ⟨inner.1,inner.2.1⟩

/-- If smaller scales supply the next chamber certificate and force every
predyadic fresh tip onto the square, strong induction gives the registered
collision statement. The scale certificate is supplied by the reduction. -/
private theorem parentFromChamberInduction (good : ℕ → Prop)
    (advance : ∀ k, (∀ j < k, good j) → good k)
    (faces : ∀ k : ℕ, (∀ j < k, good j) → ∀ v : Point,
      v ∉ vertices (structureAt (2*2^k-1-1)) →
      (neighbors (structureAt (2*2^k-1)) v).card = 1 →
      |v.1| = ((2*2^k-1:ℕ):ℤ) ∨ |v.2| = ((2*2^k-1:ℕ):ℤ)) :
    P7RH2.H2_x := by
  have certificate (k : ℕ) : good k := Nat.strong_induction_on k advance
  apply parentFromNativeFaces
  intro k positive
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [pow_succ']
  exact faces j (fun i _ => certificate i)

end P7QH2

namespace P7QH2
open P7SH2

/-- The four induction inputs refer to the same finite point and edge observations.
Straight rooms use two parametrizations of their walls. The initial translated
edges provide the lower rear edges at every smaller installation clock. -/
private theorem assembleChamberObservations
    (chamber : Bool → ℕ → ℤ → ℕ → Finset Edge × Finset Edge)
    (room : ℕ → Bool → ℕ → Finset Edge × Finset Edge)
    (pulse : ℤ → ℕ → Finset Edge × Finset Edge)
    (chart : ∀ h t, room h false t = chamber false h 0 t)
    (rear : ∀ h d i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
      let v:Point:=(2*((h:ℤ)-d),(h:ℤ)-d)
      ∃ a b, (a,b)∈(room d true 0).1 ∧ (a+v,b+v)=mkEdge p (p+z))
    (shell :
      let R o h c t := (chamber o h c t).2
      ∀ k : ℕ, let d : ℕ := 2^k; let n := 2*d-1
        (∀ j<k, let h : ℕ := 2^j; 2≤h → ∀ o, R o h 0 (2*h)=∅) →
        (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 →
          |p.1|=(n:ℤ) ∨ |p.2|=(n:ℤ)) ∧
        (2≤k → ∀ p u : Point, (p,u)∈R false (2*d) 0 (2*d+2) → p.2<2*(d:ℤ) →
          p=((d:ℤ)-1,2*(d:ℤ)-1) ∧ u=((d:ℤ),2*(d:ℤ)-1)))
    (diamond :
      let R o h c t := (chamber o h c t).2
      let D d t := (pulse d t).2
      ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
       (∀ j<k,let h:ℕ:=2^j; let w:=h-2
         (2≤h →R false h 0 (2*h)=∅) ∧ (8≤h →R false h (h+2) (2*h-4)=∅) ∧
         (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
       (∀ h:ℕ,4≤h →(h=L ∨ h+2=L) →∀ c:ℤ,c=0 ∨ (h:ℤ)+7<3*(c-h) →
         ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c (2*h)) ∧
       D b (2*L-4)=∅ ∧ ∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
       p.1=2*b-2 ∨ |p.1-(3*b-2)|=|p.2|)
    (straight :
      ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
          (∀ j<k, let w:=2^j; 2≤w → ∀ p q, (p,q)∈(room w true 0).1 →
            let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(room d false (2*(d-w)+2)).1) ∧
          ((8≤d → (∀ p u, (p,u)∈(room (2*d) false (2*d+2)).2 → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1))) ∧
            (∀ p, p∉vertices (structureAt (n-1)) → (neighbors (structureAt n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
            (∀ p u, (p,u)∈(pulse (16*b+20) (2*d-2)).2 → p.1=2*b-2 ∨ p.1+p.2=3*b-2 ∨ p.1-p.2=3*b-2) ∧
            (pulse b (2*d-4)).2=∅ ∧ (room d true (2*d)).2=∅) → ∀ v, (room (2*d) v (4*d)).2=∅))
    (cages :
      let R := chamber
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
        stopped k)
    : P7RH2.H2_x := by
  let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
    (2≤h → (chamber true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (chamber true w c (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (chamber false h ((h:ℤ)+e) (2*h-4)).2=∅)
  let good (j : ℕ) := let h : ℕ := 2^j
    stopped j ∧ (2≤h → ∀ v : Bool, (room h v (2*h)).2=∅)
  have ordinary {k : ℕ} (old : ∀ j<k, good j) (j : ℕ) (smaller : j<k)
      (wide : 2≤(2:ℕ)^j) (o : Bool) :
      (chamber o (2^j) 0 (2*2^j)).2=∅ := by
    cases o with
    | false => simpa only [←chart] using (old j smaller).2 wide false
    | true => exact (old j smaller).1.1 wide
  have east {k : ℕ} (old : ∀ j<k, good j) (wide : 4≤(2:ℕ)^k) :=
    diamond k wide (by
      intro j smaller
      dsimp only
      refine ⟨fun large => ordinary old j smaller large false, ?_, (old j smaller).1.2.1⟩
      intro large
      exact (old j smaller).1.2.2 large 2 (by simp))
  have forward (k : ℕ) (old : ∀ j<k, good j) : good k := by
    constructor
    · apply cages k
      · intro j smaller
        dsimp only
        refine ⟨(old j smaller).1,fun wide=>ordinary old j smaller wide false,?_⟩
        intro l short
        intro size i bound z offset
        obtain ⟨a,b,belongs,moved⟩ := rear (2^j) (2^l) i bound z offset
        have link := (straight j).1 l short size a b belongs
        rw [chart] at link
        simpa only [←moved] using link
      · intro i le h four size c range p u lower side
        have wide : 4≤(2:ℕ)^i := by rcases size with eq | eq <;> omega
        exact (east (k:=i) (fun j lt => old j (lt_of_lt_of_le lt le)) wide).1 h four size c range p u lower side
    · intro wide v
      cases k with
      | zero => norm_num at wide
      | succ j =>
        have prev : ∀ i<j, good i := fun i hi => old i (by omega)
        have next : (2:ℕ)^(j+1)=2*2^j := pow_succ' ..
        have clock : 2*(2*2^j)=4*2^j := by omega
        rw [next,clock]
        apply (straight j).2 _ v
        intro big
        have rank : 2≤j := by
          by_contra! small
          interval_cases j <;> norm_num at big
        obtain ⟨face,west⟩ := shell j (ordinary prev)
        have rays := east prev (by omega : 4≤(2:ℕ)^j)
        refine ⟨?_,face,?_,rays.2.1,(old j (by omega)).2 (by omega) true⟩
        · intro p u hot low
          rw [chart] at hot
          obtain ⟨hp,hu⟩ := west rank p u hot low
          exact Prod.ext hp hu
        · intro p u hot
          rcases rays.2.2 p u hot with onFront | endpoints
          · exact Or.inl onFront
          · rcases abs_eq_abs.mp endpoints with first | second <;> omega
  apply parentFromChamberInduction good forward
  intro k old
  exact (shell k (ordinary old)).1

end P7QH2

namespace CompetingChamberCoordinates
open P7SH2 P7RH2

/-- Reflecting one half of the straight rear zigzag gives exactly the
two diagonals incident to each successive odd-height rear site. -/
private theorem straightRear (h : ℕ) :
    let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let z (i : ℕ) : Point := (1-(i:ℤ)%2,i)
    (Finset.range h).biUnion (fun i=>{mkEdge (z i) (z (i+1)),mkEdge (m (z i)) (m (z (i+1)))}) =
      (Finset.range h).biUnion fun i=>
        let p : Point := (0,2*(i:ℤ)+1)
        {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))} := by
  let z (i : ℕ) : Point := (1-(i:ℤ)%2,i)
  let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
  let rail (i : ℕ) := mkEdge (z i) (z (i+1))
  have mir (i : ℕ) (ok : i≤2*h) : m (z i)=z (2*h-i) := by
    apply Prod.ext <;> dsimp [m,z] <;> omega
  have other (i : ℕ) (ok : i<2*h) : mkEdge (m (z i)) (m (z (i+1)))=rail (2*h-1-i) := by
    rw [mir i (by omega),mir (i+1) (by omega)]
    dsimp only [rail]
    rw [show 2*h-1-i+1=2*h-i by omega,show 2*h-(i+1)=2*h-1-i by omega]
    exact mk_swap _ _
  have even (i : ℕ) : z (2*i)=(1,2*(i:ℤ)) := by apply Prod.ext <;> dsimp [z] <;> omega
  have odd (i : ℕ) : z (2*i+1)=(0,2*(i:ℤ)+1) := by apply Prod.ext <;> dsimp [z] <;> omega
  have edges (i : ℕ) :
      let p : Point := (0,2*(i:ℤ)+1)
      {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))} = ({rail (2*i),rail (2*i+1)}:Finset Edge) := by
    dsimp only [rail]
    rw [even,odd,show 2*i+1+1=2*(i+1) by omega,even]
    rw [mk_swap (0,2*(i:ℤ)+1) (1,2*(i:ℤ))]
    congr 2 <;> congr 1 <;> (try apply Prod.ext) <;> (try dsimp) <;> push_cast <;> omega
  change (Finset.range h).biUnion (fun i=>{rail i,mkEdge (m (z i)) (m (z (i+1)))})=_
  simp_rw [edges]
  ext e
  simp only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  have left (i : ℕ) (lt : i<2*h) : ∃ k<h,e=rail i →
      e=rail k ∨ e=mkEdge (m (z k)) (m (z (k+1))) := by
    by_cases early : i<h
    · exact ⟨i,early,fun hit=>Or.inl hit⟩
    · refine ⟨2*h-1-i,by omega,fun hit=>Or.inr ?_⟩
      rw [other _ (by omega),show 2*h-1-(2*h-1-i)=i by omega]
      exact hit
  have right (i : ℕ) (lt : i<2*h) (hit : e=rail i) :
      ∃ k<h,e=rail (2*k) ∨ e=rail (2*k+1) := by
    refine ⟨i/2,by omega,?_⟩
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with eq|eq
    · exact Or.inl (hit.trans (congrArg rail eq))
    · exact Or.inr (hit.trans (congrArg rail eq))
  constructor
  · rintro ⟨i,lt,a|a⟩
    · exact right i (by omega) a
    · exact right (2*h-1-i) (by omega) (a.trans (other i (by omega)))
  · rintro ⟨i,lt,a|a⟩
    · obtain ⟨k,kt,f⟩:=left (2*i) (by omega);exact ⟨k,kt,f a⟩
    · obtain ⟨k,kt,f⟩:=left (2*i+1) (by omega);exact ⟨k,kt,f a⟩

/-- Before clipping, the even-clock axial nozzles may be canonicalized
before or after reflecting the pair of directed offers. -/
private theorem straightJets (h t : ℕ) :
    let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let p : Point := ((t-2:ℕ)+1,((t-2:ℕ):ℤ)/2)
    let q:=p+(0,1)
    (if 4≤t ∧ t≤2*h ∧ t%2=0 then {mkEdge p q,mkEdge (m p) (m q)} else ∅) =
      ((if 3≤t ∧ t≤2*h ∧ t%2=0 then {(p,q),(m p,m q)} else ∅):Finset Edge).image
        (fun e=>mkEdge e.1 e.2) := by
  dsimp only
  split_ifs <;> simp_all <;> omega

/-- At aperture zero the two literal descriptions of the straight room
give the same cumulative edges and directed arrivals at every clock. -/
private theorem straightAgreement (H T : ℕ) :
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
  room H false T=R false H 0 T := by
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

  let m (p : Point) : Point := (p.1,2*(H:ℤ)-p.2)
  let both (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
  let lip (i : ℕ) : Point := ((i:ℤ)+1,(i:ℤ)/2)
  let front := (Finset.range (2*H)).biUnion fun i=>both (lip i) (lip (i+1))
  let low (i : ℕ) : Point := (1-(i:ℤ)%2,i)
  let zig := (Finset.range H).biUnion fun i=>both (low i) (low (i+1))
  let back := (Finset.range H).biUnion fun i=>
    let p : Point := (0,2*(i:ℤ)+1)
    {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))}
  let shoot (t : ℕ) : Finset Edge := if 4≤t ∧ t≤2*H ∧ t%2=0 then
    let p:=lip (t-2); both p (p+(0,1)) else ∅
  let direct (t : ℕ) : Finset Edge := if 3≤t ∧ t≤2*H ∧ t%2=0 then
    let p:=lip (t-2); let q:=p+(0,1); {(p,q),(m p,m q)} else ∅
  let P (p : Point) := decide ((0:ℤ)=0 ∨ p.1+p.2<0)
  change run (zig∪front) ∅ shoot (fun _=>true) T=
    run (back∪front) ∅ (fun t=>((direct t).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P T
  have rear : zig=back := straightRear H
  have shots : shoot=fun t=>(direct t).image fun e=>mkEdge e.1 e.2 := funext (straightJets H)
  have allSites : P=fun _=>true := by funext p;simp [P]
  rw [rear,shots,allSites]
  simp

end CompetingChamberCoordinates

namespace P7QH2
open P7SH2 P7RH2

/-- A physical upward or rightward edge of the lower nested staircase is
the translate of an explicit edge in the earlier width-d initial V wall. -/
private theorem lowerRearPreimage (h d i : ℕ) (idx : i<d) (z : Point)
    (turn : z=(0,1) ∨ (0 < i ∧ z=(1,0))) :
    let mirror (p : Point) : Point := (p.1,2*(d:ℤ)-p.2)
    let back (n : ℕ) : Point := (1-(n:ℤ)/2,((n:ℤ)+1)/2)
    let walls := (Finset.range (2*d-1)).biUnion fun n =>
      let p:=back n; let q:=back (n+1)
      ({mkEdge p q,mkEdge (mirror p) (mirror q)} : Finset Edge)
    let offset : Point := (2*((h:ℤ)-d),(h:ℤ)-d)
    let p : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
    ∃ a b, (a,b)∈walls ∧ (a+offset,b+offset)=mkEdge p (p+z) := by
  intro mirror back walls shift p
  let start : Point := (1-(i:ℤ),i)
  have lower : mkEdge start (start+z)∈walls := by
    rcases turn with rfl|⟨positive,rfl⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨2*i,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl ?_)⟩
      have a : back (2*i)=start := by apply Prod.ext <;> dsimp [back,start] <;> omega
      have b : back (2*i+1)=start+(0,1) := by apply Prod.ext <;> dsimp [back,start] <;> omega
      rw [a,b]
    · apply Finset.mem_biUnion.mpr
      refine ⟨2*i-1,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl ?_)⟩
      have a : back (2*i-1)=start+(1,0) := by apply Prod.ext <;> dsimp [back,start] <;> omega
      have b : back (2*i-1+1)=start := by apply Prod.ext <;> dsimp [back,start] <;> omega
      rw [a,b,mk_swap]
  have plus : start+shift=p := by
    apply Prod.ext <;> dsimp [p,start,shift] <;> omega
  have other : start+z+shift=p+z := by
    rw [←plus]; abel
  have ordered (v : Point) : mkEdge v (v+z)=(v,v+z) := by
    rcases turn with rfl|⟨_,rfl⟩ <;> rcases v with ⟨x,y⟩ <;> simp [mkEdge,ptLe]
  rw [ordered] at lower ⊢
  exact ⟨start,start+z,lower,Prod.ext plus other⟩

end P7QH2

namespace CompetingChamberCoordinates
open P7SH2

/-- The short masked wall and nozzle formulas produce the same cumulative and
directed snapshots as the explicit chamber at every ordinary or clipped aperture. -/
private theorem compactBoardAgreement (orientation : Bool) (width : ℕ) (aperture : ℤ) (clock : ℕ) :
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
  let old (o:Bool) (h:ℕ) (c:ℤ) t :=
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
  S orientation width aperture clock = old orientation width aperture clock := by
  let lip (o : Bool) (h i : ℕ) : Point :=
    if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
  let mirror (o : Bool) (h : ℕ) (p : Point) : Point :=
    if o then p.swap else (p.1,2*(h:ℤ)-p.2)
  let nozzles (o : Bool) (h t : ℕ) : Finset Edge :=
    if 3≤t ∧ t≤2*h ∧ t%2=o.toNat then
      let p:=lip o h (if o then t-1 else t-2)
      let q:=p+(if o then 1 else 0,if o then -1 else 1)
      {(p,q),(mirror o h p,mirror o h q)}
    else ∅
  let rear (o : Bool) (h : ℕ) : Finset Edge :=
    (Finset.range h).biUnion fun i =>
      let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
      {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
  let crown (o : Bool) (h : ℕ) : Finset Edge :=
    (Finset.range (2*h)).biUnion fun i =>
      let p:=lip o h i; let q:=lip o h (i+1)
      {mkEdge p q,mkEdge (mirror o h p) (mirror o h q)}
  let rail (o : Bool) (h : ℕ) :=
   let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
   lip
  let reflect (o : Bool) (h : ℕ) :=
   let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
   m
  let backEdges (o : Bool) (h : ℕ) :=
   let E:=mkEdge
   let b:ℤ:=o.toNat
   let B:=(Finset.range h).biUnion fun i=>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
    {E p (p+(1,b-1)),E p (p+(1-b,1))}
   B
  let roofEdges (o : Bool) (h : ℕ) :=
   let E:=mkEdge
   let m:=reflect o h
   let lip:=rail o h
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
   let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
   U
  let inlet (o : Bool) (h j : ℕ) :=
   let b:ℤ:=o.toNat
   let m:=reflect o h
   let lip:=rail o h
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let p:=lip (j+o.toNat-2)
   let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
   J
  let evolve (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  have railEq (o : Bool) (h : ℕ) : rail o h=lip o h := by
    funext i
    cases o <;> simp [rail,lip]

  have reflectEq (o : Bool) (h : ℕ) : reflect o h=mirror o h := by
    funext p
    cases o <;> simp [reflect,mirror]

  have backEq (o : Bool) (h : ℕ) : backEdges o h=rear o h := by
    cases o <;> simp [backEdges,rear]

  have roofEq (o : Bool) (h : ℕ) : roofEdges o h=crown o h := by
    simp [roofEdges,railEq,reflectEq,crown]

  have inletEq (o : Bool) (h j : ℕ) : inlet o h j=nozzles o h j := by
    cases o with
    | false => simp [inlet,railEq,reflectEq,nozzles]
    | true =>
      have idx : j+1-2=j-1 := by omega
      simp [inlet,railEq,reflectEq,nozzles,idx]
  let P (p : Point) := decide (aperture=0 ∨ p.1+p.2<aperture)
  let W (p : Point) := aperture=0 || decide (p.1+p.2<aperture)
  have mask : W=P := by
    funext p
    by_cases zero : aperture=0 <;> simp [P,W,zero]
  change evolve (backEdges orientation width ∪ roofEdges orientation width) ∅
      (fun n=>((inlet orientation width n).filter fun e=>W e.1).image fun e=>mkEdge e.1 e.2) W clock
    = evolve (rear orientation width ∪ crown orientation width) ∅
      (fun n=>((nozzles orientation width n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P clock
  rw [backEq,roofEq,funext (inletEq orientation width),mask]

end CompetingChamberCoordinates

namespace P7QH2
open P7SH2 P7RH2

private theorem zigzagLinks (h d : ℕ) (S : Finset Edge) :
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

end P7QH2

namespace P7QH2
open P7SH2

/-- Consecutive staircase sites, the two eligible widths, and the explicit
terminal observation clocks are equivalent ways to index the three snapshots. -/
private theorem unpackFixedSnapshots (S : Bool → ℕ → ℤ → ℕ → Finset Edge × Finset Edge) :
  let Q o h c := (S o h c (2*h-if o || c=0 then 0 else 4)).2=∅
  let fixed (h:ℕ) := let w:=h-2; let a:ℤ:=2*w+2
    (2≤h→Q true h 0) ∧ (4≤h→∀e∈({0,a,a+2}:Finset ℤ), Q true w e) ∧
    (8≤h→∀e∈({-1,1,2}:Finset ℤ), Q false h (h+e))
  let stopped (h:ℕ) := let w:=h-2
    (2≤h → (S true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ e∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (S true w e (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (S false h ((h:ℤ)+e) (2*h-4)).2=∅)
  (∀ k:ℕ,(∀j<k,let h:=2^j;fixed h∧(2≤h→Q false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
     let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
     ∀i:ℕ,i<2*d-1→mkEdge (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→
     (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀p u:Point,p.1<p.2→
       p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(S true h c (2*h)).2)→fixed (2^k)) →
  ∀ k:ℕ,(∀j<k,let h:=2^j;stopped h ∧ (2≤h→(S false h 0 (2*h)).2=∅) ∧
      ∀ l<j, let d:ℕ:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
        let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
        mkEdge p (p+z)∈(S false h 0 (2*(h-d)+2)).1) →
    (∀ i≤k, ∀ h:ℕ,4≤h →(h=2^i ∨ h+2=2^i) →∀ c:ℤ,(c=0 ∨ (h:ℤ)+7<3*(c-h)) →
       ∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉(S true h c (2*h)).2) →stopped (2^k) := by
  intro Q fixed stopped compact k old wing
  have convert (h : ℕ) : fixed h ↔ stopped h := by
    have clock (large : 8≤h) (e : ℤ) (allowed : e∈({-1,1,2}:Finset ℤ)) :
        Q false h ((h:ℤ)+e) ↔ (S false h ((h:ℤ)+e) (2*h-4)).2=∅ := by
      have nz : (h:ℤ)+e≠0 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at allowed
        rcases allowed with rfl|rfl|rfl <;> omega
      simp [Q,nz]
    have horiz (w : ℕ) : 2*(w:ℤ)+2+2=2*(w:ℤ)+4 := by omega
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨by simpa [Q] using a,by simpa [Q,horiz] using b,
        fun large e allowed => (clock large e allowed).mp (c large e allowed)⟩
    · rintro ⟨a,b,c⟩
      exact ⟨by simpa [Q] using a,by simpa [Q,horiz] using b,
        fun large e allowed => (clock large e allowed).mpr (c large e allowed)⟩
  apply (convert _).mp
  apply compact k
  · intro j lt
    obtain ⟨crops,ordinary,links⟩ := old j lt
    refine ⟨(convert _).mpr crops,by simpa [Q] using ordinary,?_⟩
    intro l below
    dsimp only
    intro wide
    exact (zigzagLinks (2^j) (2^l) _).mpr (links l below wide)
  · intro i le h allowed four
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    apply wing i le h four
    omega

end P7QH2

namespace P7QH2
open P7SH2

private def H1_x : Prop :=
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

private def H2_x : Prop :=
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

private def H3_x : Prop :=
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

private def H4_x : Prop :=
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

private theorem main_x : H1_x → H2_x → H3_x → H4_x → P7RH2.H2_x := by
  intro joint diamond straight cages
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
  
  let B (o:Bool) (h:ℕ) (c:ℤ) t :=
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
  
  let E:=mkEdge
  let K(o:Bool)(h:ℕ)(P:Point→Bool)t:=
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
  let S o h c:=K o h (fun p=>c=0 || cap c p)
  have coincide : S=B := by
    funext o h c t
    exact CompetingChamberCoordinates.compactBoardAgreement o h c t
  have full (o : Bool) (h t : ℕ) : K o h (fun _=>true) t=B o h 0 t := by
    have mask : (fun p : Point=>((0:ℤ)=0 || cap 0 p))=fun _=>true := by
      funext p
      simp
    rw [←coincide]
    change K o h (fun _=>true) t=K o h (fun p=>((0:ℤ)=0 || cap 0 p)) t
    rw [mask]
  have converted := unpackFixedSnapshots S (cages joint.2)
  rw [coincide] at converted
  apply assembleChamberObservations B room pulse _ _ _ diamond straight converted
  · exact CompetingChamberCoordinates.straightAgreement
  · intro h d i bound z turn
    obtain ⟨a,b,mem,moved⟩ := lowerRearPreimage h d i bound z turn
    exact ⟨a,b,Finset.mem_union_left _ mem,moved⟩
  · dsimp only
    intro k early
    obtain ⟨shell,west⟩ := joint.1 k (by
      intro j small
      try dsimp only
      intro size o
      change (K o (2^j) (fun _=>true) (2*2^j)).2=∅
      rw [full]
      exact early j small size o)
    refine ⟨shell,?_⟩
    intro wide p u live low
    have obs := (congrArg (fun z : Finset Edge × Finset Edge => (p,u)∈z.2)
      (full false (2*2^k) (2*2^k+2))).mpr live
    have pair := west wide p u obs low
    exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩
end P7QH2



private abbrev p7_E (u v : P7SH2.Point) : P7SH2.Edge := if toLex u ≤ toLex v then (u, v) else (v, u)
private abbrev p7_D (e : P7SH2.Edge) : Bool := e.1.1 != e.2.1 && e.1.2 != e.2.2
private abbrev p7_O (e : P7SH2.Edge) : P7SH2.Edge := p7_E (e.1.1, e.2.2) (e.2.1, e.1.2)
private abbrev p7_B (d : P7SH2.Point) : Finset P7SH2.Point := if d.1 = 0 then {(1, d.2), (-1, d.2)} else if d.2 = 0 then {(d.1, 1), (d.1, -1)} else {(d.1, 0), (0, d.2)}
private abbrev p7_V (S : Finset P7SH2.Edge) : Finset P7SH2.Point := S.biUnion fun e => {e.1, e.2}
private abbrev p7_N (S : Finset P7SH2.Edge) (v : P7SH2.Point) : Finset P7SH2.Point := S.biUnion fun (a, b) => if a = v then {b} else if b = v then {a} else ∅

private abbrev p7_U (s A : Finset P7SH2.Edge) : Finset P7SH2.Edge :=
  let k g e := ((!(P7SH2.isDiag e)) = true) ∨ P7SH2.oppDiag e ∉ g
  let f := A.filter fun e => e ∉ s ∧ k s e
  f.filter (k f)

private abbrev p7_U_tgt (s A : Finset P7SH2.Edge) : Finset P7SH2.Edge :=
  let ok g e := P7SH2.isDiag e = false ∨ P7SH2.oppDiag e ∉ g
  let f := A.filter fun e => e ∉ s ∧ ok s e
  f.filter (ok f)

private abbrev p7_U_neg (s A : Finset P7SH2.Edge) : Finset P7SH2.Edge :=
  let f := A.filter fun e => e ∉ s ∧ ¬(P7SH2.isDiag e = true ∧ P7SH2.oppDiag e ∈ s)
  f.filter fun e => ¬(P7SH2.isDiag e = true ∧ P7SH2.oppDiag e ∈ f)

private lemma p7_hE : p7_E = P7SH2.mkEdge := by
  funext u v; dsimp [p7_E, P7SH2.mkEdge, P7SH2.ptLe]
  have hlex : toLex u ≤ toLex v ↔ (decide (u.1 < v.1) || u.1 == v.1 && decide (u.2 ≤ v.2)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact Prod.Lex.toLex_le_toLex
  by_cases h : toLex u ≤ toLex v
  · simp [h, hlex.mp h]
  · simp [h, mt hlex.mpr h]
private lemma p7_hD : p7_D = P7SH2.isDiag := rfl
private lemma p7_hO : p7_O = P7SH2.oppDiag := by funext e; dsimp [p7_O, P7SH2.oppDiag]; rw [p7_hE]
private lemma p7_hB : p7_B = fun d => (P7SH2.branchDirs d).toFinset := by
  funext ⟨x, y⟩
  by_cases hx : x = 0
  · subst hx; simp [p7_B, P7SH2.branchDirs]
  · by_cases hy : y = 0
    · subst hy; simp [p7_B, P7SH2.branchDirs, hx]
    · simp [p7_B, P7SH2.branchDirs, hx, hy]
private lemma p7_hV : p7_V = P7SH2.vertices := rfl
private lemma p7_hN : p7_N = P7SH2.neighbors := by
  funext S v; ext w
  simp only [p7_N, P7SH2.neighbors, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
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
  have hd : ∀ x, ((!(P7SH2.isDiag x)) = true) ↔ P7SH2.isDiag x = false := by intro x; cases P7SH2.isDiag x <;> simp
  simp only [p7_U, p7_U_tgt, Finset.mem_filter, hd]

private lemma p7_hU_neg : p7_U = p7_U_neg := by
  funext s A; ext e
  have hd : ∀ x (g : Finset P7SH2.Edge), ((!(P7SH2.isDiag x)) = true ∨ P7SH2.oppDiag x ∉ g) ↔ ¬(P7SH2.isDiag x = true ∧ P7SH2.oppDiag x ∈ g) := by
    intro x g; cases P7SH2.isDiag x <;> simp
  have hf : A.filter (fun x => x ∉ s ∧ ((!(P7SH2.isDiag x)) = true ∨ P7SH2.oppDiag x ∉ s)) =
            A.filter (fun x => x ∉ s ∧ ¬(P7SH2.isDiag x = true ∧ P7SH2.oppDiag x ∈ s)) := by
    apply Finset.filter_congr; intro x _; simp only [hd]
  dsimp only [p7_U, p7_U_neg]; rw [hf]; simp only [Finset.mem_filter]; cases P7SH2.isDiag e <;> simp

private abbrev p7_M_src (n : ℕ) : Finset P7SH2.Edge :=
  Nat.rec ∅ (fun m s => match m with
    | 0 => ({(1,0),(-1,0),(0,1),(0,-1)} : Finset P7SH2.Point).image (P7SH2.mkEdge (0,0))
    | _+1 => s ∪ p7_U s ((P7SH2.vertices s).biUnion fun v => let n := P7SH2.neighbors s v;
        if n.card = 1 then n.biUnion fun u => (P7SH2.branchDirs (v - u)).toFinset.image fun d => P7SH2.mkEdge v (v + d) else ∅)) n

private lemma p7_hM : p7_M_src = P7SH2.structureAt := by
  funext n; induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => dsimp [p7_M_src, P7SH2.structureAt, P7SH2.initialCross]; ext e; simp
    | succ r =>
      show p7_M_src (r + 1) ∪ p7_U (p7_M_src (r + 1)) (P7SH2.rawCandidates (p7_M_src (r + 1))) = P7SH2.step (P7SH2.structureAt (r + 1))
      rw [ih, p7_hU_neg]; rfl

private abbrev p7_Y_src (w s : Finset P7SH2.Edge) (j : ℕ → Finset P7SH2.Edge) (Q : P7SH2.Point → Bool) (t : ℕ) : Finset P7SH2.Edge × Finset P7SH2.Edge :=
  Nat.rec (w, s) (fun n z =>
    let a := p7_U z.1 (z.2.biUnion (fun e => (P7SH2.branchDirs (e.1 - e.2)).toFinset.image fun d => P7SH2.mkEdge e.1 (e.1 + d)) ∪ j (n + 1))
    let v := (P7SH2.vertices a \ P7SH2.vertices z.1).filter fun p => Q p ∧ (P7SH2.neighbors a p).card = 1
    (z.1 ∪ a, v.biUnion fun p => (P7SH2.neighbors a p).image (p, ·))) t

private abbrev p7_Y_tgt (w s : Finset P7SH2.Edge) (j : ℕ → Finset P7SH2.Edge) (Q : P7SH2.Point → Bool) (t : ℕ) : Finset P7SH2.Edge × Finset P7SH2.Edge :=
  Nat.rec (w, s) (fun n z =>
    let a := p7_U_tgt z.1 (z.2.biUnion (fun e => (P7SH2.branchDirs (e.1 - e.2)).toFinset.image fun d => P7SH2.mkEdge e.1 (e.1 + d)) ∪ j (n + 1))
    let v := (P7SH2.vertices a \ P7SH2.vertices z.1).filter fun p => Q p ∧ (P7SH2.neighbors a p).card = 1
    (z.1 ∪ a, v.biUnion fun p => (P7SH2.neighbors a p).image fun u => (p, u))) t

private lemma p7_hY : p7_Y_src = p7_Y_tgt := by
  funext w s j Q t; dsimp only [p7_Y_src, p7_Y_tgt]; rw [p7_hU]

private abbrev p7_R_src (o : Bool) (h : ℕ) (Q : P7SH2.Point → Bool) (t : ℕ) : Finset P7SH2.Edge × Finset P7SH2.Edge :=
  let b : ℤ := o.toNat; let m (p : P7SH2.Point) := if o then p.swap else (p.1, 2 * h - p.2)
  let q (i : ℤ) : P7SH2.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2)
  Nat.rec ((Finset.range h).biUnion (fun i => let p : P7SH2.Point := if o then ((i : ℤ), h - 1 - i) else (0, 2 * i + 1); {P7SH2.mkEdge p (p + (1, b - 1)), P7SH2.mkEdge p (p + (1 - b, 1))}) ∪
           (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {P7SH2.mkEdge p w, P7SH2.mkEdge (m p) (m w)}, ∅)
    (fun n z =>
      let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b)
      let c u v := if Q u then {P7SH2.mkEdge u v} else ∅
      let a := p7_U z.1 (z.2.biUnion (fun e => (P7SH2.branchDirs (e.1 - e.2)).toFinset.image fun v => P7SH2.mkEdge e.1 (e.1 + v)) ∪
               if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then c p g ∪ c (m p) (m g) else ∅)
      let v := (P7SH2.vertices a \ P7SH2.vertices z.1).filter fun p => Q p ∧ (P7SH2.neighbors a p).card = 1
      (z.1 ∪ a, v.biUnion fun p => (P7SH2.neighbors a p).image (p, ·))) t

private abbrev p7_R_tgt (o : Bool) (h : ℕ) (Q : P7SH2.Point → Bool) (t : ℕ) : Finset P7SH2.Edge × Finset P7SH2.Edge :=
  let b : ℤ := o.toNat; let m (p : P7SH2.Point) := if o then p.swap else (p.1, 2 * h - p.2)
  let lip (i : ℕ) : P7SH2.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else (i + 1, (i : ℤ) / 2)
  let pair (p q : P7SH2.Point) : Finset P7SH2.Edge := {(p, q), (m p, m q)}
  let und (s : Finset P7SH2.Edge) := s.image fun z => P7SH2.mkEdge z.1 z.2
  let U0 := (Finset.range (2 * h)).biUnion fun i => und (pair (lip i) (lip (i + 1)))
  let B0 := (Finset.range h).biUnion fun i => let p : P7SH2.Point := if o then (i, (h : ℤ) - 1 - i) else (0, 2 * i + 1); {P7SH2.mkEdge p (p + (1, b - 1)), P7SH2.mkEdge p (p + (1 - b, 1))}
  Nat.rec (motive := fun _ => Finset P7SH2.Edge × Finset P7SH2.Edge) (B0 ∪ U0, ∅) (fun n z =>
    let j := n + 1; let p := lip (j + o.toNat - 2)
    let J := if 3 ≤ j ∧ j ≤ 2 * h ∧ j % 2 = o.toNat then pair p (p + (b, 1 - 2 * b)) else ∅
    let a := p7_U_tgt z.1 (z.2.biUnion (fun e => (P7SH2.branchDirs (e.1 - e.2)).toFinset.image fun v => P7SH2.mkEdge e.1 (e.1 + v)) ∪ und (J.filter fun e => Q e.1))
    let N0 := P7SH2.neighbors a
    let v := (P7SH2.vertices a \ P7SH2.vertices z.1).filter fun p => Q p ∧ (N0 p).card = 1
    (z.1 ∪ a, v.biUnion fun p => (N0 p).image fun u => (p, u))) t

private lemma p7_hR : p7_R_src = p7_R_tgt := by
  funext o h Q t
  dsimp only [p7_R_src, p7_R_tgt]
  rw [p7_hU]
  let b : ℤ := o.toNat; let m (p : P7SH2.Point) := if o then p.swap else (p.1, 2 * h - p.2)
  let q (i : ℤ) : P7SH2.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2)
  let lip (i : ℕ) : P7SH2.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else (i + 1, (i : ℤ) / 2)
  have hw : (Finset.range (2 * h)).biUnion (fun i => let p := q i; let w := q (i + 1); ({P7SH2.mkEdge p w, P7SH2.mkEdge (m p) (m w)} : Finset P7SH2.Edge)) =
            (Finset.range (2 * h)).biUnion (fun i => ({(lip i, lip (i + 1)), (m (lip i), m (lip (i + 1)))} : Finset P7SH2.Edge).image fun z => P7SH2.mkEdge z.1 z.2) := by
    apply Finset.biUnion_congr rfl; intro i _
    have h1 : q i = lip i := rfl
    have h2 : q ((i : ℤ) + 1) = lip (i + 1) := by dsimp [q, lip]
    simp [h1, h2]
  have hj : ∀ n : ℕ,
      (if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then
        let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b)
        (if Q p then {P7SH2.mkEdge p g} else (∅ : Finset P7SH2.Edge)) ∪ (if Q (m p) then {P7SH2.mkEdge (m p) (m g)} else ∅)
       else ∅) =
      (((if 3 ≤ n + 1 ∧ n + 1 ≤ 2 * h ∧ (n + 1) % 2 = o.toNat then
        let p := lip (n + 1 + o.toNat - 2)
        ({(p, p + (b, 1 - 2 * b)), (m p, m (p + (b, 1 - 2 * b)))} : Finset P7SH2.Edge) else ∅).filter fun e => Q e.1).image fun z => P7SH2.mkEdge z.1 z.2) := by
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

private abbrev p7_R2_s (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) : Finset P7SH2.Edge :=
  let Q (p : P7SH2.Point) := decide (c = 0 ∨ p.1 + p.2 < c)
  let m (p : P7SH2.Point) := if o then p.swap else (p.1, 2 * (h : ℤ) - p.2)
  let q (i : ℕ) : P7SH2.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else ((i : ℤ) + 1, (i : ℤ) / 2)
  let Z := (Finset.range h).biUnion fun i => let p : P7SH2.Point := if o then (i, (h : ℤ) - 1 - i) else (0, 2 * (i : ℤ) + 1); {P7SH2.mkEdge p (p + (1, if o then 0 else -1)), P7SH2.mkEdge p (p + (if o then 0 else 1, 1))}
  let J t := if 3 ≤ t ∧ t ≤ 2 * h ∧ t % 2 = o.toNat then let p := q (if o then t - 1 else t - 2); let g := p + (if o then 1 else 0, if o then -1 else 1); (if Q p then {P7SH2.mkEdge p g} else ∅) ∪ (if Q (m p) then {P7SH2.mkEdge (m p) (m g)} else ∅) else ∅
  (p7_Y_tgt (Z ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {P7SH2.mkEdge p w, P7SH2.mkEdge (m p) (m w)}) ∅ J Q t).2

private abbrev p7_R2_t (o : Bool) (h : ℕ) (c : ℤ) (t : ℕ) : Finset P7SH2.Edge :=
  let Q (p : P7SH2.Point) := decide (c = 0 ∨ p.1 + p.2 < c)
  let m (p : P7SH2.Point) := if o then p.swap else (p.1, 2 * (h : ℤ) - p.2)
  let q (i : ℕ) : P7SH2.Point := if o then (i, h + ((i : ℤ) + 1) / 2) else ((i : ℤ) + 1, (i : ℤ) / 2)
  let Z := (Finset.range h).biUnion fun i => let p : P7SH2.Point := if o then (i, (h : ℤ) - 1 - i) else (0, 2 * (i : ℤ) + 1); {P7SH2.mkEdge p (p + (1, if o then 0 else -1)), P7SH2.mkEdge p (p + (if o then 0 else 1, 1))}
  let J t : Finset P7SH2.Edge := if 3 ≤ t ∧ t ≤ 2 * h ∧ t % 2 = o.toNat then let p := q (if o then t - 1 else t - 2); let g := p + (if o then 1 else 0, if o then -1 else 1); {(p, g), (m p, m g)} else ∅
  (p7_Y_tgt (Z ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {P7SH2.mkEdge p w, P7SH2.mkEdge (m p) (m w)}) ∅ (fun t => ((J t).filter fun z => Q z.1).image fun z => P7SH2.mkEdge z.1 z.2) Q t).2

private lemma p7_hJ_pair (Q : P7SH2.Point → Bool) (c : Prop) [Decidable c] (p g mp mg : P7SH2.Point) :
    (if c then (if Q p then {P7SH2.mkEdge p g} else (∅ : Finset P7SH2.Edge)) ∪ (if Q mp then {P7SH2.mkEdge mp mg} else ∅) else ∅) =
    (((if c then ({(p, g), (mp, mg)} : Finset P7SH2.Edge) else ∅).filter fun z => Q z.1).image fun z => P7SH2.mkEdge z.1 z.2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    by_cases h1 : Q p = true <;> by_cases h2 : Q mp = true <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
  · simp only [hc, ↓reduceIte, Finset.filter_empty, Finset.image_empty]

private lemma p7_hR2 : p7_R2_s = p7_R2_t := by
  funext o h c t; dsimp only [p7_R2_s, p7_R2_t]
  have h0 : ∀ (Q : P7SH2.Point → Bool) (w s : Finset P7SH2.Edge) (j1 j2 : ℕ → Finset P7SH2.Edge),
      j1 = j2 → (p7_Y_tgt w s j1 Q t).2 = (p7_Y_tgt w s j2 Q t).2 := fun _ _ _ _ _ e => by rw [e]
  exact h0 _ _ _ _ _ (by funext u; exact p7_hJ_pair (fun p => decide (c = 0 ∨ p.1 + p.2 < c)) (3 ≤ u ∧ u ≤ 2 * h ∧ u % 2 = o.toNat) _ _ _ _)

private def p7_P2_r (R : Bool → ℕ → ℤ → ℕ → Finset P7SH2.Edge) : Prop :=
  let C (d : ℤ) (t : ℕ) := (p7_Y_tgt (({-1, 1} : Finset ℤ).biUnion fun i => {P7SH2.mkEdge (-3, i) (-2, 2 * i), P7SH2.mkEdge (-3, i) (-2, 0), P7SH2.mkEdge (-2, 2 * i) (-1, i)})
    {((0, -1), (-1, -1)), ((0, 1), (-1, 1))} (fun _ => ∅)
    (fun (x, y) => decide (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset P7SH2.Point))) t).2
  ∀ k : ℕ, let L : ℕ := 2 ^ k; let b : ℤ := L; 4 ≤ L →
  (∀ j < k, let h : ℕ := 2 ^ j; let w := h - 2; (2 ≤ h → R false h 0 (2 * h) = ∅) ∧ (8 ≤ h → R false h (h + 2) (2 * h - 4) = ∅) ∧ (4 ≤ h → ∀ c ∈ ({0, 2 * (w : ℤ) + 2, 2 * (w : ℤ) + 4} : Finset ℤ), R true w c (2 * w) = ∅)) →
  (∀ h : ℕ, 4 ≤ h → (h = L ∨ h + 2 = L) → ∀ c : ℤ, c = 0 ∨ (h : ℤ) + 7 < 3 * (c - h) → ∀ p u : P7SH2.Point, p.1 < p.2 → p.1 ≤ 2 * ((h : ℤ) + 1 - p.2) → (p, u) ∉ R true h c (2 * h)) ∧
  C b (2 * L - 4) = ∅ ∧ ∀ p u : P7SH2.Point, (p, u) ∈ C (16 * b + 20) (2 * L - 2) → p.1 = 2 * b - 2 ∨ |p.1 - (3 * b - 2)| = |p.2|

private lemma p7_hDec_pair (d : ℤ) (x y : ℤ) (inst1 inst2 : Decidable (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset P7SH2.Point))) :
    @decide _ inst1 = @decide _ inst2 := by
  rw [Subsingleton.elim inst1 inst2]

private lemma p7_hY_dec (w s : Finset P7SH2.Edge) (j : ℕ → Finset P7SH2.Edge) (Q1 Q2 : P7SH2.Point → Bool) (hQ : ∀ p, Q1 p = Q2 p) (t : ℕ) :
    p7_Y_tgt w s j Q1 t = p7_Y_tgt w s j Q2 t := by
  have : Q1 = Q2 := funext hQ; rw [this]

private lemma p7_hC_sub (d : ℤ) (t : ℕ)
    (Q1 Q2 : P7SH2.Point → Bool)
    (h1 : ∀ x y, Q1 (x, y) = true ↔ (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset P7SH2.Point)))
    (h2 : ∀ x y, Q2 (x, y) = true ↔ (-4 < x - |y| ∧ x + |y| < d - 2 ∧ (x, |y|) ∉ ({(-2, 0), (-1, 0), (-1, 1), (0, 1)} : Finset P7SH2.Point))) :
    p7_Y_tgt (({-1, 1} : Finset ℤ).biUnion fun i => {P7SH2.mkEdge (-3, i) (-2, 2 * i), P7SH2.mkEdge (-3, i) (-2, 0), P7SH2.mkEdge (-2, 2 * i) (-1, i)})
      {((0, -1), (-1, -1)), ((0, 1), (-1, 1))} (fun _ => ∅) Q1 t =
    p7_Y_tgt (({-1, 1} : Finset ℤ).biUnion fun i => {P7SH2.mkEdge (-3, i) (-2, 2 * i), P7SH2.mkEdge (-3, i) (-2, 0), P7SH2.mkEdge (-2, 2 * i) (-1, i)})
      {((0, -1), (-1, -1)), ((0, 1), (-1, 1))} (fun _ => ∅) Q2 t :=
  p7_hY_dec _ _ _ Q1 Q2 (fun ⟨x, y⟩ => Bool.eq_iff_iff.mpr ((h1 x y).trans (h2 x y).symm)) t

private def p7_P1 (E : P7SH2.Point → P7SH2.Point → P7SH2.Edge) (D : P7SH2.Edge → Bool) (O : P7SH2.Edge → P7SH2.Edge) (B : P7SH2.Point → Finset P7SH2.Point) (V : Finset P7SH2.Edge → Finset P7SH2.Point) (N : Finset P7SH2.Edge → P7SH2.Point → Finset P7SH2.Point) (U : Finset P7SH2.Edge → Finset P7SH2.Edge → Finset P7SH2.Edge) (M : ℕ → Finset P7SH2.Edge) (R : Bool → ℕ → (P7SH2.Point → Bool) → ℕ → Finset P7SH2.Edge × Finset P7SH2.Edge) : Prop :=
  let P := P7SH2.Point; let G := P7SH2.Edge; let F : Type → Type := Finset; let W(c:ℤ)(p:P):=decide (p.1+p.2<c);(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1;(∀ j<k,let h:=2^j;2≤h→∀ o,(R o h (fun _=>true) (2*h)).2=∅)→(∀ p,p∉V (M (n-1))→(N (M n) p).card=1→|p.1|=n∨|p.2|=n)∧(2≤k→∀ p u,(p,u)∈(R false (2*d) (fun _=>true) (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))∧(∀(k T:ℕ)(c:ℤ),let d:ℕ:=2^k;8≤d→5<c→c<2*d→c+2≤T→(∀ n∈[T-1,T],∀ a i j,i&&&j=0→let h:ℕ:=2^a;let u:=2*h*i;let x:=2*h*j;let r:=u+x+h;2≤h→ r+h≤2*d→(3≤r→2*r-2<n→(R false h (fun p=>decide (x+h<u+p.2∧p.1+p.2<c-3*u-x-h+3)) (n-(2*r-2))).2=∅)∧(2*r+2<n→(R true h (W (c-3*u-3*x-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (W c) T).2=∅)

private def p7_P2 (E : P7SH2.Point → P7SH2.Point → P7SH2.Edge) (D : P7SH2.Edge → Bool) (O : P7SH2.Edge → P7SH2.Edge) (B : P7SH2.Point → Finset P7SH2.Point) (V : Finset P7SH2.Edge → Finset P7SH2.Point) (N : Finset P7SH2.Edge → P7SH2.Point → Finset P7SH2.Point) (U : Finset P7SH2.Edge → Finset P7SH2.Edge → Finset P7SH2.Edge) (Y : Finset P7SH2.Edge → Finset P7SH2.Edge → (ℕ → Finset P7SH2.Edge) → (P7SH2.Point → Bool) → ℕ → Finset P7SH2.Edge) : Prop :=
  let P := P7SH2.Point; let G := P7SH2.Edge; let F : Type → Type := Finset; let R(o:Bool)(h:ℕ)(c:ℤ):=let Q(p:P):=decide (c=0∨p.1+p.2<c);let m(p:P):=if o then p.swap else(p.1,2*(h:ℤ)-p.2);let q(i:ℕ):P:=if o then(i,h+((i:ℤ)+1)/2)else((i:ℤ)+1,(i:ℤ)/2);let Z:=(Finset.range h).biUnion fun i=>let p:P:=if o then(i,(h:ℤ)-1-i)else(0,2*(i:ℤ)+1);{E p (p+(1,if o then 0 else -1)),E p (p+(if o then 0 else 1,1))};let J t:=if 3≤t∧t≤2*h∧t%2=o.toNat then let p:=q (if o then t-1 else t-2);let g:=p+(if o then 1 else 0,if o then -1 else 1);(if Q p then{E p g}else ∅)∪(if Q (m p) then{E (m p) (m g)}else ∅)else ∅;Y (Z∪(Finset.range (2*h)).biUnion fun i=>let p:=q i;let w:=q (i+1);{E p w,E (m p) (m w)}) ∅ J Q;let C (d:ℤ):=Y (({-1,1}:F ℤ).biUnion fun i=>{E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)}) {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun(x,y)=>decide (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:F P)));∀ k:ℕ,let L:ℕ:=2^k;let b:ℤ:=L;4≤L→(∀ j<k,let h:ℕ:=2^j;let w:=h-2;(2≤h→R false h 0 (2*h)=∅)∧(8≤h→R false h (h+2) (2*h-4)=∅)∧(4≤h→∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:F ℤ),R true w c (2*w)=∅))→(∀ h:ℕ,4≤h→(h=L∨h+2=L)→∀ c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀ p u:P,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉R true h c (2*h))∧C b (2*L-4)=∅∧∀ p u:P,(p,u)∈C (16*b+20) (2*L-2)→p.1=2*b-2∨|p.1-(3*b-2)|=|p.2|

private def p7_P3 (E : P7SH2.Point → P7SH2.Point → P7SH2.Edge) (D : P7SH2.Edge → Bool) (O : P7SH2.Edge → P7SH2.Edge) (B : P7SH2.Point → Finset P7SH2.Point) (V : Finset P7SH2.Edge → Finset P7SH2.Point) (N : Finset P7SH2.Edge → P7SH2.Point → Finset P7SH2.Point) (U : Finset P7SH2.Edge → Finset P7SH2.Edge → Finset P7SH2.Edge) (M : ℕ → Finset P7SH2.Edge) (Y : Finset P7SH2.Edge → Finset P7SH2.Edge → (ℕ → Finset P7SH2.Edge) → (P7SH2.Point → Bool) → ℕ → Finset P7SH2.Edge × Finset P7SH2.Edge) : Prop :=
  let P := P7SH2.Point; let G := P7SH2.Edge; let F : Type → Type := Finset; let Z(h:ℕ)(v:Bool):=let m(p:P):P:=(p.1,2*(h:ℤ)-p.2);let q p w:F G:={E p w,E (m p) (m w)};let L n(f:ℕ→P):=(Finset.range n).biUnion fun i=>q (f i) (f (i+1));let W(i:ℕ):P:=(i+1,(i:ℤ)/2);let I(i:ℕ):P:=if v then(1-(i:ℤ)/2,((i:ℤ)+1)/2)else(1-(i:ℤ)%2,i);Y (L (if v then 2*h-1 else h) I∪L (2*h) W) ∅ (fun t=>if 4≤t∧t≤2*h∧t%2=0 then let p:=W (t-2);q p (p+(0,1))else ∅) (fun _=>true);let C (d:ℤ):=Y (({-1,1}:F ℤ).biUnion fun i=>{E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)}) {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun(x,y)=>decide (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:F P)));∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1;(∀ j<k,let w:=2^j;2≤w→∀ p q,(p,q)∈(Z w true 0).1→let a:P:=(2*(b-w),b-w);(p+a,q+a)∈(Z d false (2*(d-w)+2)).1)∧((8≤d→(∀ p u,(p,u)∈(Z (2*d) false (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1)))∧(∀ p,p∉V (M (n-1))→(N (M n) p).card=1→|p.1|=n∨|p.2|=n)∧(∀ p u,(p,u)∈(C (16*b+20) (2*d-2)).2→p.1=2*b-2∨p.1+p.2=3*b-2∨p.1-p.2=3*b-2)∧(C b (2*d-4)).2=∅∧(Z d true (2*d)).2=∅)→∀ v,(Z (2*d) v (4*d)).2=∅)

private def p7_P4 (E : P7SH2.Point → P7SH2.Point → P7SH2.Edge) (D : P7SH2.Edge → Bool) (O : P7SH2.Edge → P7SH2.Edge) (B : P7SH2.Point → Finset P7SH2.Point) (V : Finset P7SH2.Edge → Finset P7SH2.Point) (N : Finset P7SH2.Edge → P7SH2.Point → Finset P7SH2.Point) (R : Bool → ℕ → (P7SH2.Point → Bool) → ℕ → Finset P7SH2.Edge × Finset P7SH2.Edge) : Prop :=
  let P := P7SH2.Point; let G := P7SH2.Edge; let F : Type → Type := Finset; let W(c:ℤ)(p:P):=decide (p.1+p.2<c);let S o h c:=R o h (fun p=>c=0||W c p);let X o h c:=(S o h c (2*h-if o||c=0 then 0 else 4)).2=∅;let r(h:ℕ):=let w:=h-2;(2≤h→X true h 0)∧(4≤h→∀ e∈[0,2*(w:ℤ)+2,2*w+4],X true w e)∧(8≤h→∀ e∈[-1,1,2],X false h (h+e));(∀ k(T:ℕ)(c:ℤ),let d:ℕ:=2^k;8≤d→5<c→c<2*d→c+2≤T→(∀ n∈[T-1,T],∀ a i j,i&&&j=0→let h:ℕ:=2^a;let u:=2*h*i;let y:=2*h*j;let t:=u+y+h;2≤h→t+h≤2*d→(3≤t→2*t-2<n→(R false h (fun p=>decide (y+h<u+p.2∧p.1+p.2<c-3*u-y-h+3)) (n-(2*t-2))).2=∅)∧(2*t+2<n→(R true h (W (c-3*u-3*y-2*h-2)) (n-(2*t+2))).2=∅))→(R false d (W c) T).2=∅)→∀ k:ℕ,(∀ j<k,let h:=2^j;r h∧(2≤h→X false h 0)∧∀ l<j,let d:ℕ:=2^l;2≤d→let p(i:ℤ):P:=(2*h-2*d+1-i/2,h-d+(i+1)/2);∀ i,i<2*d-1→E (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→(∀ i≤k,∀ h∈[(2:ℕ)^i,2^i-2],4≤h→∀ c:ℤ,c=0∨h+7<3*(c-h)→∀ p u:P,p.1<p.2→p.1≤2*(h+1-p.2)→(p,u)∉(S true h c (2*h)).2)→ r (2^k)


private lemma p7_h1_iff :
    p7_P1 p7_E p7_D p7_O p7_B p7_V p7_N (fun s A => let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ s ∧ k s e; f.filter (k f))
      (Nat.rec ∅ fun m s => match m with | 0 => ({(1,0),(-1,0),(0,1),(0,-1)} : Finset P7SH2.Point).image (p7_E (0,0)) | _+1 => s ∪ (let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := ((p7_V s).biUnion fun v => let n := p7_N s v; if n.card = 1 then n.biUnion fun u => (p7_B (v - u)).image fun d => p7_E v (v + d) else ∅).filter fun e => e ∉ s ∧ k s e; f.filter (k f)))
      (fun o h Q t => let b : ℤ := o.toNat; let m (p : P7SH2.Point) := if o then p.swap else (p.1, 2 * h - p.2); let q (i : ℤ) : P7SH2.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2); Nat.rec ((Finset.range h).biUnion (fun i => let p : P7SH2.Point := if o then ((i : ℤ), h - 1 - i) else (0, 2 * i + 1); {p7_E p (p + (1, b - 1)), p7_E p (p + (1 - b, 1))}) ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {p7_E p w, p7_E (m p) (m w)}, ∅) (fun n z => let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b); let c u v := if Q u then {p7_E u v} else ∅; let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun v => p7_E e.1 (e.1 + v)) ∪ if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then c p g ∪ c (m p) (m g) else ∅; let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t) ↔
    p7_P1 P7SH2.mkEdge P7SH2.isDiag P7SH2.oppDiag (fun d => (P7SH2.branchDirs d).toFinset) P7SH2.vertices P7SH2.neighbors p7_U_tgt P7SH2.structureAt p7_R_tgt := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P1 P7SH2.mkEdge P7SH2.isDiag P7SH2.oppDiag (fun d => (P7SH2.branchDirs d).toFinset) P7SH2.vertices P7SH2.neighbors p7_U p7_M_src p7_R_src ↔ _
  rw [p7_hU, p7_hM, p7_hR]
private lemma p7_h2_iff :
    p7_P2 p7_E p7_D p7_O p7_B p7_V p7_N (fun s A => let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ s ∧ k s e; f.filter (k f))
      (fun w s j Q t => (Nat.rec (motive := fun _ => Finset P7SH2.Edge × Finset P7SH2.Edge) (w, s) (fun n z => let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun d => p7_E e.1 (e.1 + d)) ∪ j (n + 1); let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t).2) ↔
    p7_P2_r p7_R2_t := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P2 P7SH2.mkEdge P7SH2.isDiag P7SH2.oppDiag (fun d => (P7SH2.branchDirs d).toFinset) P7SH2.vertices P7SH2.neighbors p7_U (fun w s j Q t => (p7_Y_src w s j Q t).2) ↔ p7_P2_r p7_R2_t
  rw [p7_hU, p7_hY]
  change p7_P2_r p7_R2_s ↔ p7_P2_r p7_R2_t
  rw [p7_hR2]
private lemma p7_h3_iff :
    p7_P3 p7_E p7_D p7_O p7_B p7_V p7_N (fun s A => let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ s ∧ k s e; f.filter (k f))
      (Nat.rec ∅ fun m s => match m with | 0 => ({(1,0),(-1,0),(0,1),(0,-1)} : Finset P7SH2.Point).image (p7_E (0,0)) | _+1 => s ∪ (let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := ((p7_V s).biUnion fun v => let n := p7_N s v; if n.card = 1 then n.biUnion fun u => (p7_B (v - u)).image fun d => p7_E v (v + d) else ∅).filter fun e => e ∉ s ∧ k s e; f.filter (k f)))
      (fun w s j Q t => Nat.rec (w, s) (fun n z => let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun d => p7_E e.1 (e.1 + d)) ∪ j (n + 1); let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t) ↔
    p7_P3 P7SH2.mkEdge P7SH2.isDiag P7SH2.oppDiag (fun d => (P7SH2.branchDirs d).toFinset) P7SH2.vertices P7SH2.neighbors p7_U_tgt P7SH2.structureAt p7_Y_tgt := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P3 P7SH2.mkEdge P7SH2.isDiag P7SH2.oppDiag (fun d => (P7SH2.branchDirs d).toFinset) P7SH2.vertices P7SH2.neighbors p7_U p7_M_src p7_Y_src ↔ _
  rw [p7_hU, p7_hM, p7_hY]
private lemma p7_h4_iff :
    p7_P4 p7_E p7_D p7_O p7_B p7_V p7_N (fun o h Q t => let b : ℤ := o.toNat; let m (p : P7SH2.Point) := if o then p.swap else (p.1, 2 * h - p.2); let q (i : ℤ) : P7SH2.Point := if o then (i, h + (i + 1) / 2) else (i + 1, i / 2); Nat.rec ((Finset.range h).biUnion (fun i => let p : P7SH2.Point := if o then ((i : ℤ), h - 1 - i) else (0, 2 * i + 1); {p7_E p (p + (1, b - 1)), p7_E p (p + (1 - b, 1))}) ∪ (Finset.range (2 * h)).biUnion fun i => let p := q i; let w := q (i + 1); {p7_E p w, p7_E (m p) (m w)}, ∅) (fun n z => let p := q (n + o.toNat - 1); let g := p + (b, 1 - 2 * b); let c u v := if Q u then {p7_E u v} else ∅; let A := z.2.biUnion (fun e => (p7_B (e.1 - e.2)).image fun v => p7_E e.1 (e.1 + v)) ∪ if 2 ≤ n ∧ n < 2 * h ∧ (n + 1) % 2 = o.toNat then c p g ∪ c (m p) (m g) else ∅; let k g e := ((!p7_D e) = true) ∨ p7_O e ∉ g; let f := A.filter fun e => e ∉ z.1 ∧ k z.1 e; let a := f.filter (k f); let v := (p7_V a \ p7_V z.1).filter fun p => Q p ∧ (p7_N a p).card = 1; (z.1 ∪ a, v.biUnion fun p => (p7_N a p).image (p, ·))) t) ↔
    (p7_P4 P7SH2.mkEdge P7SH2.isDiag P7SH2.oppDiag (fun d => (P7SH2.branchDirs d).toFinset) P7SH2.vertices P7SH2.neighbors p7_R_tgt) := by
  rw [p7_hE, p7_hD, p7_hO, p7_hB, p7_hV, p7_hN]
  change p7_P4 P7SH2.mkEdge P7SH2.isDiag P7SH2.oppDiag (fun d => (P7SH2.branchDirs d).toFinset) P7SH2.vertices P7SH2.neighbors p7_R_src ↔ _
  rw [p7_hR]

private lemma h1_bridge (h : H1) : P7QH2.H1_x := p7_h1_iff.mp h
private lemma h2_bridge (h : H2) : P7QH2.H2_x := p7_h2_iff.mp h
private lemma h3_bridge (h : H3) : P7QH2.H3_x := p7_h3_iff.mp h
private lemma h4_bridge (h : H4) : P7QH2.H4_x := by
  have h0 := p7_h4_iff.mp h
  dsimp only [p7_P4, P7QH2.H4_x] at h0 ⊢
  have hL1 : ∀ (x a b c : ℤ), (x ∈ ([a, b, c] : List ℤ)) ↔ (x ∈ ({a, b, c} : Finset ℤ)) := fun _ _ _ _ => by simp
  simp only [hL1] at h0
  exact h0

private lemma target_bridge (h : P7RH2.H2_x) : OMA.R_oeis_a194696_R1.H2 := by
  dsimp only [OMA.R_oeis_a194696_R1.H2]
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
  have hle : le = P7SH2.ptLe := rfl
  have hE : E = P7SH2.mkEdge := by funext u v; dsimp [E, P7SH2.mkEdge]; rw [hle]
  have hD : D = P7SH2.isDiag := rfl
  have hO : O = P7SH2.oppDiag := by funext e; dsimp [O, P7SH2.oppDiag]; rw [hE]
  have hB : B = P7SH2.branchDirs := rfl
  have hV : V = P7SH2.vertices := rfl
  have hN : N = P7SH2.neighbors := rfl
  have hR : R = P7SH2.rawCandidates := by funext S; dsimp [R, P7SH2.rawCandidates]; rw [hV, hN, hB, hE]
  have hF : F = P7SH2.freeCandidates := by funext S; dsimp [F, P7SH2.freeCandidates]; rw [hR, hD, hO]
  have hst : ∀ n, st n = P7SH2.structureAt n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => dsimp [st, P7SH2.structureAt, P7SH2.initialCross]; rw [hE]
      | succ r =>
        show st (r + 1) ∪ (F (st (r + 1))).filter (fun e => ¬(D e = true ∧ O e ∈ F (st (r + 1)))) = P7SH2.step (P7SH2.structureAt (r + 1))
        rw [hF, hD, hO, ih]
        rfl
  change ∀ w : ℤ × ℤ, (|w.1| < ((2 ^ k : ℕ) : ℤ) ∧ |w.2| < ((2 ^ k : ℕ) : ℤ) ∧ |w.1| + |w.2| < ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) / 2) →
      w ∉ V (st (2 ^ k - 1)) → ∀ u : ℤ × ℤ,
      E w u ∈ R (st (2 ^ k - 1)) →
      ¬(D (E w u) = true ∧ O (E w u) ∈ st (2 ^ k - 1)) →
      (∃ v : ℤ × ℤ, v ≠ u ∧ E w v ∈ R (st (2 ^ k - 1))) →
      ∃ t : ℤ × ℤ, t ≠ u ∧ E w t ∈ R (st (2 ^ k - 1)) ∧
        ¬(D (E w t) = true ∧ O (E w t) ∈ st (2 ^ k - 1))
  rw [hst (2 ^ k - 1), hV, hR, hD, hO, hE]
  exact h k hk

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a194696_R1.H2 :=
  fun a b c d => target_bridge (P7QH2.main_x (h1_bridge a) (h2_bridge b) (h3_bridge c) (h4_bridge d))

end OMA.R_oeis_a194696_R1_H2_R1
