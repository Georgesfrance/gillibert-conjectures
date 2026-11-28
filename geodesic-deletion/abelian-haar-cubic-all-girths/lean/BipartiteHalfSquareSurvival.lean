import BipartiteHalfSquareBasics
import GirthFiveGeodesicNeighbours
import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A removed right vertex is internal to a path with left endpoints;
its two path neighbours prevent it from joining two surviving left vertices
in a cubic graph. No choice of a favourable common neighbour is assumed. -/
theorem common_right_neighbour_of_surviving_left_vertices_survives
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A⊕B)) [DecidableRel G.Adj]
    (hdeg : ∀ b : B, G.degree (Sum.inr b)=3)
    {a a' x x' : A} (p : G.Walk (Sum.inl a) (Sum.inl a'))
    (hp : p.length=G.dist (Sum.inl a) (Sum.inl a'))
    (hxx : x≠x') (hx : Sum.inl x∉p.support) (hx' : Sum.inl x'∉p.support)
    (b : B) (hxb : G.Adj (Sum.inl x) (Sum.inr b))
    (hx'b : G.Adj (Sum.inl x') (Sum.inr b)) : Sum.inr b∉p.support := by
  classical
  intro hb
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  have hi0 : 0  <  i := by
    by_contra hn
    have he : i=0 := by omega
    rw [he,Walk.getVert_zero] at hi
    cases hi
  have hiL : i  <  p.length := by
    by_contra hn
    have he : i=p.length := by omega
    rw [he,Walk.getVert_length] at hi
    cases hi
  let l := p.getVert (i-1)
  let r := p.getVert (i+1)
  have hlmem : l∈p.support := p.getVert_mem_support (i-1)
  have hrmem : r∈p.support := p.getVert_mem_support (i+1)
  have hidx : i-1+1=i := by omega
  have hbl : G.Adj (Sum.inr b) l := by
    have hh := p.adj_getVert_succ (by omega : i-1 < p.length)
    rw [hidx,hi] at hh
    exact hh.symm
  have hbr : G.Adj (Sum.inr b) r := by
    have hh := p.adj_getVert_succ hiL
    rw [hi] at hh
    exact hh
  have hlr : l≠r := by
    intro he
    have hd := geodesic_dist_getVert p hp (i-1) (i+1) (by omega) (by omega)
    change G.dist l r=Nat.dist (i-1) (i+1) at hd
    rw [he,SimpleGraph.dist_self,Nat.dist_eq_sub_of_le (by omega : i-1 ≤ i+1)] at hd
    omega
  have hxxSum : (Sum.inl x : A⊕B)≠Sum.inl x' := fun he => hxx (Sum.inl.inj he)
  obtain ⟨t,ht,htx,htx',hall⟩ := even_third_neighbour_of_degree_three G (Sum.inr b)
    (Sum.inl x) (Sum.inl x') (hdeg b) hxb.symm hx'b.symm hxxSum
  have hlt : l=t := by
    rcases hall l hbl with he | he | he
    · exact (hx (he ▸ hlmem)).elim
    · exact (hx' (he ▸ hlmem)).elim
    · exact he
  have hrt : r=t := by
    rcases hall r hbr with he | he | he
    · exact (hx (he ▸ hrmem)).elim
    · exact (hx' (he ▸ hrmem)).elim
    · exact he
  exact hlr (hlt.trans hrt.symm)

theorem left_half_square_edge_lifts_outside_geodesic
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A⊕B)) [DecidableRel G.Adj]
    (hdeg : ∀ b : B, G.degree (Sum.inr b)=3)
    {a a' x x' : A} (p : G.Walk (Sum.inl a) (Sum.inl a'))
    (hp : p.length=G.dist (Sum.inl a) (Sum.inl a'))
    (hx : Sum.inl x∉p.support) (hx' : Sum.inl x'∉p.support)
    (hxx : (leftBipartiteHalfSquare G).Adj x x') :
    ∃ q : (G.induce {s | s∉p.support}).Walk ⟨Sum.inl x,hx⟩ ⟨Sum.inl x',hx'⟩,
      q.length=2 := by
  obtain ⟨hne,b,hxb,hx'b⟩ := hxx
  have hb := common_right_neighbour_of_surviving_left_vertices_survives G hdeg p hp hne hx hx' b hxb hx'b
  have h1 : (G.induce {s | s∉p.support}).Adj ⟨Sum.inl x,hx⟩ ⟨Sum.inr b,hb⟩ := hxb
  have h2 : (G.induce {s | s∉p.support}).Adj ⟨Sum.inr b,hb⟩ ⟨Sum.inl x',hx'⟩ := hx'b.symm
  exact ⟨h2.toWalk.cons h1,rfl⟩

theorem left_half_square_reachable_lifts_outside_geodesic
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A⊕B)) [DecidableRel G.Adj]
    (hdeg : ∀ b : B, G.degree (Sum.inr b)=3)
    {a a' x x' : A} (p : G.Walk (Sum.inl a) (Sum.inl a'))
    (hp : p.length=G.dist (Sum.inl a) (Sum.inl a'))
    (hx : Sum.inl x∉p.support) (hx' : Sum.inl x'∉p.support)
    (hReach : ((leftBipartiteHalfSquare G).induce {z | Sum.inl z∉p.support}).Reachable
      ⟨x,hx⟩ ⟨x',hx'⟩) :
    (G.induce {s | s∉p.support}).Reachable ⟨Sum.inl x,hx⟩ ⟨Sum.inl x',hx'⟩ := by
  let lift : {z : A | Sum.inl z∉p.support} → {s : A⊕B | s∉p.support} :=
    fun z => ⟨Sum.inl z.val,z.property⟩
  have all : ∀ {z w : {z : A | Sum.inl z∉p.support}}
      (q : ((leftBipartiteHalfSquare G).induce {z | Sum.inl z∉p.support}).Walk z w),
      (G.induce {s | s∉p.support}).Reachable (lift z) (lift w) := by
    intro z w q
    induction q with
    | nil => exact ⟨Walk.nil⟩
    | @cons z t w hzt q ih =>
      obtain ⟨R,_⟩ := left_half_square_edge_lifts_outside_geodesic G hdeg p hp
        z.property t.property hzt
      exact (show (G.induce {s | s∉p.support}).Reachable (lift z) (lift t) from ⟨R⟩).trans ih
  obtain ⟨q⟩ := hReach
  exact all q

theorem surviving_right_vertex_attaches_to_surviving_left
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A⊕B)) [DecidableRel G.Adj]
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    (hdeg : ∀ b : B, 3 ≤ G.degree (Sum.inr b)) (hGirth : 5 ≤ G.girth)
    {u v : A⊕B} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (b : B) (hb : Sum.inr b∉p.support) :
    ∃ a : A, Sum.inl a∉p.support ∧ G.Adj (Sum.inr b) (Sum.inl a) := by
  obtain ⟨x,y,hbx,hby,hxy,hx,hy⟩ := two_surviving_neighbours_of_girth_ge_five p hp hGirth hb (hdeg b)
  cases x with
  | inl a => exact ⟨a,hx,hbx⟩
  | inr b' => exact (hBB b b' hbx).elim

#print axioms common_right_neighbour_of_surviving_left_vertices_survives
#print axioms left_half_square_edge_lifts_outside_geodesic
#print axioms left_half_square_reachable_lifts_outside_geodesic
#print axioms surviving_right_vertex_attaches_to_surviving_left
end GillibertGeodesicDeletion
