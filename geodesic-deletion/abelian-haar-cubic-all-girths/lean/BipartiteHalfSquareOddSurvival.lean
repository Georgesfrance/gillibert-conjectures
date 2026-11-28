import BipartiteHalfSquareSurvival

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The left half-square with pairs incident to one specified right
vertex excluded. This represents the possible lost route at an odd endpoint. -/
def leftHalfSquareAvoidRight {A B : Type*} (G : SimpleGraph (A ⊕ B)) (b0 : B) :
    SimpleGraph A where
  Adj x y := (leftBipartiteHalfSquare G).Adj x y ∧
    ¬ (G.Adj (Sum.inl x) (Sum.inr b0) ∧ G.Adj (Sum.inl y) (Sum.inr b0))
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm,fun hh => h.2 ⟨hh.2,hh.1⟩⟩⟩
  loopless := ⟨by intro x h; exact h.1.1 rfl⟩

/-- Every removed right vertex other than the initial odd endpoint is
internal, and cannot join two surviving left vertices in a cubic graph. -/
theorem common_right_neighbour_survives_odd_geodesic
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (hdeg : ∀ b : B, G.degree (Sum.inr b) = 3)
    {b0 : B} {a' x x' : A} (p : G.Walk (Sum.inr b0) (Sum.inl a'))
    (hp : p.length = G.dist (Sum.inr b0) (Sum.inl a'))
    (hxx : x ≠ x') (hx : Sum.inl x ∉ p.support) (hx' : Sum.inl x' ∉ p.support)
    (b : B) (hb0 : b ≠ b0)
    (hxb : G.Adj (Sum.inl x) (Sum.inr b))
    (hx'b : G.Adj (Sum.inl x') (Sum.inr b)) : Sum.inr b ∉ p.support := by
  classical
  intro hb
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  have hi0 : 0 < i := by
    by_contra hn
    have he : i = 0 := by omega
    rw [he,Walk.getVert_zero] at hi
    exact hb0 (Sum.inr.inj hi).symm
  have hiL : i < p.length := by
    by_contra hn
    have he : i = p.length := by omega
    rw [he,Walk.getVert_length] at hi
    cases hi
  let l := p.getVert (i-1)
  let r := p.getVert (i+1)
  have hlmem : l ∈ p.support := p.getVert_mem_support (i-1)
  have hrmem : r ∈ p.support := p.getVert_mem_support (i+1)
  have hidx : i-1+1 = i := by omega
  have hbl : G.Adj (Sum.inr b) l := by
    have hh := p.adj_getVert_succ (by omega : i-1 < p.length)
    rw [hidx,hi] at hh
    exact hh.symm
  have hbr : G.Adj (Sum.inr b) r := by
    have hh := p.adj_getVert_succ hiL
    rw [hi] at hh
    exact hh
  have hlr : l ≠ r := by
    intro he
    have hd := geodesic_dist_getVert p hp (i-1) (i+1) (by omega) (by omega)
    change G.dist l r = Nat.dist (i-1) (i+1) at hd
    rw [he,SimpleGraph.dist_self,Nat.dist_eq_sub_of_le (by omega : i-1 ≤ i+1)] at hd
    omega
  have hxxSum : (Sum.inl x : A ⊕ B) ≠ Sum.inl x' := fun he => hxx (Sum.inl.inj he)
  obtain ⟨t,_,_,_,hall⟩ := even_third_neighbour_of_degree_three G (Sum.inr b)
    (Sum.inl x) (Sum.inl x') (hdeg b) hxb.symm hx'b.symm hxxSum
  have hlt : l = t := by
    rcases hall l hbl with he | he | he
    · exact (hx (he ▸ hlmem)).elim
    · exact (hx' (he ▸ hlmem)).elim
    · exact he
  have hrt : r = t := by
    rcases hall r hbr with he | he | he
    · exact (hx (he ▸ hrmem)).elim
    · exact (hx' (he ▸ hrmem)).elim
    · exact he
  exact hlr (hlt.trans hrt.symm)

theorem avoiding_half_square_edge_lifts_outside_odd_geodesic
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (hdeg : ∀ b : B, G.degree (Sum.inr b) = 3)
    {b0 : B} {a' x x' : A} (p : G.Walk (Sum.inr b0) (Sum.inl a'))
    (hp : p.length = G.dist (Sum.inr b0) (Sum.inl a'))
    (hx : Sum.inl x ∉ p.support) (hx' : Sum.inl x' ∉ p.support)
    (hxx : (leftHalfSquareAvoidRight G b0).Adj x x') :
    ∃ q : (G.induce {s | s ∉ p.support}).Walk ⟨Sum.inl x,hx⟩ ⟨Sum.inl x',hx'⟩,
      q.length = 2 := by
  obtain ⟨hne,b,hxb,hx'b⟩ := hxx.1
  have hb0 : b ≠ b0 := by
    intro he
    apply hxx.2
    exact ⟨by simpa only [he] using hxb,by simpa only [he] using hx'b⟩
  have hb := common_right_neighbour_survives_odd_geodesic G hdeg p hp hne hx hx' b hb0 hxb hx'b
  have h1 : (G.induce {s | s ∉ p.support}).Adj ⟨Sum.inl x,hx⟩ ⟨Sum.inr b,hb⟩ := hxb
  have h2 : (G.induce {s | s ∉ p.support}).Adj ⟨Sum.inr b,hb⟩ ⟨Sum.inl x',hx'⟩ := hx'b.symm
  exact ⟨h2.toWalk.cons h1,rfl⟩

theorem avoiding_half_square_reachable_lifts_outside_odd_geodesic
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (hdeg : ∀ b : B, G.degree (Sum.inr b) = 3)
    {b0 : B} {a' x x' : A} (p : G.Walk (Sum.inr b0) (Sum.inl a'))
    (hp : p.length = G.dist (Sum.inr b0) (Sum.inl a'))
    (hx : Sum.inl x ∉ p.support) (hx' : Sum.inl x' ∉ p.support)
    (hReach : ((leftHalfSquareAvoidRight G b0).induce {z | Sum.inl z ∉ p.support}).Reachable
      ⟨x,hx⟩ ⟨x',hx'⟩) :
    (G.induce {s | s ∉ p.support}).Reachable ⟨Sum.inl x,hx⟩ ⟨Sum.inl x',hx'⟩ := by
  let lift : {z : A | Sum.inl z ∉ p.support} → {s : A ⊕ B | s ∉ p.support} :=
    fun z => ⟨Sum.inl z.val,z.property⟩
  have all : ∀ {z w : {z : A | Sum.inl z ∉ p.support}}
      (q : ((leftHalfSquareAvoidRight G b0).induce {z | Sum.inl z ∉ p.support}).Walk z w),
      (G.induce {s | s ∉ p.support}).Reachable (lift z) (lift w) := by
    intro z w q
    induction q with
    | nil => exact ⟨Walk.nil⟩
    | @cons z t w hzt q ih =>
      obtain ⟨R,_⟩ := avoiding_half_square_edge_lifts_outside_odd_geodesic G hdeg p hp
        z.property t.property hzt
      exact (show (G.induce {s | s ∉ p.support}).Reachable (lift z) (lift t) from ⟨R⟩).trans ih
  obtain ⟨q⟩ := hReach
  exact all q

theorem odd_geodesic_complement_connected_of_avoiding_half_square
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    (hdeg : ∀ b : B, G.degree (Sum.inr b) = 3) (hGirth : 5 ≤ G.girth)
    {b0 : B} {a' : A} (p : G.Walk (Sum.inr b0) (Sum.inl a'))
    (hp : p.length = G.dist (Sum.inr b0) (Sum.inl a'))
    (hK : ((leftHalfSquareAvoidRight G b0).induce {z | Sum.inl z ∉ p.support}).Connected) :
    (G.induce {s | s ∉ p.support}).Connected := by
  classical
  obtain ⟨a0⟩ := hK.nonempty
  let root : {s : A ⊕ B | s ∉ p.support} := ⟨Sum.inl a0.val,a0.property⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root,?_⟩
  intro z
  cases hz : z.val with
  | inl x =>
    have hx : Sum.inl x ∉ p.support := by rw [← hz]; exact z.property
    have hr := avoiding_half_square_reachable_lifts_outside_odd_geodesic G hdeg p hp
      a0.property hx (hK.preconnected a0 ⟨x,hx⟩)
    have he : z = ⟨Sum.inl x,hx⟩ := Subtype.ext hz
    rw [he]
    exact hr
  | inr b =>
    have hb : Sum.inr b ∉ p.support := by rw [← hz]; exact z.property
    obtain ⟨x,hx,hbx⟩ := surviving_right_vertex_attaches_to_surviving_left G hBB
      (fun b => by rw [hdeg b]) hGirth p hp b hb
    have hr := avoiding_half_square_reachable_lifts_outside_odd_geodesic G hdeg p hp
      a0.property hx (hK.preconnected a0 ⟨x,hx⟩)
    have hadj : (G.induce {s | s ∉ p.support}).Adj ⟨Sum.inl x,hx⟩ z := by
      change G.Adj (Sum.inl x) z.val
      rw [hz]
      exact hbx.symm
    exact hr.trans hadj.reachable

/-- If the initial right endpoint has only two surviving left neighbours,
deleting their one half-square edge removes every obstructed route.
No hidden favourable-witness assumption is used in the lifting. -/
theorem odd_geodesic_complement_connected_of_half_square_deleted_pair
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    (hdeg : ∀ b : B, G.degree (Sum.inr b) = 3) (hGirth : 5 ≤ G.girth)
    {b0 : B} {a' : A} (p : G.Walk (Sum.inr b0) (Sum.inl a'))
    (hp : p.length = G.dist (Sum.inr b0) (Sum.inl a'))
    (a0 x y : A) (ha0 : Sum.inl a0 ∈ p.support)
    (hall : ∀ z,G.Adj (Sum.inl z) (Sum.inr b0) → z = a0 ∨ z = x ∨ z = y)
    (hx : Sum.inl x ∉ p.support) (hy : Sum.inl y ∉ p.support)
    (hK : (((leftBipartiteHalfSquare G).induce {z | Sum.inl z ∉ p.support}).deleteEdges
      {s((⟨x,hx⟩ : {z | Sum.inl z ∉ p.support}),⟨y,hy⟩)}).Connected) :
    (G.induce {s | s ∉ p.support}).Connected := by
  classical
  let K := (leftBipartiteHalfSquare G).induce {z | Sum.inl z ∉ p.support}
  let J := (leftHalfSquareAvoidRight G b0).induce {z | Sum.inl z ∉ p.support}
  have hsub : K.deleteEdges {s((⟨x,hx⟩ : {z | Sum.inl z ∉ p.support}),⟨y,hy⟩)} ≤ J := by
    intro z w hzw
    have hh := SimpleGraph.deleteEdges_adj.mp hzw
    change (leftBipartiteHalfSquare G).Adj z.val w.val ∧
      ¬ (G.Adj (Sum.inl z.val) (Sum.inr b0) ∧ G.Adj (Sum.inl w.val) (Sum.inr b0))
    refine ⟨hh.1,?_⟩
    intro hroot
    have hz0 : z.val ≠ a0 := by
      intro he
      exact z.property (by simpa only [he] using ha0)
    have hw0 : w.val ≠ a0 := by
      intro he
      exact w.property (by simpa only [he] using ha0)
    have hzxy : z.val = x ∨ z.val = y := (hall z.val hroot.1).resolve_left hz0
    have hwxy : w.val = x ∨ w.val = y := (hall w.val hroot.2).resolve_left hw0
    have hne : z.val ≠ w.val := hh.1.1
    rcases hzxy with hzx | hzy <;> rcases hwxy with hwx | hwy
    · exact hne (hzx.trans hwx.symm)
    · have hz : z = (⟨x,hx⟩ : {z | Sum.inl z ∉ p.support}) := Subtype.ext hzx
      have hw : w = (⟨y,hy⟩ : {z | Sum.inl z ∉ p.support}) := Subtype.ext hwy
      exact hh.2 (by simp only [hz,hw,Set.mem_singleton_iff])
    · have hz : z = (⟨y,hy⟩ : {z | Sum.inl z ∉ p.support}) := Subtype.ext hzy
      have hw : w = (⟨x,hx⟩ : {z | Sum.inl z ∉ p.support}) := Subtype.ext hwx
      exact hh.2 (by simp only [hz,hw,Set.mem_singleton_iff,Sym2.eq_swap])
    · exact hne (hzy.trans hwy.symm)
  have hJ : J.Connected := SimpleGraph.Connected.mono hsub hK
  exact odd_geodesic_complement_connected_of_avoiding_half_square G hBB hdeg hGirth p hp hJ

#print axioms common_right_neighbour_survives_odd_geodesic
#print axioms avoiding_half_square_edge_lifts_outside_odd_geodesic
#print axioms avoiding_half_square_reachable_lifts_outside_odd_geodesic
#print axioms odd_geodesic_complement_connected_of_avoiding_half_square
#print axioms odd_geodesic_complement_connected_of_half_square_deleted_pair
end GillibertGeodesicDeletion
