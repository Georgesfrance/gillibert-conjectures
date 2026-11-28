import BipartiteHalfSquareSurvival

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Connectivity of the actual surviving half-square lifts to the whole
surviving bipartite graph; surviving right vertices are explicitly attached. -/
theorem connected_complement_of_connected_left_half_square_complement
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A⊕B)) [DecidableRel G.Adj]
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    (hdeg : ∀ b : B, G.degree (Sum.inr b)=3) (hGirth : 5≤G.girth)
    {a a' : A} (p : G.Walk (Sum.inl a) (Sum.inl a'))
    (hp : p.length=G.dist (Sum.inl a) (Sum.inl a'))
    (hK : ((leftBipartiteHalfSquare G).induce {z | Sum.inl z∉p.support}).Connected) :
    (G.induce {s | s∉p.support}).Connected := by
  classical
  obtain ⟨a0⟩ := hK.nonempty
  let root : {s : A⊕B | s∉p.support} := ⟨Sum.inl a0.val,a0.property⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root,?_⟩
  intro z
  cases hz : z.val with
  | inl x =>
    have hx : Sum.inl x∉p.support := by rw [← hz]; exact z.property
    have hr := left_half_square_reachable_lifts_outside_geodesic G hdeg p hp
      a0.property hx (hK.preconnected a0 ⟨x,hx⟩)
    have he : z=⟨Sum.inl x,hx⟩ := Subtype.ext hz
    rw [he]
    exact hr
  | inr b =>
    have hb : Sum.inr b∉p.support := by rw [← hz]; exact z.property
    obtain ⟨x,hx,hbx⟩ := surviving_right_vertex_attaches_to_surviving_left G hBB
      (fun b => by rw [hdeg b]) hGirth p hp b hb
    have hr := left_half_square_reachable_lifts_outside_geodesic G hdeg p hp
      a0.property hx (hK.preconnected a0 ⟨x,hx⟩)
    have hadj : (G.induce {s | s∉p.support}).Adj ⟨Sum.inl x,hx⟩ z := by
      change G.Adj (Sum.inl x) z.val
      rw [hz]
      exact hbx.symm
    exact hr.trans hadj.reachable

/-- The complete even-endpoint deletion result. The half-square GD
premise is explicit; projection, route survival and right attachments are
all derived, rather than assumed as auxiliary connectivity hypotheses. -/
theorem even_geodesic_complement_connected_of_half_square_geodesic_deletion
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A⊕B)) [DecidableRel G.Adj]
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    (hdeg : ∀ b : B, G.degree (Sum.inr b)=3) (hGirth : 5≤G.girth)
    (hGD : HasGeodesicDeletion (leftBipartiteHalfSquare G))
    {a a' : A} (p : G.Walk (Sum.inl a) (Sum.inl a'))
    (hp : p.length=G.dist (Sum.inl a) (Sum.inl a'))
    (k : ℕ) (hlen : p.length=2*k) : (G.induce {s | s∉p.support}).Connected := by
  classical
  obtain ⟨q,hql,hqgeo,hqs⟩ := even_geodesic_projects_to_left_half_square G hAA hBB p hp k hlen
  have hK0 : ((leftBipartiteHalfSquare G).induce {z | z∉q.support}).Connected :=
    hGD q (q.isPath_of_length_eq_dist hqgeo) hqgeo
  have hset : {z : A | z∉q.support}={z : A | Sum.inl z∉p.support} := by
    ext z
    exact not_congr (hqs z)
  have hK : ((leftBipartiteHalfSquare G).induce {z | Sum.inl z∉p.support}).Connected := by
    rw [← hset]
    exact hK0
  exact connected_complement_of_connected_left_half_square_complement G hBB hdeg hGirth p hp hK

#print axioms connected_complement_of_connected_left_half_square_complement
#print axioms even_geodesic_complement_connected_of_half_square_geodesic_deletion
end GillibertGeodesicDeletion
