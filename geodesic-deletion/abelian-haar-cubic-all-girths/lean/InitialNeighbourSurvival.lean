import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Every actual neighbour of the start other than the first step
survives deletion of a shortest walk, including its endpoints. -/
theorem initial_neighbour_other_than_first_survives
    {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hux : G.Adj u x) (hx : x ≠ p.getVert 1) : x∉p.support := by
  intro hm
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hd := geodesic_dist_getVert p hp 0 i (by omega) hil
  have hd' : G.dist u x=i := by
    simpa only [Walk.getVert_zero,hi,Nat.dist_zero_left] using hd
  have hdist : G.dist u x=1 := SimpleGraph.dist_eq_one_iff_adj.mpr hux
  have hi1 : i=1 := by omega
  exact hx (hi.symm.trans (congrArg p.getVert hi1))

theorem initial_neighbour_other_than_cons_vertex_survives
    {V : Type*} {G : SimpleGraph V} {u a v x : V}
    (h : G.Adj u a) (q : G.Walk a v)
    (hp : (q.cons h).length=G.dist u v)
    (hux : G.Adj u x) (hx : x ≠ a) : x∉(q.cons h).support := by
  apply initial_neighbour_other_than_first_survives (q.cons h) hp hux
  simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using hx

#print axioms initial_neighbour_other_than_first_survives
#print axioms initial_neighbour_other_than_cons_vertex_survives
end GillibertGeodesicDeletion
