import EvenPairGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Complete Geodesic Deletion under transitivity on unordered pairs of
incident edges. Both ordinary-girth parities are proved in Lean. -/
theorem hasGeodesicDeletion_of_neighbour_pair_transitive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ u, 2 ≤ G.degree u)
    (hPair : IsNeighbourPairTransitive G) : HasGeodesicDeletion G := by
  classical
  have hacyc : ¬ G.IsAcyclic := by
    obtain ⟨u⟩ := hG.nonempty
    let : Nontrivial V := SimpleGraph.nontrivial_of_degree_ne_zero
      (G := G) (v := u) (by have := hdeg u; omega)
    intro ha
    have ht : G.IsTree := { connected := hG, isAcyclic := ha }
    obtain ⟨w,hw⟩ := ht.exists_vert_degree_one_of_nontrivial
    have := hdeg w
    omega
  rcases Nat.even_or_odd G.girth with he | ho
  · obtain ⟨r,hr⟩ := he
    have hg : G.girth = 2*r := by omega
    have hthree := G.three_le_girth hacyc
    have hr2 : 2 ≤ r := by omega
    intro u v p hpath hp
    exact hasGeodesicDeletion_of_neighbour_pair_transitive_even_girth
      G hG hdeg hPair r hr2 hg p hpath hp
  · obtain ⟨r,hr⟩ := ho
    apply hasGeodesicDeletion_of_minimum_odd_cycles_through_two_arcs G hG hdeg
    intro u s t hus hut hst
    obtain ⟨q,hc,hmin⟩ := minimum_cycle_through_neighbour_pair hPair hacyc u s t hus hut hst
    refine ⟨r,q,hc,?_,hmin⟩
    omega

/-- Every finite connected simple cubic arc-transitive graph satisfies
the entire geodesic-deletion property, with no girth-parity restriction
and no external cyclic-connectivity theorem as an axiom. -/
theorem hasGeodesicDeletion_of_cubic_arc_transitive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ u, G.degree u = 3)
    (hArc : IsArcTransitive G) : HasGeodesicDeletion G := by
  apply hasGeodesicDeletion_of_neighbour_pair_transitive G hG
    (by intro u; rw [hreg u]; omega)
  exact cubic_arc_transitive_neighbour_pair_transitive G hreg hArc

#print axioms hasGeodesicDeletion_of_neighbour_pair_transitive
#print axioms hasGeodesicDeletion_of_cubic_arc_transitive
end GillibertGeodesicDeletion
