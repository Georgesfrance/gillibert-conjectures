import EndpointFactorRestriction
import SingleMinimumPairNonFull

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem canonical_factor_neighbour_pair_is_minimum
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hSingle : HasSingleMinimumCyclePair G)
    (u s t : V) (hs : (minimumCycleFactor G).Adj u s)
    (ht : (minimumCycleFactor G).Adj u t) (hst : s ≠ t) :
    MinimumCyclePair G u s t := by
  classical
  obtain ⟨c,hc,hl,hN⟩ := minimumCycleFactor_neighborSet_of_single_pair G hSingle u
  have hsC : s ∈ c.toSubgraph.neighborSet u := by rw [← hN]; exact hs
  have htC : t ∈ c.toSubgraph.neighborSet u := by rw [← hN]; exact ht
  have hp : ({s,t} : Set V) ⊆ c.toSubgraph.neighborSet u := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hsC
    · exact htC
  have he : ({s,t} : Set V) = c.toSubgraph.neighborSet u := by
    apply Set.eq_of_subset_of_ncard_le hp
    rw [hc.ncard_neighborSet_toSubgraph_eq_two c.start_mem_support]
    simp [hst]
  exact ⟨hst,c,hc,hl,he.symm⟩

/-- In the single-minimum-pair branch all source-link and factor-pair
conditions for the first-edge restriction are derived canonically. -/
theorem first_edge_canonical_factor_of_failed_geodesic_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hSingle : HasSingleMinimumCyclePair G)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    {u a v : V} (hua : G.Adj u a) (q : G.Walk a v)
    (hp : (q.cons hua).length = G.dist u v)
    (hTail : (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ (q.cons hua).support}).Connected) :
    (minimumCycleFactor G).Adj u a := by
  classical
  exact first_edge_factor_of_failed_geodesic_deletion G (minimumCycleFactor G)
    (minimumCycleFactor_le G) (minimumCycleFactor_degree_two_of_single_pair G hSingle)
    (hreg u) (canonical_factor_neighbour_pair_is_minimum G hSingle u) r hr hg
    (nonfull_minimum_link_of_single_pair G hreg hSingle u) hua q hp hTail hbad

#print axioms canonical_factor_neighbour_pair_is_minimum
#print axioms first_edge_canonical_factor_of_failed_geodesic_deletion
end GillibertGeodesicDeletion
