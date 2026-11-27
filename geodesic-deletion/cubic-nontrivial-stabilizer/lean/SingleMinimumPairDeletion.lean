import MinimumCycleFactor
import InvariantMinimumTwoFactorDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The single minimum-cycle neighbour-pair branch of the odd-girth
cubic vertex-transitive classification, with its factor constructed. -/
theorem hasGeodesicDeletion_of_single_minimum_cycle_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hodd : Odd G.girth) (hSingle : HasSingleMinimumCyclePair G) :
    HasGeodesicDeletion G := by
  classical
  let F := minimumCycleFactor G
  have hFdeg : ∀ x, F.degree x = 2 := minimumCycleFactor_degree_two_of_single_pair G hSingle
  have hsupply : ∀ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = G.girth ∧
      ∀ e ∈ c.edges, e ∈ F.edgeSet := by
    intro u
    obtain ⟨c,hc,hlen,_⟩ := hSingle u
    exact ⟨c,hc,hlen,minimumCycleFactor_contains_minimum_cycle G c hc hlen⟩
  have hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length = G.girth :=
    two_regular_cycles_minimum_of_local_minimum_cycle_supply G F hFdeg hsupply
  intro u v p hpath hp
  exact hasGeodesicDeletion_of_invariant_minimum_two_factor G F hG hreg hVT
    (minimumCycleFactor_le G) hFdeg (minimumCycleFactor_invariant G) hodd hFmin
    p hpath hp

#print axioms hasGeodesicDeletion_of_single_minimum_cycle_pair
end GillibertGeodesicDeletion
