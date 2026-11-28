import PairTransitiveGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem degree_two_vertex_transitive_neighbour_pair_transitive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) :
    IsNeighbourPairTransitive G := by
  classical
  intro u s t v a b hus hut hst hva hvb hab
  obtain ⟨φ, hφ⟩ := hVT u v
  have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa using hva
    · simpa using hvb
  have heq : ({a,b} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hab, hreg v])
  have hs : φ s = a ∨ φ s = b := by
    have hh : φ s ∈ G.neighborFinset v := by
      simpa [hφ] using φ.map_rel_iff.mpr hus
    rw [← heq] at hh
    simpa using hh
  have ht : φ t = a ∨ φ t = b := by
    have hh : φ t ∈ G.neighborFinset v := by
      simpa [hφ] using φ.map_rel_iff.mpr hut
    rw [← heq] at hh
    simpa using hh
  refine ⟨φ, hφ, ?_⟩
  have hne : φ s ≠ φ t := fun h => hst (φ.injective h)
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact (hne (hs.trans ht.symm)).elim
  · exact Or.inl ⟨hs,ht⟩
  · exact Or.inr ⟨hs,ht⟩
  · exact (hne (hs.trans ht.symm)).elim

theorem hasGeodesicDeletion_of_degree_two_vertex_transitive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) : HasGeodesicDeletion G := by
  exact hasGeodesicDeletion_of_neighbour_pair_transitive G hG
    (by intro x; rw [hreg x])
    (degree_two_vertex_transitive_neighbour_pair_transitive G hreg hVT)

#print axioms degree_two_vertex_transitive_neighbour_pair_transitive
#print axioms hasGeodesicDeletion_of_degree_two_vertex_transitive
end GillibertGeodesicDeletion
