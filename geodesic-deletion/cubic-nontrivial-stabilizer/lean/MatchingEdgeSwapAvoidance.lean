import Mathlib.Combinatorics.SimpleGraph.Paths

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A root stabilizer moving the forbidden image lets a transitive action
swap a mutual equivariant pair while avoiding that image on a third vertex.
The stabilizer movement is explicit; nontriviality alone is not substituted. -/
theorem matching_edge_swap_avoiding_vertex
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (m : V → V) (hi : Function.Involutive m)
    (heq : ∀ (φ : G ≃g G) x, m (φ x) = φ (m x))
    (u a y : V) (σ : G ≃g G) (hσ : σ u = u) (hσy : σ y ≠ y) :
    ∃ φ : G ≃g G, φ u = m u ∧ φ (m u) = u ∧ φ a ≠ y := by
  obtain ⟨φ,hφ⟩ := hVT u (m u)
  have hφm : φ (m u) = u := by rw [← heq φ u, hφ, hi u]
  by_cases hay : φ a = y
  · have hσm : σ (m u) = m u := by rw [← heq σ u, hσ]
    refine ⟨φ.trans σ, ?_, ?_, ?_⟩
    · change σ (φ u) = m u
      rw [hφ,hσm]
    · change σ (φ (m u)) = u
      rw [hφm,hσ]
    · change σ (φ a) ≠ y
      rw [hay]
      exact hσy
  · exact ⟨φ,hφ,hφm,hay⟩

#print axioms matching_edge_swap_avoiding_vertex
end GillibertGeodesicDeletion
