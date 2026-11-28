import GraphSquareHalfTurn
import InvariantCycleSupport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Every induced square component of an invariant two-factor in a
vertex-transitive graph admits a half-turn induced by a global graph
automorphism. The map e is just its four-vertex cyclic coordinate chart. -/
theorem invariant_square_factor_has_global_half_turn
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (e : Fin 4 → V) (he : Function.Injective e)
    (hAdj : ∀ i j, G.Adj (e i) (e j) ↔ SquareAdj i j)
    (c : F.Walk (e 0) (e 0)) (hc : c.IsCycle)
    (hrange : ∀ x, x ∈ c.support ↔ ∃ i, x = e i) :
    ∃ χ : G ≃g G, ∀ i, χ (e i) = e (squareHalfTurn i) := by
  classical
  obtain ⟨φ,hφ0⟩ := hVT (e 0) (e 1)
  obtain ⟨ψ,hψ0⟩ := hVT (e 0) (e 2)
  have hstable (θ : G ≃g G) (j : Fin 4) (hθ : θ (e 0) = e j) :
      ∀ i, ∃ k, θ (e i) = e k := by
    have hroot : θ (e 0) ∈ c.support := by
      rw [hθ]
      exact (hrange _).mpr ⟨j,rfl⟩
    intro i
    have hh := invariant_two_regular_cycle_support_map G F hdeg θ (hinv θ) c hc
      hroot (e i) ((hrange _).mpr ⟨i,rfl⟩)
    exact (hrange _).mp hh
  exact graph_square_half_turn_of_two_automorphisms G e he hAdj φ ψ
    (hstable φ 1 hφ0) (hstable ψ 2 hψ0) hφ0 hψ0

#print axioms invariant_square_factor_has_global_half_turn
end GillibertGeodesicDeletion
