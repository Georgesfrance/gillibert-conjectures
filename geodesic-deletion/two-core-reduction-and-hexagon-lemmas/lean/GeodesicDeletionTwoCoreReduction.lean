import VTMinimumDegreeTwo
import DegreeTwoVertexTransitiveDeletion
import CubicCounterexampleCayleyReduction

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Research reduction of the full finite VT problem to degree at least four
and the even-girth cubic case with free FULL automorphism action.
The two residual hypotheses are OPEN; this is not an unconditional solution. -/
theorem geodesicDeletion_of_high_degree_and_free_cubic_cases
    (hHigh : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected →
      (∀ x y, ∃ φ : H ≃g H, φ x = y) → 3 ≤ Fintype.card W →
      (∀ x, 4 ≤ H.degree x) → HasGeodesicDeletion H)
    (hCore : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected →
      (∀ x y, ∃ φ : H ≃g H, φ x = y) → 3 ≤ Fintype.card W →
      (∀ x, H.degree x = 3) → Even H.girth →
      (∀ (φ : H ≃g H) (u : W), φ u = u → ∀ x, φ x = x) →
      HasGeodesicDeletion H) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      (∀ x y, ∃ φ : G ≃g G, φ x = y) → 3 ≤ Fintype.card V →
      HasGeodesicDeletion G := by
  classical
  intro V _ G hG hVT hcard
  intro a b p hpath hp
  obtain ⟨u⟩ := hG.nonempty
  have hconst : ∀ x, G.degree x = G.degree u := by
    intro x
    obtain ⟨φ,hφ⟩ := hVT x u
    have hh : G.degree (φ x) = G.degree x := φ.degree_eq x
    rw [hφ] at hh
    exact hh.symm
  have hmin := degree_ge_two_of_finite_connected_vertex_transitive G hG hVT hcard u
  by_cases htwo : G.degree u = 2
  · exact hasGeodesicDeletion_of_degree_two_vertex_transitive G hG
      (fun x => (hconst x).trans htwo) hVT p hpath hp
  by_cases hthree : G.degree u = 3
  · have hreg : ∀ x, G.degree x = 3 := fun x => (hconst x).trans hthree
    by_cases hgood : HasGeodesicDeletion G
    · exact hgood p hpath hp
    · exact (hgood (hCore G hG hVT hcard hreg
        (cubic_counterexample_has_even_girth G hG hreg hVT hgood)
        (cubic_counterexample_has_free_automorphism_action G hG hreg hVT hgood))).elim
  · have hlarge : ∀ x, 4 ≤ G.degree x := by
      intro x
      rw [hconst x]
      omega
    exact hHigh G hG hVT hcard hlarge p hpath hp

#print axioms geodesicDeletion_of_high_degree_and_free_cubic_cases
end GillibertGeodesicDeletion
