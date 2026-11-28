import TwoOrbitWalkFairness
import CubicTruncationOrbitCounts

namespace GillibertFairTraversal
open SimpleGraph

/-- Conditional Fair Traversal for cubic clique truncations: traceability
and a finite automorphism action transitive on each of the two natural
edge classes suffice. The conclusion is the exact catalogue Fair property. -/
theorem fair_cubic_cliqueTruncation_of_traceable_two_orbits
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v, H.degree v = 3)
    (ρ : Γ →* ((cliqueTruncation H) ≃g (cliqueTruncation H)))
    (htrace : ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b, p.IsHamiltonian)
    (hstable : ∀ (g : Γ) e, (ρ g).mapEdgeSet e ∈ truncationExternalClass H ↔
      e ∈ truncationExternalClass H)
    (htransF : ∀ x ∈ truncationExternalClass H, ∀ y ∈ truncationExternalClass H,
      ∃ g : Γ, (ρ g).mapEdgeSet x = y)
    (htransC : ∀ x ∈ (truncationExternalClass H)ᶜ, ∀ y ∈ (truncationExternalClass H)ᶜ,
      ∃ g : Γ, (ρ g).mapEdgeSet x = y) :
    Fair (cliqueTruncation H) := by
  classical
  obtain ⟨a₀,b₀,a₁,b₁,p₀,p₁,hp₀,hp₁,hc₀,hc₁⟩ :=
    TriangleTraceability.traceable_cubic_truncation_has_two_balance_paths H hreg htrace
  exact fair_of_balanced_two_orbit_paths (cliqueTruncation H) ρ
    (truncationExternalClass H) p₀ p₁ hp₀ hp₁ 2
    (truncationExternalClass_nonempty H a₀)
    (truncationInternalClass_nonempty H hreg a₀)
    (cubic_hamiltonian_seed_nonempty H hreg p₀ hp₀)
    hstable htransF htransC
    (cubic_two_paths_exact_balance H hreg p₀ p₁ hp₀ hp₁ hc₀ hc₁)

#print axioms fair_cubic_cliqueTruncation_of_traceable_two_orbits
end GillibertFairTraversal
