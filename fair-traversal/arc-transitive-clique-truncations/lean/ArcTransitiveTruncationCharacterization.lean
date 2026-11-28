import ArcTransitiveTraceableTruncationFairness

/-!
Exact characterization for the specified clique-truncation family.
Base Hamiltonian traceability remains a genuine condition; neither
universal traceability nor the full Fair catalogue statement is claimed.
-/

namespace GillibertFairTraversal

open SimpleGraph

theorem fair_cliqueTruncation_iff_traceable_of_arcTransitive
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b) :
    Fair (cliqueTruncation H) ↔ ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian := by
  constructor
  · exact fair_cliqueTruncation_implies_hasHamiltonianPath H d (by omega) hreg
  · exact fair_cliqueTruncation_of_traceable_arcTransitive H d hreg hd harc

#print axioms fair_cliqueTruncation_iff_traceable_of_arcTransitive

end GillibertFairTraversal
