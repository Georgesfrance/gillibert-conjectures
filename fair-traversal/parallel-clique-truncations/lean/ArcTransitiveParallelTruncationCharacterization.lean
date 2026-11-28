import ArcTransitiveTraceableParallelTruncationFairness
import ParallelCliqueTruncationNecessity

/-! Lean-verified. Exact characterization of the parallel-clique family.
The base Hamiltonian-path hypothesis remains open in general; this is
not the full Fair Traversal catalogue statement. -/
namespace GillibertFairTraversal
open SimpleGraph

theorem fair_parallelCliqueTruncation_iff_traceable_of_arcTransitive
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (m d : ℕ) (hreg : ∀ v, H.degree v = d) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b) :
    Fair (parallelCliqueTruncation H m) ↔
      ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian := by
  constructor
  · exact fair_parallelCliqueTruncation_implies_hasHamiltonianPath H m d
      (by omega) (by omega) hreg
  · exact fair_parallelCliqueTruncation_of_traceable_arcTransitive H m d hreg hd hm harc

#print axioms fair_parallelCliqueTruncation_iff_traceable_of_arcTransitive
end GillibertFairTraversal