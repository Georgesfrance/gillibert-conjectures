import ArcTransitiveTruncationCharacterization
import ArcTransitiveTriangleFairness
import TraceableBaseTruncationLift

/-! Locally verified combination of the old cubic symmetry theorem and the new
general weighted construction. Exact characterization for d>=3;
universal base traceability and full catalogue Fair remain unasserted. -/

namespace GillibertFairTraversal

open SimpleGraph TruncationTraceabilityLift

theorem fair_cliqueTruncation_iff_traceable_of_arcTransitive_ge_three
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (hreg : ∀ v, H.degree v = d) (hd : 3 ≤ d)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b) :
    Fair (cliqueTruncation H) ↔ ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian := by
  classical
  constructor
  · exact fair_cliqueTruncation_implies_hasHamiltonianPath H d (by omega) hreg
  · intro htrace
    by_cases hd3 : d = 3
    · subst d
      obtain ⟨a,b,p,hp⟩ := htrace
      have htrunc := base_hamiltonian_lifts_to_cliqueTruncation H hreg (by omega) p hp
      let : Finite (H ≃g H) := Finite.of_injective (fun φ : H ≃g H => φ.toEquiv) (by
        intro φ ψ he
        ext x
        exact congrArg (fun e : V ≃ V => e x) he)
      let : Fintype (H ≃g H) := Fintype.ofFinite _
      exact fair_cubic_cliqueTruncation_of_traceable_arc_transitive H hreg
        (MonoidHom.id (H ≃g H)) harc htrunc
    · exact fair_cliqueTruncation_of_traceable_arcTransitive H d hreg (by omega) harc htrace

#print axioms fair_cliqueTruncation_iff_traceable_of_arcTransitive_ge_three

end GillibertFairTraversal
