import CliqueTruncationFairness
import CliqueTruncationSymmetry
import CubicArcPairTransitivity

namespace GillibertFairTraversal
open SimpleGraph

/-- Exact Fair Traversal for a traceable cubic clique truncation under an
arc-transitive base action transitive on unordered local port pairs.
This is a conditional theorem, not the general catalogue conjecture. -/
theorem fair_cubic_cliqueTruncation_of_traceable_base_symmetries
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v, H.degree v = 3) (ρ : Γ →* (H ≃g H))
    (harc : ∀ a b : H.Dart, ∃ g : Γ, dartAutomorphism H (ρ g) a = b)
    (hpair : ∀ a b c d : H.Dart, a.fst = b.fst → c.fst = d.fst →
      a ≠ b → c ≠ d → ∃ g : Γ,
        (s(a,b)).map (dartAutomorphism H (ρ g)) = s(c,d))
    (htrace : ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b, p.IsHamiltonian) :
    Fair (cliqueTruncation H) := by
  exact fair_cubic_cliqueTruncation_of_traceable_two_orbits H hreg
    (liftedTruncationRepresentation H ρ) htrace
    (lifted_external_class_stable H ρ)
    (lifted_external_class_transitive H ρ harc)
    (lifted_internal_class_transitive H ρ hpair)

#print axioms fair_cubic_cliqueTruncation_of_traceable_base_symmetries

/-- In the cubic case, arc transitivity alone supplies the local pair
transitivity, so the only remaining graph-theoretic assumption is traceability. -/
theorem fair_cubic_cliqueTruncation_of_traceable_arc_transitive
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v, H.degree v = 3) (ρ : Γ →* (H ≃g H))
    (harc : ∀ a b : H.Dart, ∃ g : Γ, dartAutomorphism H (ρ g) a = b)
    (htrace : ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b, p.IsHamiltonian) :
    Fair (cliqueTruncation H) := by
  exact fair_cubic_cliqueTruncation_of_traceable_base_symmetries H hreg ρ harc
    (cubic_arc_transitive_unordered_port_pairs H ρ hreg harc) htrace

/-- Exact conditional equivalence for this family; no assertion of the
universal traceability conjecture is used or proved. -/
theorem fair_cubic_cliqueTruncation_iff_traceable_arc_transitive
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v, H.degree v = 3) (ρ : Γ →* (H ≃g H))
    (harc : ∀ a b : H.Dart, ∃ g : Γ, dartAutomorphism H (ρ g) a = b) :
    Fair (cliqueTruncation H) ↔
      ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b, p.IsHamiltonian := by
  constructor
  · exact fair_implies_hasHamiltonianPath (cliqueTruncation H)
  · exact fair_cubic_cliqueTruncation_of_traceable_arc_transitive H hreg ρ harc

#print axioms fair_cubic_cliqueTruncation_of_traceable_arc_transitive
#print axioms fair_cubic_cliqueTruncation_iff_traceable_arc_transitive
end GillibertFairTraversal
