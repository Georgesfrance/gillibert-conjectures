import FairCyclicTwoChoiceEdgeClasses
import FiniteWeightedOrbitClassFairness

namespace GillibertFairTraversal.CyclicTwoChoice
open scoped BigOperators

/-- Equal positive class profiles suffice; multiplying all seed weights by
the common class size removes any divisibility requirement on the profile. -/
theorem fair_of_equal_class_profiles
    (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu)
    (hunits : ∀ i, IsUnit (beta i-alpha i))
    {I : Type} [Fintype I]
    (a b : I → Vertex c mu)
    (P : ∀ i, (graph c mu alpha beta).Walk (a i) (b i))
    (hP : ∀ i, (P i).IsHamiltonian)
    (w : I → ℕ) (T : ℕ) (hT : 0 < T)
    (hw : ∃ i, 0 < w i)
    (hprofiles : ∀ j : ClassIndex c,
      (∑ i, w i * (walkSeedEdges (graph c mu alpha beta) (P i) ∩
        edgeClass c mu alpha beta j).card) = T) :
    Fair (graph c mu alpha beta) := by
  classical
  apply fair_of_weighted_orbit_class_paths (graph c mu alpha beta)
    (deckHom c mu alpha beta) (edgeClass c mu alpha beta)
    a b P hP (fun i => mu*w i) T hT
  · obtain ⟨i, hi⟩ := hw
    exact ⟨i, Nat.mul_pos (by omega) hi⟩
  · intro e
    obtain ⟨j, hj, _⟩ := edgeClass_exists_unique c mu alpha beta hc hmu hunits e
    exact ⟨j, hj⟩
  · intro j g e
    exact edgeClass_stable c mu alpha beta hc hmu hunits g j e
  · intro j e he f hf
    exact edgeClass_transitive c mu alpha beta j e f he hf
  · intro j
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hprofiles j, edgeClass_card]
    exact Nat.mul_comm mu T

#print axioms fair_of_equal_class_profiles
end GillibertFairTraversal.CyclicTwoChoice
