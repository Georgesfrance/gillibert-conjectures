import S4UniformFairSmallData
import NaturalWeightedHamiltonianFamily

/-! Lean-verified exact Fair certificate for the explicit 24-vertex graph.
The five translated seeds with coefficients 1,1,1,1,2 give 144 paths
and uniform edge coverage 46. This is a finite example, not the general conjecture. -/
namespace GillibertFairTraversal.S4UniformSmallCertificate
open SimpleGraph
theorem fair_s4 : Fair G := by
  apply fair_of_natural_weighted_hamiltonian_family G _ _ path path_hamiltonian
    coefficient (by exact ⟨0,by decide⟩) 46 (by decide)
  exact exact_coverage

#print axioms path_hamiltonian
#print axioms exact_coverage
#print axioms fair_s4
end GillibertFairTraversal.S4UniformSmallCertificate
