import FairPairedQuaternionConstantUniform
import FairPairedQuaternionThreeExactPath

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionConstantTours
open QuaternionPrimitive

/-- Every odd fibre size in the even-parameter quaternion model is fair. -/
theorem all_even_parameters (m k : Nat) (odd : m%2=1) :
    UniformFamily m (2*k) (by omega) := by
  by_cases divides : 3 ∣ m
  · obtain ⟨w,seed⟩ := PairedPhysicalLift.QuaternionThree.quaternion_constant_middle_seed
      m (2*k) odd (by omega) divides
    exact uniform_of_middle_seed m k odd w seed
  · apply uniform_family m k odd
    change Nat.gcd m 3=1
    rw [Nat.gcd_comm,Nat.gcd_rec]
    have nonzero : m%3≠0 := fun h => divides (Nat.dvd_of_mod_eq_zero h)
    rcases (show m%3=1 ∨ m%3=2 by omega) with h|h <;> rw [h] <;> decide

#print axioms all_even_parameters
end GillibertFairTraversal.PairedPrimeRouting.QuaternionConstantTours
