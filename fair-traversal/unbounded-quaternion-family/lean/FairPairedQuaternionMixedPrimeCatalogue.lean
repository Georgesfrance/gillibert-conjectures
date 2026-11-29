import FairPairedPhysicalMathlib
import FairPairedQuaternionAllMixed

namespace GillibertFairTraversal.PairedPhysicalCatalogue

theorem fair_every_mixed_prime_parameter (p r s j : ℕ)
    (hp : QuaternionPrimePowers.Prime p) (hodd : p % 2 = 1) :
    Fair (graph (2^(r+2)*p^(s+1)) j
      (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
        (Nat.pow_pos (by have := hp.1; omega))) true) :=
  fair_of_quaternion_uniform_family (2^(r+2)*p^(s+1)) j
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
      (Nat.pow_pos (by have := hp.1; omega)))
    (QuaternionLargePrime.every_mixed_prime_parameter p r s j hp hodd)

#print axioms fair_every_mixed_prime_parameter
end GillibertFairTraversal.PairedPhysicalCatalogue
