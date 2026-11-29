import FairPairedPhysicalMathlib
import FairPairedQuaternionAnyTwoPrimes

namespace GillibertFairTraversal.PairedPhysicalCatalogue

theorem fair_any_two_primes (p q a b j : ℕ)
    (hp : QuaternionPrimePowers.Prime p) (hq : QuaternionPrimePowers.Prime q) :
    Fair (graph (p^a*q^b) j
      (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
        (Nat.pow_pos (by have := hq.1; omega))) true) :=
  fair_of_quaternion_uniform_family (p^a*q^b) j
    (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
      (Nat.pow_pos (by have := hq.1; omega)))
    (QuaternionTwoPrimes.uniform_every_parameter p q a b j hp hq)

#print axioms fair_any_two_primes
end GillibertFairTraversal.PairedPhysicalCatalogue
