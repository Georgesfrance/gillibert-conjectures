import FairPairedQuaternionAnyTwoPrimesCatalogue
import FairPairedQuaternionMixedPrimeCatalogue
import FairPairedQuaternionThreeOddPrimes

namespace GillibertFairTraversal.PairedPhysicalCatalogue

theorem fair_three_odd_primes (p q r a b c j : ℕ)
    (hp : QuaternionPrimePowers.Prime p) (hq : QuaternionPrimePowers.Prime q)
    (hr : QuaternionPrimePowers.Prime r)
    (hop : p % 2 = 1) (hoq : q % 2 = 1) (hor : r % 2 = 1) :
    Fair (graph (p^a*q^b*r^c) j
      (Nat.mul_pos
        (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
          (Nat.pow_pos (by have := hq.1; omega)))
        (Nat.pow_pos (by have := hr.1; omega))) true) :=
  fair_of_quaternion_uniform_family (p^a*q^b*r^c) j
    (Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
        (Nat.pow_pos (by have := hq.1; omega)))
      (Nat.pow_pos (by have := hr.1; omega)))
    (QuaternionThreeFactorCharts.uniform_every_parameter p q r a b c j hp hq hr hop hoq hor)

#print axioms fair_three_odd_primes
#print axioms fair_any_two_primes
end GillibertFairTraversal.PairedPhysicalCatalogue
