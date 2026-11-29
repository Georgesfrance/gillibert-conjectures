import FairPairedQuaternionThreeOddPrimesCatalogue
import FairPairedQuaternionSingleTwoCatalogue
import FairPairedQuaternionCongruenceCatalogue
import FairPairedQuaternionOddMultiplesOfThree

namespace GillibertFairTraversal.PairedPhysicalCatalogue

theorem fair_all_odd_multiples_of_three (m j : ℕ)
    (hodd : m % 2 = 1) (hthree : 3 ∣ m) :
    Fair (graph m j (by omega) true) :=
  fair_of_quaternion_uniform_family m j (by omega)
    (QuaternionTripleBase.uniform_all_odd_multiples_of_three m j hodd hthree)

#print axioms fair_all_odd_multiples_of_three
#print axioms fair_any_two_primes
#print axioms fair_three_odd_primes
#print axioms fair_every_mixed_prime_parameter
end GillibertFairTraversal.PairedPhysicalCatalogue
