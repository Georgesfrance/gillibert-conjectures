import FairPairedQuaternionSingleTwoUniform
import FairPairedQuaternionTwicePrimeEven

namespace GillibertFairTraversal.QuaternionSingleTwo
open QuaternionPrimitive
theorem uniform_every_parameter (p s j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (odd : p%2=1) (hthree : p≠3) :
    UniformFamily (size p s) j (size_pos p s (by have := prime.1; omega)) := by
  by_cases hj : j%2=0
  · exact QuaternionTwicePrimeEven.uniform_of_twice_prime_power p (s+1) j prime odd hthree hj
  · exact uniform_odd_parameter p s j prime odd (by omega) (Or.inl hthree)

#print axioms uniform_every_parameter
end GillibertFairTraversal.QuaternionSingleTwo