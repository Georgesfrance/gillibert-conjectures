import FairPairedQuaternionSingleTwoUniform
import FairPairedQuaternionTwiceThreeSix
import FairPairedEvenThreeExceptionalUniform
import FairPairedQuaternionAllMixed
import FairPairedQuaternionDyadicTours

namespace GillibertFairTraversal.QuaternionTwoPrimeSupport
open QuaternionPrimitive

theorem uniform_at_twice_prime_power (p s j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (odd : p%2=1) : UniformFamily (2*p^(s+1)) j
      (Nat.mul_pos (by decide) (Nat.pow_pos (by have := prime.1; omega))) := by
  by_cases even : j%2=0
  · exact QuaternionTwiceThreeSix.uniform_of_twice_prime_power_all_even p (s+1) j prime odd even
  have hj : j%2=1 := by omega
  by_cases regular : p≠3 ∨ j%3≠0
  · exact QuaternionSingleTwo.uniform_odd_parameter p s j prime odd hj regular
  have p3 : p=3 := by omega
  subst p
  exact PairedPrimeRouting.EvenThreeExceptional.exceptional_even_three_power_uniform_of_positive_exponent
    (s+1) j (by omega) hj (Nat.dvd_of_mod_eq_zero (by omega))

/-- All exponents, including zero, and every parameter in this quaternion model. -/
theorem uniform_every_parameter (p a b j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (odd : p%2=1) : UniformFamily (2^a*p^b) j
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by have := prime.1; omega))) := by
  cases b with
  | zero =>
    simpa only [Nat.pow_zero,Nat.mul_one] using
      QuaternionDyadicTours.all_prime_power_parameters 2 a j (by
        constructor
        · decide
        · intro d hd
          have := Nat.le_of_dvd (by decide : 0<2) hd
          have := Nat.pos_of_dvd_of_pos hd (by decide : 0<2)
          omega)
  | succ s =>
    cases a with
    | zero =>
      simpa only [Nat.pow_zero,Nat.one_mul] using
        QuaternionPrimePowers.all_parameters_uniform_family p (s+1) j prime odd
    | succ r =>
      cases r with
      | zero => exact uniform_at_twice_prime_power p s j prime odd
      | succ t => exact QuaternionLargePrime.every_mixed_prime_parameter p t s j prime odd

#print axioms uniform_at_twice_prime_power
#print axioms uniform_every_parameter
end GillibertFairTraversal.QuaternionTwoPrimeSupport