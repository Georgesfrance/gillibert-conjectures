import FairPairedQuaternionOddSupport
import FairPairedQuaternionTwoPrimeSupport

namespace GillibertFairTraversal.QuaternionTwoPrimes
open QuaternionPrimePowers QuaternionPrimitive

private theorem odd_of_ne_two {p : Nat} (hp : Prime p) (ne : p≠2) : p%2=1 := by
  by_cases h : p%2=0
  · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with bad|eq <;> omega
  · omega

/-- Every parameter for any size with at most two prime divisors, including
pure prime powers and unit size via exponent zero. -/
theorem uniform_every_parameter (p q a b j : Nat) (hp : Prime p) (hq : Prime q) :
    UniformFamily (p^a*q^b) j (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
      (Nat.pow_pos (by have := hq.1; omega))) := by
  have move (s t : Nat) (e : s=t) (hs : 0<s) (ht : 0<t) (F : UniformFamily t j ht) :
      UniformFamily s j hs := by subst t; exact F
  by_cases same : p=q
  · subst q
    exact move _ _ (Nat.pow_add p a b).symm _ _ (QuaternionDyadicTours.all_prime_power_parameters p (a+b) j hp)
  by_cases p2 : p=2
  · subst p
    exact QuaternionTwoPrimeSupport.uniform_every_parameter q a b j hq (odd_of_ne_two hq (by omega))
  by_cases q2 : q=2
  · subst q
    exact move _ _ (Nat.mul_comm _ _) _ _ (QuaternionTwoPrimeSupport.uniform_every_parameter p b a j hp (odd_of_ne_two hp p2))
  exact QuaternionOddSupport.uniform_every_parameter p q a b j hp hq (odd_of_ne_two hp p2) (odd_of_ne_two hq q2)

#print axioms uniform_every_parameter
end GillibertFairTraversal.QuaternionTwoPrimes