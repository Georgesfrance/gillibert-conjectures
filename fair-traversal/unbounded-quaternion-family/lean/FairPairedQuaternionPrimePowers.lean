import FairPairedQuaternionUnitUniform
import FairPairedQuaternionOddUniformFamily
import FairPairedQuaternionConstantUniform
import FairPairedQuaternionUniformFamily
import FairPairedQuaternionOddThreeUniform

namespace GillibertFairTraversal.QuaternionPrimePowers
open QuaternionPrimitive PairedPrimeRouting

/-- Elementary prime-divisor formulation, usable in the core Lean model. -/
def Prime (p : Nat) : Prop := 1<p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

theorem coprime_of_nondivisor {p n : Nat} (hp : Prime p) (h : ¬p ∣ n) :
    Nat.Coprime p n := by
  rcases hp.2 _ (Nat.gcd_dvd_left p n) with a|a
  · exact a
  · exact False.elim (h (a ▸ Nat.gcd_dvd_right p n))

theorem odd_power (p r : Nat) (odd : p%2=1) : p^r%2=1 := by
  induction r with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih,odd]

/-- The voltage alternatives 3j and 2+3j suffice for every odd prime power. -/
theorem coprime_alternatives (p r j : Nat) (hp : Prime p) (odd : p%2=1) :
    Nat.Coprime (p^r) (2+3*j) ∨ Nat.Coprime (p^r) (3*j) := by
  by_cases h : p ∣ 2+3*j
  · right
    apply Nat.Coprime.pow_left
    apply coprime_of_nondivisor hp
    intro h'
    have d : p ∣ 2 := by
      have hd := Nat.dvd_sub h h'
      simpa using hd
    have small := Nat.le_of_dvd (by decide : 0<2) d
    have := hp.1
    omega
  · exact Or.inl ((coprime_of_nondivisor hp h).pow_left r)

/-- Unconditional physical families from the two certified constructions.
The exceptional congruence is exactly where both current voltage tests fail at p=7. -/
theorem uniform_family_of_prime_power (p r k : Nat) (hp : Prime p) (odd : p%2=1)
    (h7 : p≠7 ∨ k%7≠5) :
    UniformFamily (p^r) (2*k+1) (by have := odd_power p r odd; omega) := by
  have ho := odd_power p r odd
  by_cases h : p ∣ 5+6*k
  · apply QuaternionUnitTours.odd_uniform_family _ k ho
    · apply Nat.Coprime.pow_left
      apply coprime_of_nondivisor hp
      intro ha
      have d : p ∣ 7 := by
        have h1 := Nat.dvd_mul_left_of_dvd h 2
        have h2 := Nat.dvd_mul_left_of_dvd ha 3
        have e : 2*(5+6*k)-3*(1+4*k)=7 := by omega
        exact e ▸ Nat.dvd_sub h1 h2
      have pe : p=7 := by
        have le := Nat.le_of_dvd (by decide : 0<7) d
        have := hp.1
        obtain ⟨t,ht⟩ := d
        have v : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
        rcases v with h|h|h|h|h|h <;> subst p <;> omega
      subst p
      change 7 ∣ 5+6*k at h
      have rem := Nat.mod_eq_zero_of_dvd h
      omega
    · apply Nat.Coprime.pow_left
      apply coprime_of_nondivisor hp
      intro hb
      have h2 := Nat.dvd_mul_left_of_dvd hb 2
      have e : 5+6*k-2*(2+3*k)=1 := by omega
      have d : p ∣ 1 := e ▸ Nat.dvd_sub h h2
      have := Nat.le_of_dvd (by decide : 0<1) d
      have := hp.1
      omega
  · exact QuaternionOddIntegration.odd_quaternion_uniform_family _ k (by omega) ho
      ((coprime_of_nondivisor hp h).pow_left r)

theorem even_uniform_family_of_prime_power (p r k : Nat) (hp : Prime p) (odd : p%2=1) :
    UniformFamily (p^r) (2*k) (by have := odd_power p r odd; omega) := by
  have ho := odd_power p r odd
  by_cases three : p ∣ 3
  · have small := Nat.le_of_dvd (by decide : 0<3) three
    have := hp.1
    have eqn : p=3 := by omega
    subst p
    apply even_quaternion_uniform_family (3^r) k (Nat.pow_pos (by decide)) ho
    apply Nat.Coprime.pow_left
    apply coprime_of_nondivisor hp
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  · exact QuaternionConstantTours.uniform_family _ k ho ((coprime_of_nondivisor hp three).pow_left r)

/-- Every parameter in the quaternion model on 48 times an odd prime power. -/
theorem all_parameters_uniform_family (p r j : Nat) (hp : Prime p) (odd : p%2=1) :
    UniformFamily (p^r) j (by have := odd_power p r odd; omega) := by
  have ho := odd_power p r odd
  by_cases par : j%2=0
  · have h := even_uniform_family_of_prime_power p r (j/2) hp odd
    simpa only [show 2*(j/2)=j by omega] using h
  · have hj : j%2=1 := by omega
    rcases coprime_alternatives p r j hp odd with h|h
    · have hc : Nat.Coprime (p^r) (5+6*(j/2)) := by
        simpa only [show 5+6*(j/2)=2+3*j by omega] using h
      have u := QuaternionOddIntegration.odd_quaternion_uniform_family (p^r) (j/2) (by omega) ho hc
      simpa only [show 2*(j/2)+1=j by omega] using u
    · exact QuaternionOddThree.odd_three_uniform_family _ j ho hj h

#print axioms all_parameters_uniform_family
#print axioms even_uniform_family_of_prime_power
#print axioms coprime_alternatives
#print axioms uniform_family_of_prime_power
end GillibertFairTraversal.QuaternionPrimePowers
