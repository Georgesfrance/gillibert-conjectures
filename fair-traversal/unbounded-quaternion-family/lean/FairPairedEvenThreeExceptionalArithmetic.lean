import FairPairedEvenThreeExceptionalSeeds

namespace GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional

theorem odd_three_power (e : Nat) : (3^e)%2=1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem coprime_two (n : Nat) (h : n%2=1) : Nat.Coprime 2 n := by
  have hd := Nat.gcd_dvd_left 2 n
  have he := Nat.gcd_dvd_right 2 n
  have hp := Nat.gcd_pos_of_pos_left n (by decide : 0<2)
  have hl := Nat.gcd_le_left n (by decide : 0<2)
  have cases : Nat.gcd 2 n=1 ∨ Nat.gcd 2 n=2 := by omega
  rcases cases with hh|hh
  · exact hh
  · rw [hh] at he
    have := Nat.mod_eq_zero_of_dvd he
    omega

theorem coprime_three (n : Nat) (h : n%3≠0) : Nat.Coprime 3 n := by
  have hd := Nat.gcd_dvd_left 3 n
  have he := Nat.gcd_dvd_right 3 n
  have hp := Nat.gcd_pos_of_pos_left n (by decide : 0<3)
  have hl := Nat.gcd_le_left n (by decide : 0<3)
  have cert : ∀ d : Fin 4,0<d.val → d.val ∣ 3 → d.val=1 ∨ d.val=3 := by decide
  rcases cert ⟨Nat.gcd 3 n,by omega⟩ hp hd with hh|hh
  · exact hh
  · change Nat.gcd 3 n=3 at hh
    rw [hh] at he
    exact False.elim (h (Nat.mod_eq_zero_of_dvd he))

def selectNegative (j : Nat) : Bool := decide ((j/3)%3=1)

theorem exceptional_positive_unit (e j : Nat) (hj : j%2=1) (h3 : 3 ∣ j) :
    Nat.Coprime (3^(e+1)) (positiveUnit (3^(e+1)) j) := by
  apply Nat.Coprime.pow_left
  apply coprime_three
  have ho := odd_three_power (e+1)
  have hm : (3^(e+1))%3=0 := by rw [Nat.pow_succ,Nat.mul_mod]; simp
  have j3 := Nat.mod_eq_zero_of_dvd h3
  unfold positiveUnit
  omega

theorem exceptional_negative_unit (e j : Nat) :
    Nat.Coprime (2*3^e) (if selectNegative j then 1+10*(j/3) else 1+8*(j/3)) := by
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · apply coprime_two
    split <;> omega
  · apply Nat.Coprime.pow_left
    apply coprime_three
    by_cases h : (j/3)%3=1
    · simp only [selectNegative,h,decide_true,if_true]
      omega
    · simp only [selectNegative,h,decide_false,Bool.false_eq_true,if_false]
      omega

theorem exceptional_B_unit (e j : Nat) (hj : j%2=1) :
    Nat.Coprime (2*(2*3^(e+1))) (2+3*j) := by
  have eqn : 2*(2*3^(e+1))=4*3^(e+1) := by omega
  rw [eqn]
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · exact (coprime_two (2+3*j) (by omega)).pow_left 2
  · exact (coprime_three (2+3*j) (by omega)).pow_left (e+1)

#print axioms exceptional_positive_unit
#print axioms exceptional_negative_unit
#print axioms exceptional_B_unit
end GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
