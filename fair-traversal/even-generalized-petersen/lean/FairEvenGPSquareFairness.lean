import FairEvenGPFairness

namespace GillibertFairTraversal.EvenGP

/-- The oddness of the inner step follows from the square congruence
because the ring length is even; it is not an additional premise. -/
theorem fair_even_generalized_petersen_of_square
    (m k : ℕ) (hm : 2 ≤ m) (hk0 : 0<k) (hkn : k<2*m)
    (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    letI : NeZero (2*m) := ⟨by omega⟩
    Fair (graph m k) := by
  have hk : IsUnit (k : ZMod (2*m)) := ⟨squareUnit m k hsq,squareUnit_val m k hsq⟩
  have hc : k.Coprime (2*m) := (ZMod.isUnit_iff_coprime k (2*m)).mp hk
  have hc2 : k.Coprime 2 := Nat.Coprime.of_dvd_right (dvd_mul_right 2 m) hc
  exact fair_even_generalized_petersen m k hm hk0 hkn (Nat.coprime_two_right.mp hc2) hsq

#print axioms fair_even_generalized_petersen_of_square
end GillibertFairTraversal.EvenGP
