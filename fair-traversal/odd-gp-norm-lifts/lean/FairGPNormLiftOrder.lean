import FairGPNormLiftSeeds

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift

/-- A base displacement in a cover of degree r has exact gcd m whenever
the excess factor of its Gaussian norm is coprime to r. -/
theorem gcd_voltage_of_coprime_norm_quotient {m r q : ℕ} {a b k : ℤ}
    (hroot : ((m*r : ℕ) : ℤ) ∣ k^2 + 1)
    (hclosed : (m : ℤ) ∣ a+b*k)
    (hnorm : a^2+b^2 = ((m*q : ℕ) : ℤ))
    (hcop : Nat.Coprime r q) :
    Nat.gcd (m*r) (a+b*k).natAbs = m := by
  let g := Nat.gcd (m*r) (a+b*k).natAbs
  have hg₁ : g ∣ m*r := Nat.gcd_dvd_left _ _
  have hg₂ : (g : ℤ) ∣ a+b*k := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hg₃ : (g : ℤ) ∣ ((m*r : ℕ) : ℤ) := by exact_mod_cast hg₁
  have hd := dvd_norm_of_dvd_voltage hg₂ (dvd_trans hg₃ hroot)
  rw [hnorm] at hd
  have hgnorm : g ∣ m*q := by exact_mod_cast hd
  apply Nat.dvd_antisymm
  · have h := Nat.dvd_gcd hg₁ hgnorm
    simpa only [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one] using h
  · exact Nat.dvd_gcd (dvd_mul_right _ _) (Int.ofNat_dvd_left.mp hclosed)

/-- The number of repetitions needed to return to a starting vertex is
the full covering degree, also when the signed displacement is negative. -/
theorem voltage_addOrderOf_of_coprime_norm_quotient {m r q : ℕ} {a b k : ℤ}
    (hm : 0 < m) (hr : 0 < r)
    (hroot : ((m*r : ℕ) : ℤ) ∣ k^2+1) (hclosed : (m : ℤ) ∣ a+b*k)
    (hnorm : a^2+b^2 = ((m*q : ℕ) : ℤ)) (hcop : Nat.Coprime r q) :
    addOrderOf ((a+b*k : ℤ) : ZMod (m*r)) = r := by
  have hg := gcd_voltage_of_coprime_norm_quotient hroot hclosed hnorm hcop
  have habs := ZMod.addOrderOf_coe (a+b*k).natAbs (Nat.ne_of_gt (Nat.mul_pos hm hr))
  rw [hg, Nat.mul_div_cancel_left _ hm] at habs
  generalize hz : a+b*k = z at habs ⊢
  cases z with
  | ofNat z => simpa using habs
  | negSucc z =>
    change addOrderOf ((z + 1 : ℕ) : ZMod (m*r)) = r at habs
    rw [Int.cast_negSucc, addOrderOf_neg]
    exact habs

#print axioms gcd_voltage_of_coprime_norm_quotient
#print axioms voltage_addOrderOf_of_coprime_norm_quotient

end GillibertFairTraversal.GeneralizedPetersen.NormLift
