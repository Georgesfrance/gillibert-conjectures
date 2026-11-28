import FairGPFromGridPeriod
import FairGP25UniversalSeed
import FairGeneralizedPetersenSign

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift

private theorem fair_step_seven (r k : ℕ) [NeZero (25*r)] (hr : Odd r)
    (hroot : (k : ZMod (25*r))^2 = -1) (hseven : (k : ZMod 25)=7) :
    Fair (graph (25*r) k) := by
  have hrpos : 0 < r := by obtain ⟨t,ht⟩ := hr; omega
  have hroot' : ((25*r : ℕ) : ℤ) ∣ (k : ℤ)^2+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hroot]
    simp
  have hclosed : (25 : ℤ) ∣ 2+14*(k : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hseven]
    decide
  have hcop : Nat.Coprime r 8 := by
    simpa using hr.coprime_two_right.pow_right 3
  apply fair_from_grid_period (m:=25) (r:=r) (k:=k) (k₀:=7) (q:=8)
    (a:=2) (b:=14) (by decide) hrpos hseven hroot' hclosed (by decide)
    hcop GP25UniversalSeed.pos GP25UniversalSeed.vertex_injective
    rfl rfl GP25UniversalSeed.steps rfl
  decide +kernel

/-- Both roots modulo 25 are covered, with no path or profile premise
on the lifted graph. -/
theorem fair_multiples_of_twenty_five (r k : ℕ) [NeZero (25*r)] (hr : Odd r)
    (hroot : (k : ZMod (25*r))^2 = -1) :
    Fair (graph (25*r) k) := by
  let π : ZMod (25*r) →+* ZMod 25 := ZMod.castHom (dvd_mul_right 25 r) _
  have hsmall : (k : ZMod 25)^2 = -1 := by
    simpa only [map_pow,map_natCast,map_neg,map_one] using congrArg π hroot
  have roots : ∀ x : ZMod 25, x^2 = -1 → x=7 ∨ x= -7 := by decide +kernel
  rcases roots _ hsmall with h | h
  · exact fair_step_seven r k hr hroot h
  · let l := (-(k : ZMod (25*r))).val
    have hl : (l : ZMod (25*r)) = -(k : ZMod (25*r)) := ZMod.natCast_zmod_val _
    have hlsmall : (l : ZMod 25) = 7 := by
      have hv := congrArg π hl
      simpa only [map_natCast,map_neg,h,neg_neg] using hv
    have hlsq : (l : ZMod (25*r))^2 = -1 := by rw [hl,neg_sq,hroot]
    have heq : graph (25*r) k = graph (25*r) l := by
      ext x y
      exact (adjacency_opposite_step_iff (25*r) k l hl x y).symm
    rw [heq]
    exact fair_step_seven r l hr hlsq hlsmall

#print axioms fair_multiples_of_twenty_five
end GillibertFairTraversal.GeneralizedPetersen.NormLift
