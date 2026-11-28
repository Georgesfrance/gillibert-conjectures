import FairGPFromGridPeriod
import FairGP17UniversalSeed
import FairGeneralizedPetersenSign

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift

private theorem fair_step_four (r k : ℕ) [NeZero (17*r)] (hr : Odd r)
    (hroot : (k : ZMod (17*r))^2 = -1) (hfour : (k : ZMod 17)=4) :
    Fair (graph (17*r) k) := by
  have hrpos : 0 < r := by obtain ⟨t,ht⟩ := hr; omega
  have hroot' : ((17*r : ℕ) : ℤ) ∣ (k : ℤ)^2+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hroot]
    simp
  have hclosed : (17 : ℤ) ∣ 10+6*(k : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hfour]
    decide
  have hcop : Nat.Coprime r 8 := by
    simpa using hr.coprime_two_right.pow_right 3
  apply fair_from_grid_period (m:=17) (r:=r) (k:=k) (k₀:=4) (q:=8)
    (a:=10) (b:=6) (by decide) hrpos hfour hroot' hclosed (by decide)
    hcop GP17UniversalSeed.pos GP17UniversalSeed.vertex_injective
    GP17UniversalSeed.pos_zero GP17UniversalSeed.pos_last GP17UniversalSeed.steps rfl
  decide +kernel

/-- Both roots modulo 17 are covered, with no path or profile premise
on the lifted graph. -/
theorem fair_multiples_of_seventeen (r k : ℕ) [NeZero (17*r)] (hr : Odd r)
    (hroot : (k : ZMod (17*r))^2 = -1) :
    Fair (graph (17*r) k) := by
  let π : ZMod (17*r) →+* ZMod 17 := ZMod.castHom (dvd_mul_right 17 r) _
  have hsmall : (k : ZMod 17)^2 = -1 := by
    simpa only [map_pow,map_natCast,map_neg,map_one] using congrArg π hroot
  have roots : ∀ x : ZMod 17, x^2 = -1 → x=4 ∨ x= -4 := by decide +kernel
  rcases roots _ hsmall with h | h
  · exact fair_step_four r k hr hroot h
  · let l := (-(k : ZMod (17*r))).val
    have hl : (l : ZMod (17*r)) = -(k : ZMod (17*r)) := ZMod.natCast_zmod_val _
    have hlsmall : (l : ZMod 17) = 4 := by
      have hv := congrArg π hl
      simpa only [map_natCast,map_neg,h,neg_neg] using hv
    have hlsq : (l : ZMod (17*r))^2 = -1 := by rw [hl,neg_sq,hroot]
    have heq : graph (17*r) k = graph (17*r) l := by
      ext x y
      exact (adjacency_opposite_step_iff (17*r) k l hl x y).symm
    rw [heq]
    exact fair_step_four r l hr hlsq hlsmall

#print axioms fair_multiples_of_seventeen
end GillibertFairTraversal.GeneralizedPetersen.NormLift
