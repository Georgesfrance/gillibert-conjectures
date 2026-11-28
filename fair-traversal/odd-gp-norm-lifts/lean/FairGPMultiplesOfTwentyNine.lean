import FairGPFromGridPeriod
import FairGP29UniversalSeed
import FairGeneralizedPetersenSign

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift

private theorem fair_step_twelve (r k : ℕ) [NeZero (29*r)] (hr : Odd r)
    (hroot : (k : ZMod (29*r))^2 = -1) (htwelve : (k : ZMod 29)=12) :
    Fair (graph (29*r) k) := by
  have hrpos : 0 < r := by obtain ⟨t,ht⟩ := hr; omega
  have hroot' : ((29*r : ℕ) : ℤ) ∣ (k : ℤ)^2+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hroot]
    simp
  have hclosed : (29 : ℤ) ∣ (-14)+6*(k : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [htwelve]
    decide
  have hcop : Nat.Coprime r 8 := by
    simpa using hr.coprime_two_right.pow_right 3
  apply fair_from_grid_period (m:=29) (r:=r) (k:=k) (k₀:=12) (q:=8)
    (a:=-14) (b:=6) (by decide) hrpos htwelve hroot' hclosed (by decide)
    hcop GP29UniversalSeed.pos GP29UniversalSeed.vertex_injective
    rfl rfl GP29UniversalSeed.steps rfl
  decide +kernel

/-- Both roots modulo 29 are covered, with no path or profile premise
on the lifted graph. -/
theorem fair_multiples_of_twenty_nine (r k : ℕ) [NeZero (29*r)] (hr : Odd r)
    (hroot : (k : ZMod (29*r))^2 = -1) :
    Fair (graph (29*r) k) := by
  let π : ZMod (29*r) →+* ZMod 29 := ZMod.castHom (dvd_mul_right 29 r) _
  have hsmall : (k : ZMod 29)^2 = -1 := by
    simpa only [map_pow,map_natCast,map_neg,map_one] using congrArg π hroot
  have roots : ∀ x : ZMod 29, x^2 = -1 → x=12 ∨ x= -12 := by decide +kernel
  rcases roots _ hsmall with h | h
  · exact fair_step_twelve r k hr hroot h
  · let l := (-(k : ZMod (29*r))).val
    have hl : (l : ZMod (29*r)) = -(k : ZMod (29*r)) := ZMod.natCast_zmod_val _
    have hlsmall : (l : ZMod 29) = 12 := by
      have hv := congrArg π hl
      simpa only [map_natCast,map_neg,h,neg_neg] using hv
    have hlsq : (l : ZMod (29*r))^2 = -1 := by rw [hl,neg_sq,hroot]
    have heq : graph (29*r) k = graph (29*r) l := by
      ext x y
      exact (adjacency_opposite_step_iff (29*r) k l hl x y).symm
    rw [heq]
    exact fair_step_twelve r l hr hlsq hlsmall

#print axioms fair_multiples_of_twenty_nine
end GillibertFairTraversal.GeneralizedPetersen.NormLift
