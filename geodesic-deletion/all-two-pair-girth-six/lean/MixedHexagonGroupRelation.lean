import Mathlib.Algebra.Group.Basic

namespace GillibertGeodesicDeletion

/-- A mixed-sign alternating hexagon relation is incompatible with a
noninvolutive oriented factor step. This is a group identity only. -/
theorem mixed_hexagon_relation_forces_involution
    {H : Type*} [Group H] (m f : H) (hm : m*m = 1)
    (hrel : m*f*m*f*m*f⁻¹ = 1) : f*f = 1 := by
  have hcancel (x : H) : m*(m*x) = x := by
    rw [← mul_assoc, hm, one_mul]
  have h0 : m*f*m*f*m = f := mul_inv_eq_one.mp hrel
  have hc : m*f*m = f*m*f⁻¹ := by
    have hh := congrArg (fun z => z*(m*f⁻¹)) h0
    simpa only [mul_assoc, hcancel, mul_inv_cancel, mul_one] using hh
  have hsq : (m*f*m)*(m*f*m) = 1 := by
    simp only [hc, mul_assoc, inv_mul_cancel_left, hcancel, mul_inv_cancel]
  have hh := congrArg (fun z => m*z*m) hsq
  simpa only [mul_assoc, hcancel, hm, mul_one, one_mul] using hh

#print axioms mixed_hexagon_relation_forces_involution
end GillibertGeodesicDeletion
