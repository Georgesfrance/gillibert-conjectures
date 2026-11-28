import Mathlib.Algebra.Group.Basic

namespace GillibertGeodesicDeletion

/-- A mixed alternating hexagon on three involutions supplies a second
closed six-letter word containing the two nonmatching generators consecutively.
This is only a group identity; no claim that the word is a graph cycle is made. -/
theorem mixed_involution_hexagon_supplies_factor_turn_relation
    {H : Type*} [Group H] (m f g : H)
    (hm : m * m = 1) (hf : f * f = 1) (hg : g * g = 1)
    (hrel : m * f * m * f * m * g = 1) :
    (m * f * g) * (m * f * g) = 1 := by
  have hmcancel (x : H) : m * (m * x) = x := by
    rw [← mul_assoc, hm, one_mul]
  have hfcancel (x : H) : f * (f * x) = x := by
    rw [← mul_assoc, hf, one_mul]
  have hgeq : g = m * f * m * f * m := by
    have hh := congrArg (fun z => z * g) hrel
    simpa only [mul_assoc, hg, mul_one, one_mul] using hh.symm
  rw [hgeq]
  simp only [mul_assoc, hmcancel, hfcancel, hm]

#print axioms mixed_involution_hexagon_supplies_factor_turn_relation
end GillibertGeodesicDeletion
