import Init

namespace GillibertFairTraversal.PairedPhysicalLift

/-- Multiplicities for the C and E paths, followed by the two ways of
opening the low B cycle. The three weighted colour totals coincide. -/
theorem primitive_CEB_profile_mix (m : Int) (hm : 1 ≤ m) :
    let c := (12*m-1)*(2*m)
    let e := (12*m-1)*(14*m+1)
    let b := 48*m*m-10*m-1
    0<c ∧ 0<e ∧ 0<b ∧
    c*(22*m) + e*(14*m) + b*(18*m-1) + b*(18*m) =
      c*(18*m) + e*(18*m-1) + b*(12*m) + b*(12*m) ∧
    c*(18*m) + e*(18*m-1) + b*(12*m) + b*(12*m) =
      c*(8*m-1) + e*(16*m) + b*(18*m) + b*(18*m-1) := by
  dsimp only
  have sq : 0 ≤ (m-1)*(m-1) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨Int.mul_pos (by omega) (by omega),Int.mul_pos (by omega) (by omega),?_,?_,?_⟩
  all_goals grind

#print axioms primitive_CEB_profile_mix

/-- When the low factor has d components, opening and joining all of
them changes the profiles of both B paths. Use the resulting counts. -/
theorem component_CEB_profile_mix (m d : Int) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ 2*m) :
    let c := (12*m-3*d+2)*(2*m)
    let e := (12*m-3*d+2)*(14*m+1)
    let b := 48*m*m-10*m-1
    0<c ∧ 0<e ∧ 0<b ∧
    c*(22*m) + e*(14*m) + b*(18*m) + b*(18*m-d) =
      c*(18*m) + e*(18*m-1) + 2*b*(12*m+d-1) ∧
    c*(18*m) + e*(18*m-1) + 2*b*(12*m+d-1) =
      c*(8*m-1) + e*(16*m) + b*(18*m-d) + b*(18*m) := by
  dsimp only
  have sq : 0 ≤ (m-1)*(m-1) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨Int.mul_pos (by omega) (by omega),Int.mul_pos (by omega) (by omega),?_,?_,?_⟩
  all_goals grind

#print axioms component_CEB_profile_mix
end GillibertFairTraversal.PairedPhysicalLift
