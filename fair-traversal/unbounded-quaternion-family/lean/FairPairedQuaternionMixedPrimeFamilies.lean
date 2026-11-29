import FairPairedQuaternionLargePrimeComplete
import FairPairedQuaternionEvenSixUniform
import FairPairedQuaternionTwoThreeOdd
import FairPairedQuaternionTwoFiveOdd

namespace GillibertFairTraversal.QuaternionLargePrime
open QuaternionPrimitive

theorem all_parameters_at_three (r s j : Nat) :
    UniformFamily (size 3 r s) j (size_pos 3 r s (by decide)) := by
  by_cases h : j%2=0
  · exact QuaternionEvenSixUniform.uniform_all_even r s j h
  · exact QuaternionTwoThree.all_odd_parameters r s j (by omega)

theorem all_parameters_at_five (r s j : Nat) :
    UniformFamily (size 5 r s) j (size_pos 5 r s (by decide)) := by
  by_cases h : j%2=0
  · apply all_even_parameters _ _ _ _ _ (by decide) h
    refine ⟨by decide,fun d hd => ?_⟩
    have bound := Nat.le_of_dvd (by decide : 0<5) hd
    exact (by decide : ∀ k : Fin 6,k.val ∣ 5 → k.val=1 ∨ k.val=5) ⟨d,by omega⟩ hd
  · exact QuaternionTwoFive.all_odd_parameters r s j (by omega)

#print axioms all_parameters_at_three
#print axioms all_parameters_at_five
end GillibertFairTraversal.QuaternionLargePrime