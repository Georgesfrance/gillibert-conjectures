import FairBalancedGaussianOneAllSpokes
import FairGeneralizedPetersenAllSpokeFairness

/-! SOURCE ONLY, NOT CHECKED. Separate K=4T+1 branch, T>0.
The final uses the actual constructed HIGH and verified generic LOW
through the conditional assembler. No HIGH/profile/partition is a premise.
Its new action/classes and all new balanced sources are not yet checked. -/
namespace GillibertFairTraversal.BalancedGaussianOne

theorem balanced_norm_formula (T : ℕ) :
    vertexModulus T=((innerParameter T)^2+1)/2 := by
  have he := balanced_norm_identity T
  omega

theorem balanced_step_square_neg_one (T : ℕ) :
    (innerParameter T : ZMod (vertexModulus T))^2= -1 := by
  have hc := congrArg (fun q : ℕ => (q : ZMod (vertexModulus T)))
    (balanced_norm_identity T)
  push_cast at hc
  have hz : (innerParameter T : ZMod (vertexModulus T))^2+1=0 := by
    simpa only [ZMod.natCast_self,mul_zero] using hc.symm
  calc
    _ = ((innerParameter T : ZMod (vertexModulus T))^2+1)-1 := by ring
    _ = -1 := by rw [hz]; simp

theorem fair_balanced_gaussian_one (T : ℕ) (hT : 0 < T) :
    letI : NeZero (vertexModulus T) := ⟨by have := (actual_parameters T hT).1; omega⟩
    Fair (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)) := by
  classical
  letI : NeZero (vertexModulus T) := ⟨by have := (actual_parameters T hT).1; omega⟩
  obtain ⟨a,b,p,hp,hsp⟩ := exists_all_spoke_high T hT
  exact GeneralizedPetersen.SquareActions.fair_of_actual_all_spoke_high
    (vertexModulus T) (innerParameter T) (by have := (actual_parameters T hT).1; omega)
    (Or.inr (balanced_step_square_neg_one T)) p hp hsp

#print axioms balanced_norm_formula
#print axioms balanced_step_square_neg_one
#print axioms fair_balanced_gaussian_one
end GillibertFairTraversal.BalancedGaussianOne
