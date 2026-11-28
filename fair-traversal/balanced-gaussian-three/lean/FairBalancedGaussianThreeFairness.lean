import FairBalancedGaussianAllSpokes
import FairGeneralizedPetersenAllSpokeFairness

/-! SOURCE ONLY, NOT CHECKED. The parameter is T>0, corresponding to
K=4T-1 and n=(K^2+1)/2. The actual HIGH, LOW, action and profiles are
constructed, with no HP, partition, orbit or Fair premise in this theorem.
The other odd congruence branch remains outside this first formal source. -/
namespace GillibertFairTraversal.BalancedGaussian

theorem vertexModulus_ge_five (T : ℕ) (hT : 0 < T) :
    5 ≤ vertexModulus T := by
  have ht : 1 ≤ T := by omega
  have hl : 1 ≤ 2*T-1 := by omega
  have hm := Nat.mul_le_mul ht hl
  unfold vertexModulus pairCount
  nlinarith

theorem balanced_step_square_neg_one (T : ℕ) (hT : 0 < T) :
    (innerParameter T : ZMod (vertexModulus T))^2= -1 := by
  have he := balanced_norm_identity T hT
  have hc : (2 : ZMod (vertexModulus T))*(vertexModulus T : ZMod (vertexModulus T))=
      (innerParameter T : ZMod (vertexModulus T))^2+1 := by
    have hh := congrArg (fun z : ℕ => (z : ZMod (vertexModulus T))) he
    push_cast at hh
    exact hh
  have hz : (innerParameter T : ZMod (vertexModulus T))^2+1=0 := by
    simpa only [ZMod.natCast_self,mul_zero] using hc.symm
  calc
    _ = ((innerParameter T : ZMod (vertexModulus T))^2+1)-1 := by ring
    _ = -1 := by rw [hz]; simp

theorem fair_balanced_gaussian_three (T : ℕ) (hT : 0 < T) :
    letI : NeZero (vertexModulus T) := ⟨by have := vertexModulus_ge_five T hT; omega⟩
    Fair (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)) := by
  classical
  letI : NeZero (vertexModulus T) := ⟨by have := vertexModulus_ge_five T hT; omega⟩
  obtain ⟨a,b,p,hp,hsp⟩ := exists_all_spoke_high T hT
  exact GeneralizedPetersen.SquareActions.fair_of_actual_all_spoke_high
    (vertexModulus T) (innerParameter T) (by have := vertexModulus_ge_five T hT; omega)
    (Or.inr (balanced_step_square_neg_one T hT)) p hp hsp

#print axioms vertexModulus_ge_five
#print axioms balanced_step_square_neg_one
#print axioms fair_balanced_gaussian_three
end GillibertFairTraversal.BalancedGaussian
