import FairBalancedGaussianOneVertexCharts
import FairGeneralizedPetersenRimEdges

/-! SOURCE ONLY. K=4T+1 has A-length2d+2, B-length2d+1.
Its last B index is2d (not2d-1); there is NO empty-B exception. -/
namespace GillibertFairTraversal.BalancedGaussianOne

def startLabel (T d : ℕ) : ℤ := 2*(T:ℤ)-1-2*d
def stepLabel (T : ℕ) : ℤ := 4*(T:ℤ)+1
def legA (T d q : ℕ) : ℤ := startLabel T d+q*(stepLabel T+1)
def legB (T d q : ℕ) : ℤ :=
  startLabel T d+2*d*(stepLabel T+1)+2-q*(stepLabel T-1)

theorem start_step_identity (T d : ℕ) :
    2*startLabel T d+4*d+3=stepLabel T := by
  dsimp [startLabel,stepLabel]
  ring

theorem legA_pair_index (T d q : ℕ) :
    legA T d q=2*coordA T d q+1 := by
  dsimp [legA,startLabel,stepLabel,coordA]
  ring

theorem legB_pair_index (T d q r : ℕ) (hr : q+r=2*d) :
    legB T d q=2*coordB T d r+1 := by
  have hh : (q:ℤ)+r=2*(d:ℤ) := by exact_mod_cast hr
  dsimp [legB,startLabel,stepLabel,coordB]
  nlinarith

theorem legA_inside (T d q : ℕ) :
    legA T d (q+1)-(legA T d q+1)=stepLabel T := by
  dsimp [legA]
  push_cast
  ring

theorem legA_to_legB (T d : ℕ) :
    legB T d 0-(legA T d (2*d+1)+1)= -stepLabel T := by
  dsimp [legA,legB]
  push_cast
  ring

theorem legB_inside (T d q : ℕ) :
    legB T d (q+1)-(legB T d q+1)= -stepLabel T := by
  dsimp [legB]
  push_cast
  ring

theorem legB_last (T d : ℕ) :
    legB T d (2*d)=startLabel T d+4*d+2 := by
  dsimp [legB]
  push_cast
  ring

theorem legB_to_negativeA (T d : ℕ) :
    -legA T d 0-(legB T d (2*d)+1)= -stepLabel T := by
  rw [legB_last]
  simp only [legA,Nat.cast_zero,zero_mul,add_zero]
  have hh := start_step_identity T d
  linarith

theorem negativeB_closes (T d : ℕ) :
    legA T d 0-(-legB T d (2*d)-1)=stepLabel T := by
  have hh := legB_to_negativeA T d
  linarith

theorem innerParameter_cast (T : ℕ) : (innerParameter T:ℤ)=stepLabel T := by
  unfold innerParameter stepLabel
  push_cast
  ring

theorem modulus_cast (T : ℕ) :
    (vertexModulus T:ℤ)=8*(T:ℤ)^2+4*T+1 := by
  unfold vertexModulus
  push_cast
  rw [pairCount_cast]
  unfold intPairCount
  ring

theorem balanced_norm_identity (T : ℕ) :
    2*vertexModulus T=(innerParameter T)^2+1 := by
  have hn := modulus_cast T
  have hk := innerParameter_cast T
  have he : 2*(vertexModulus T:ℤ)=(innerParameter T:ℤ)^2+1 := by
    dsimp [stepLabel] at hk
    nlinarith
  exact_mod_cast he

theorem actual_parameters (T : ℕ) (hT : 0 < T) :
    5 ≤ vertexModulus T ∧ 0 < innerParameter T ∧
      innerParameter T < vertexModulus T := by
  have ht : (1:ℤ) ≤ T := by
    have hh : (0:ℤ) < T := by exact_mod_cast hT
    omega
  have hn := modulus_cast T
  have hk := innerParameter_cast T
  dsimp [stepLabel] at hk
  have hs := sq_nonneg (T:ℤ)
  constructor
  · have hh : (5:ℤ) ≤ vertexModulus T := by nlinarith
    exact_mod_cast hh
  · constructor
    · have hh : (0:ℤ) < innerParameter T := by omega
      exact_mod_cast hh
    · have hh : (innerParameter T:ℤ) < vertexModulus T := by nlinarith
      exact_mod_cast hh

theorem inner_step_ne_zero (T : ℕ) (hT : 0 < T) :
    (innerParameter T : ZMod (vertexModulus T))≠0 := by
  letI : NeZero (vertexModulus T) := ⟨by have := (actual_parameters T hT).1; omega⟩
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (actual_parameters T hT).2.2,ZMod.val_zero] at hh
  have := (actual_parameters T hT).2.1
  omega

theorem actual_outer_pair (T : ℕ) (hT : 0 < T) (a : ℤ) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (false,(a : ZMod (vertexModulus T)))
      (false,((a+1 : ℤ) : ZMod (vertexModulus T))) := by
  simpa using GeneralizedPetersen.outer_adj (vertexModulus T) (innerParameter T)
    (by have := (actual_parameters T hT).1; omega) (a : ZMod (vertexModulus T))

theorem actual_inner_step (T : ℕ) (hT : 0 < T) (a : ℤ) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (true,(a : ZMod (vertexModulus T)))
      (true,((a+stepLabel T : ℤ) : ZMod (vertexModulus T))) := by
  have hc : ((stepLabel T : ℤ) : ZMod (vertexModulus T))=
      (innerParameter T : ZMod (vertexModulus T)) := by
    rw [← innerParameter_cast]
    norm_cast
  simpa only [Int.cast_add,hc] using
    GeneralizedPetersen.inner_adj (vertexModulus T) (innerParameter T)
      (inner_step_ne_zero T hT) (a : ZMod (vertexModulus T))

#print axioms legA_pair_index
#print axioms legB_pair_index
#print axioms legA_to_legB
#print axioms legB_to_negativeA
#print axioms negativeB_closes
#print axioms balanced_norm_identity
#print axioms actual_outer_pair
#print axioms actual_inner_step
end GillibertFairTraversal.BalancedGaussianOne
