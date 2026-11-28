import FairBalancedGaussianVertexCharts

/-! SOURCE ONLY. Integer four-leg words and all true GP seams.
The outer-pair partition is proved separately by pairEquiv. -/
namespace GillibertFairTraversal.BalancedGaussian

def startLabel (T d : ℕ) : ℤ := 2*(T:ℤ)-1-2*d
def stepLabel (T : ℕ) : ℤ := 4*(T:ℤ)-1
def legA (T d q : ℕ) : ℤ := startLabel T d+q*(stepLabel T+1)
def legB (T d q : ℕ) : ℤ :=
  startLabel T d+2*d*(stepLabel T+1)+1-stepLabel T-q*(stepLabel T-1)

theorem start_step_identity (T d : ℕ) :
    2*startLabel T d+4*d+1=stepLabel T := by
  dsimp [startLabel,stepLabel]
  ring

theorem legA_pair_index (T d q : ℕ) :
    legA T d q=2*coordA T d q+1 := by
  dsimp [legA,startLabel,stepLabel,coordA]
  ring

theorem legB_pair_index (T d q r : ℕ) (hr : q+r+1=2*d) :
    legB T d q=2*coordB T d r+1 := by
  have hh : (q:ℤ)+r+1=2*(d:ℤ) := by exact_mod_cast hr
  dsimp [legB,startLabel,stepLabel,coordB]
  nlinarith

theorem legA_inside (T d q : ℕ) :
    legA T d (q+1)-(legA T d q+1)=stepLabel T := by
  dsimp [legA]
  push_cast
  ring

theorem legA_to_legB (T d : ℕ) :
    legB T d 0-(legA T d (2*d)+1)= -stepLabel T := by
  dsimp [legA,legB]
  push_cast
  ring

theorem legB_inside (T d q : ℕ) :
    legB T d (q+1)-(legB T d q+1)= -stepLabel T := by
  dsimp [legB]
  push_cast
  ring

theorem legB_last (T d : ℕ) (hd : 0 < d) :
    legB T d (2*d-1)=startLabel T d+4*d := by
  have hh : ((2*d-1:ℕ):ℤ)=2*(d:ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  dsimp [legB]
  rw [hh]
  ring

theorem legB_to_negativeA (T d : ℕ) (hd : 0 < d) :
    -legA T d 0-(legB T d (2*d-1)+1)= -stepLabel T := by
  rw [legB_last T d hd]
  simp only [legA,Nat.cast_zero,zero_mul,add_zero]
  have hh := start_step_identity T d
  linarith

theorem emptyB_seam (T : ℕ) :
    -legA T 0 0-(legA T 0 0+1)= -stepLabel T := by
  dsimp [legA,startLabel,stepLabel]
  ring

theorem innerParameter_cast (T : ℕ) (hT : 0 < T) :
    (innerParameter T:ℤ)=stepLabel T := by
  unfold innerParameter stepLabel
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem modulus_cast (T : ℕ) (hT : 0 < T) :
    (vertexModulus T:ℤ)=8*(T:ℤ)^2-4*T+1 := by
  unfold vertexModulus
  push_cast
  rw [pairCount_cast T hT]
  unfold intPairCount
  ring

theorem actual_parameters (T : ℕ) (hT : 0 < T) :
    3 ≤ vertexModulus T ∧ 0 < innerParameter T ∧
      innerParameter T < vertexModulus T := by
  have ht : (1:ℤ) ≤ T := by
    have hh : (0:ℤ) < T := by exact_mod_cast hT
    omega
  have hn := modulus_cast T hT
  have hk := innerParameter_cast T hT
  have hprod : (0:ℤ) ≤ (T:ℤ)*((T:ℤ)-1) := mul_nonneg (by omega) (by omega)
  dsimp [stepLabel] at hk
  constructor
  · have hh : (3:ℤ) ≤ vertexModulus T := by nlinarith
    exact_mod_cast hh
  · constructor
    · have hh : (0:ℤ) < innerParameter T := by omega
      exact_mod_cast hh
    · have hh : (innerParameter T:ℤ) < vertexModulus T := by nlinarith
      exact_mod_cast hh

theorem balanced_norm_identity (T : ℕ) (hT : 0 < T) :
    2*vertexModulus T=(innerParameter T)^2+1 := by
  have hn := modulus_cast T hT
  have hk := innerParameter_cast T hT
  have he : (2*(vertexModulus T:ℤ))=(innerParameter T:ℤ)^2+1 := by
    dsimp [stepLabel] at hk
    nlinarith
  exact_mod_cast he

theorem balanced_norm_formula (T : ℕ) (hT : 0 < T) :
    vertexModulus T=((innerParameter T)^2+1)/2 := by
  have he := balanced_norm_identity T hT
  omega

theorem inner_step_ne_zero (T : ℕ) (hT : 0 < T) :
    (innerParameter T : ZMod (vertexModulus T))≠0 := by
  letI : NeZero (vertexModulus T) := ⟨by have := (actual_parameters T hT).1; omega⟩
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (actual_parameters T hT).2.2,
    ZMod.val_zero] at hh
  have := (actual_parameters T hT).2.1
  omega

theorem actual_outer_pair (T : ℕ) (hT : 0 < T) (a : ℤ) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (false,(a : ZMod (vertexModulus T)))
      (false,((a+1 : ℤ) : ZMod (vertexModulus T))) := by
  simpa using GeneralizedPetersen.outer_adj (vertexModulus T) (innerParameter T)
    (actual_parameters T hT).1 (a : ZMod (vertexModulus T))

theorem actual_inner_step (T : ℕ) (hT : 0 < T) (a : ℤ) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (true,(a : ZMod (vertexModulus T)))
      (true,((a+stepLabel T : ℤ) : ZMod (vertexModulus T))) := by
  have hc : ((stepLabel T : ℤ) : ZMod (vertexModulus T))=
      (innerParameter T : ZMod (vertexModulus T)) := by
    rw [← innerParameter_cast T hT]
    norm_cast
  simpa only [Int.cast_add,hc] using
    GeneralizedPetersen.inner_adj (vertexModulus T) (innerParameter T)
      (inner_step_ne_zero T hT) (a : ZMod (vertexModulus T))

#print axioms legA_pair_index
#print axioms legB_pair_index
#print axioms legA_to_legB
#print axioms legB_to_negativeA
#print axioms actual_outer_pair
#print axioms actual_inner_step
#print axioms balanced_norm_identity
#print axioms balanced_norm_formula
end GillibertFairTraversal.BalancedGaussian
