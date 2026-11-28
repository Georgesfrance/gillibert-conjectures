import FairBalancedGaussianOneCycleEvaluation

/-! SOURCE ONLY. Natural mixed-radix coordinates for the actual order.
These isolate finite-order computation before any GP or word expansion. -/
namespace GillibertFairTraversal.BalancedGaussianOne

def localTagNumber (d : ℕ) : LocalPairIndex d → ℕ
  | Sum.inl q => q.val
  | Sum.inr q => (2*d+2)+(2*d-q.val)

theorem localTagNumber_lt (d : ℕ) (q : LocalPairIndex d) :
    localTagNumber d q < 4*d+3 := by
  cases q with
  | inl q => have hq := q.isLt; dsimp [localTagNumber]; omega
  | inr q => have hq := q.isLt; dsimp [localTagNumber]; omega

theorem cycleIndexOrder_inverse_val (d : ℕ) (q : LocalPairIndex d)
    (b : Bool) (j : Fin 4) :
    ((cycleIndexOrder d).symm ((q,b),j)).val =
      j.val+4*(localTagNumber d q+(4*d+3)*(if b then 1 else 0)) := by
  cases q with
  | inl q => cases b <;> rfl
  | inr q =>
    cases b
    · change j.val+4*((2*d+2)+(Fin.rev q).val) = _
      simp only [Fin.val_rev,localTagNumber,Bool.false_eq_true,ite_false,mul_zero,add_zero]
      omega
    · change j.val+4*((2*d+2)+(Fin.rev q).val+(4*d+3)*1) = _
      simp only [Fin.val_rev,localTagNumber,ite_true,mul_one]
      omega

theorem cycleIndexOrder_inverse_div_mod (d : ℕ) (q : LocalPairIndex d)
    (b : Bool) (j : Fin 4) :
    ((cycleIndexOrder d).symm ((q,b),j)).val / 4 =
        localTagNumber d q+(4*d+3)*(if b then 1 else 0) ∧
      ((cycleIndexOrder d).symm ((q,b),j)).val % 4 = j.val := by
  rw [cycleIndexOrder_inverse_val]
  have hj := j.isLt
  constructor <;> omega

#print axioms cycleIndexOrder_inverse_val
#print axioms cycleIndexOrder_inverse_div_mod
end GillibertFairTraversal.BalancedGaussianOne
