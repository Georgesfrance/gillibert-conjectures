import FairBalancedGaussianPairCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-! SOURCE ONLY: cardinality is proved, not assumed in the future Equiv. -/
namespace GillibertFairTraversal.BalancedGaussian
open scoped BigOperators

theorem pair_sum_polynomial (T : ℕ) :
    (∑ d ∈ Finset.range T,(8*d+2))+2*T=4*T*T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      nlinarith

theorem pairIndex_card (T : ℕ) (hT : 0 < T) :
    Fintype.card (PairIndex T)=pairCount T := by
  have hsum : Fintype.card (PairIndex T)=∑ d ∈ Finset.range T,(8*d+2) := by
    calc
      Fintype.card (PairIndex T) = ∑ d : Fin T,(8*d.val+2) := by
        simp only [PairIndex,Fintype.card_sigma,Fintype.card_prod,
          Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
        apply Finset.sum_congr rfl
        intro d hd
        ring
      _ = _ := Fin.sum_univ_eq_sum_range (fun d : ℕ => 8*d+2) T
  have hpoly := pair_sum_polynomial T
  have hs : (2*T-1)+1=2*T := by omega
  have hm := congrArg (fun z : ℕ => 2*T*z) hs
  unfold pairCount
  rw [hsum]
  nlinarith

#print axioms pair_sum_polynomial
#print axioms pairIndex_card
end GillibertFairTraversal.BalancedGaussian
