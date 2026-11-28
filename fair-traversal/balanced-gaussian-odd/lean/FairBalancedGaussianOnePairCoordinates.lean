import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! SOURCE ONLY, K=4T+1 branch. This is a separate actual index type;
no Lean verification of either balanced branch is asserted. -/
namespace GillibertFairTraversal.BalancedGaussianOne
open scoped BigOperators

abbrev PairIndex (T : ℕ) :=
  Σ d : Fin T, (Fin (2*d.val+2) ⊕ Fin (2*d.val+1)) × Bool

def pairCount (T : ℕ) : ℕ := 2*T*(2*T+1)
def intPairCount (T : ℕ) : ℤ := 2*(T:ℤ)*(2*T+1)
def coordA (T d q : ℕ) : ℤ := (T:ℤ)-1-d+(2*T+1)*q
def coordB (T d q : ℕ) : ℤ := (T:ℤ)+d+2*T*q

theorem pairCount_cast (T : ℕ) : (pairCount T:ℤ)=intPairCount T := by
  unfold pairCount intPairCount
  push_cast
  ring

theorem coordA_bounds (T : ℕ) (hT : 0 < T) (d : Fin T)
    (q : Fin (2*d.val+2)) :
    0 ≤ coordA T d.val q.val ∧ coordA T d.val q.val < intPairCount T := by
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) ≤ (T:ℤ)-1 := by
    have hh : (d.val:ℤ) < T := by exact_mod_cast d.isLt
    omega
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ)+1 := by
    have hh : q.val ≤ 2*d.val+1 := by omega
    exact_mod_cast hh
  have hqmul := mul_le_mul_of_nonneg_left hq (by omega : (0:ℤ) ≤ 2*T+1)
  have hdmul := mul_le_mul_of_nonneg_left hd (by omega : (0:ℤ) ≤ 4*T+1)
  have hprod : (0:ℤ) ≤ (2*T+1)*(q.val:ℤ) := by positivity
  dsimp [coordA,intPairCount]
  constructor <;> nlinarith

theorem coordB_bounds (T : ℕ) (hT : 0 < T) (d : Fin T)
    (q : Fin (2*d.val+1)) :
    0 ≤ coordB T d.val q.val ∧ coordB T d.val q.val < intPairCount T := by
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) ≤ (T:ℤ)-1 := by
    have hh : (d.val:ℤ) < T := by exact_mod_cast d.isLt
    omega
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ) := by
    have hh : q.val ≤ 2*d.val := by omega
    exact_mod_cast hh
  have hqmul := mul_le_mul_of_nonneg_left hq (by omega : (0:ℤ) ≤ 2*T)
  have hdmul := mul_le_mul_of_nonneg_left hd (by omega : (0:ℤ) ≤ 4*T+1)
  have hprod : (0:ℤ) ≤ 2*T*q.val := by positivity
  dsimp [coordB,intPairCount]
  constructor <;> nlinarith

def basePairCoord (T : ℕ) (i : PairIndex T) : ℤ :=
  match i.2.1 with
  | Sum.inl q => coordA T i.1.val q.val
  | Sum.inr q => coordB T i.1.val q.val

def signedPairCoord (T : ℕ) (i : PairIndex T) : ℤ :=
  if i.2.2 then intPairCount T-1-basePairCoord T i else basePairCoord T i

theorem signedPairCoord_bounds (T : ℕ) (hT : 0 < T) (i : PairIndex T) :
    0 ≤ signedPairCoord T i ∧ signedPairCoord T i < intPairCount T := by
  have hb : 0 ≤ basePairCoord T i ∧ basePairCoord T i < intPairCount T := by
    rcases i with ⟨d,q,b⟩
    cases q with
    | inl q => exact coordA_bounds T hT d q
    | inr q => exact coordB_bounds T hT d q
  unfold signedPairCoord
  split_ifs <;> omega

def pairMap (T : ℕ) (hT : 0 < T) (i : PairIndex T) : Fin (pairCount T) :=
  ⟨(signedPairCoord T i).toNat,by
    have hb := signedPairCoord_bounds T hT i
    have hm := pairCount_cast T
    omega⟩

@[simp] theorem pairMap_val (T : ℕ) (hT : 0 < T) (i : PairIndex T) :
    (pairMap T hT i).val=(signedPairCoord T i).toNat := rfl

theorem pair_sum_polynomial (T : ℕ) :
    (∑ d ∈ Finset.range T,(8*d+6))=4*T*T+2*T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ,ih]; ring

theorem pairIndex_card (T : ℕ) : Fintype.card (PairIndex T)=pairCount T := by
  calc
    Fintype.card (PairIndex T) = ∑ d : Fin T,(8*d.val+6) := by
      simp only [PairIndex,Fintype.card_sigma,Fintype.card_prod,Fintype.card_sum,
        Fintype.card_fin,Fintype.card_bool]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = ∑ d ∈ Finset.range T,(8*d+6) :=
      Fin.sum_univ_eq_sum_range (fun d : ℕ => 8*d+6) T
    _ = 4*T*T+2*T := pair_sum_polynomial T
    _ = pairCount T := by unfold pairCount; ring

#print axioms coordA_bounds
#print axioms coordB_bounds
#print axioms signedPairCoord_bounds
#print axioms pairIndex_card
end GillibertFairTraversal.BalancedGaussianOne
