import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! SOURCE ONLY: exact coordinates of the balanced Gaussian outer pairs.
The next module must prove injectivity and cardinal equality before
constructing the actual Equiv; no partition is assumed as a premise. -/
namespace GillibertFairTraversal.BalancedGaussian

abbrev PairIndex (T : ℕ) :=
  Σ d : Fin T, (Fin (2*d.val+1) ⊕ Fin (2*d.val)) × Bool

def pairCount (T : ℕ) : ℕ := 2*T*(2*T-1)

def coordA (T d q : ℕ) : ℤ := (T:ℤ)-1-d+2*T*q
def coordB (T d q : ℕ) : ℤ := (T:ℤ)-1+d+(2*T-1)*q
def intPairCount (T : ℕ) : ℤ := 2*(T:ℤ)*(2*T-1)

theorem pairCount_cast (T : ℕ) (hT : 0 < T) :
    (pairCount T : ℤ)=intPairCount T := by
  have hs : 1 ≤ 2*T := by omega
  simp only [pairCount,intPairCount,Nat.cast_mul,Nat.cast_ofNat]
  rw [Nat.cast_sub hs]
  push_cast
  ring

theorem coordA_bounds (T : ℕ) (hT : 0 < T) (d : Fin T)
    (q : Fin (2*d.val+1)) :
    0 ≤ coordA T d.val q.val ∧ coordA T d.val q.val < intPairCount T := by
  have ht : (1:ℤ) ≤ T := by
    have hh : (0:ℤ) < T := by exact_mod_cast hT
    omega
  have hd : (d.val:ℤ) ≤ (T:ℤ)-1 := by
    have hh : (d.val:ℤ) < T := by exact_mod_cast d.isLt
    omega
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ) := by
    have hh : q.val ≤ 2*d.val := by omega
    exact_mod_cast hh
  have hqmul := mul_le_mul_of_nonneg_left hq (by omega : (0:ℤ) ≤ 2*T)
  have hdmul := mul_le_mul_of_nonneg_left hd (by omega : (0:ℤ) ≤ 4*T-1)
  have hprod : (0:ℤ) ≤ 2*T*q.val := by positivity
  dsimp [coordA,intPairCount]
  constructor <;> nlinarith

theorem coordB_bounds (T : ℕ) (hT : 0 < T) (d : Fin T)
    (q : Fin (2*d.val)) :
    0 ≤ coordB T d.val q.val ∧ coordB T d.val q.val < intPairCount T := by
  have ht : (1:ℤ) ≤ T := by
    have hh : (0:ℤ) < T := by exact_mod_cast hT
    omega
  have hd : (d.val:ℤ) ≤ (T:ℤ)-1 := by
    have hh : (d.val:ℤ) < T := by exact_mod_cast d.isLt
    omega
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ)-1 := by
    have hh : (q.val:ℤ) < 2*(d.val:ℤ) := by exact_mod_cast q.isLt
    omega
  have hqmul := mul_le_mul_of_nonneg_left hq (by omega : (0:ℤ) ≤ 2*T-1)
  have hdmul := mul_le_mul_of_nonneg_left hd (by omega : (0:ℤ) ≤ 4*T-1)
  have hprod : (0:ℤ) ≤ (2*T-1)*(q.val:ℤ) :=
    mul_nonneg (by omega) (by positivity)
  dsimp [coordB,intPairCount]
  constructor <;> nlinarith

def basePairCoord (T : ℕ) (i : PairIndex T) : ℤ :=
  match i.2.1 with
  | Sum.inl q => coordA T i.1.val q.val
  | Sum.inr q => coordB T i.1.val q.val

def signedPairCoord (T : ℕ) (i : PairIndex T) : ℤ :=
  if i.2.2 then intPairCount T-1-basePairCoord T i else basePairCoord T i

theorem basePairCoord_bounds (T : ℕ) (hT : 0 < T) (i : PairIndex T) :
    0 ≤ basePairCoord T i ∧ basePairCoord T i < intPairCount T := by
  rcases i with ⟨d,q,b⟩
  cases q with
  | inl q => exact coordA_bounds T hT d q
  | inr q => exact coordB_bounds T hT d q

theorem signedPairCoord_bounds (T : ℕ) (hT : 0 < T) (i : PairIndex T) :
    0 ≤ signedPairCoord T i ∧ signedPairCoord T i < intPairCount T := by
  have hb := basePairCoord_bounds T hT i
  unfold signedPairCoord
  split_ifs <;> omega

def pairMap (T : ℕ) (hT : 0 < T) (i : PairIndex T) : Fin (pairCount T) :=
  ⟨(signedPairCoord T i).toNat,by
    have hb := signedPairCoord_bounds T hT i
    have hm := pairCount_cast T hT
    omega⟩

@[simp] theorem pairMap_val (T : ℕ) (hT : 0 < T) (i : PairIndex T) :
    (pairMap T hT i).val=(signedPairCoord T i).toNat := rfl

#print axioms coordA_bounds
#print axioms coordB_bounds
#print axioms signedPairCoord_bounds
#print axioms pairMap
end GillibertFairTraversal.BalancedGaussian
