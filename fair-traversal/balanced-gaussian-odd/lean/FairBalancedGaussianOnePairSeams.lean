import FairBalancedGaussianOneCycleEvaluation

/-! SOURCE ONLY. The K=4T+1 successor cuts are 2d+2 and4d+3;
all eight cases below are distinct even at d=0 (B has one pair). -/
namespace GillibertFairTraversal.BalancedGaussianOne

def rawA (T d : ℕ) (p : ℤ) : ℤ := startLabel T d+p*(stepLabel T+1)
def rawB (T d : ℕ) (p : ℤ) : ℤ :=
  startLabel T d+2*d*(stepLabel T+1)+2-p*(stepLabel T-1)

def rawPairFirst (T d : ℕ) (p : ℤ) : ℤ :=
  if p  <  4*(d:ℤ)+3 then
    if p  <  2*(d:ℤ)+2 then rawA T d p else rawB T d (p-(2*d+2))
  else
    if p-(4*d+3)  <  2*(d:ℤ)+2 then -rawA T d (p-(4*d+3))
    else -rawB T d (p-(4*d+3)-(2*d+2))

def rawPairSecond (T d : ℕ) (p : ℤ) : ℤ :=
  rawPairFirst T d p+if p < 4*(d:ℤ)+3 then 1 else -1

def rawPairNext (d : ℕ) (p : ℤ) : ℤ :=
  if p+1 < 2*(4*(d:ℤ)+3) then p+1 else 0

theorem raw_pair_seam (T d : ℕ) (p : ℤ)
    (hp₀ : 0  <=  p) (hp₁ : p < 2*(4*(d:ℤ)+3)) :
    rawPairFirst T d (rawPairNext d p)-rawPairSecond T d p=stepLabel T ∨
    rawPairFirst T d (rawPairNext d p)-rawPairSecond T d p= -stepLabel T := by
  have hx := start_step_identity T d
  have hd : (0:ℤ)  <=  d := by positivity
  have hc : p < 2*(d:ℤ)+1 ∨ p=2*(d:ℤ)+1 ∨
      (2*(d:ℤ)+2 <= p ∧ p < 4*(d:ℤ)+2) ∨ p=4*(d:ℤ)+2 ∨
      (4*(d:ℤ)+3 <= p ∧ p < 6*(d:ℤ)+4) ∨ p=6*(d:ℤ)+4 ∨
      (6*(d:ℤ)+5 <= p ∧ p < 8*(d:ℤ)+5) ∨ p=8*(d:ℤ)+5 := by omega
  rcases hc with h | rfl | h | rfl | h | rfl | h | rfl <;>
    dsimp [rawPairNext,rawPairSecond,rawPairFirst,rawA,rawB] <;>
    split_ifs <;> (first | omega | left; nlinarith | right; nlinarith)

theorem actual_pair_seam_adj (T : ℕ) (hT : 0  <  T) (d : ℕ) (p : ℤ)
    (hp₀ : 0  <=  p) (hp₁ : p < 2*(4*(d:ℤ)+3)) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (true,((rawPairSecond T d p : ℤ) : ZMod (vertexModulus T)))
      (true,((rawPairFirst T d (rawPairNext d p) : ℤ) : ZMod (vertexModulus T))) := by
  rcases raw_pair_seam T d p hp₀ hp₁ with he | he
  · have hh : rawPairFirst T d (rawPairNext d p)=rawPairSecond T d p+stepLabel T := by
      linarith
    rw [hh]
    exact actual_inner_step T hT _
  · have hh : rawPairSecond T d p=rawPairFirst T d (rawPairNext d p)+stepLabel T := by
      linarith
    rw [hh]
    exact (actual_inner_step T hT _).symm

#print axioms raw_pair_seam
#print axioms actual_pair_seam_adj
end GillibertFairTraversal.BalancedGaussianOne
