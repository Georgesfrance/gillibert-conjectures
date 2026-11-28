import FairTwoByTwoNaturalMix
import Mathlib.Tactic.Ring

/-! SOURCE ONLY. The six positive integer repetitions are constructed
from the natural two-by-two mix. LOWs have the same weight. -/
namespace GillibertFairTraversal.DihedralTwoCycle

def highWeightScale (m : ℕ) := m*(2*m-2)
def lowWeight (m D : ℕ) := m*(2*m+1)*D
def classTarget (m D : ℕ) := (2*m-1)*(4*m-1)*D

theorem six_scalar_balances (m D : ℕ) (hm : 2 ≤ m) :
    highWeightScale m*((2*m-1)*D)+lowWeight m D*(2*m-1)=m*classTarget m D ∧
    highWeightScale m*(2*m*(4*D))+2*lowWeight m D=2*m*classTarget m D := by
  let d := m-2
  have hd : m=d+2 := by omega
  have h₁ : 2*m-1=2*d+3 := by omega
  have h₂ : 2*m-2=2*d+2 := by omega
  have h₄ : 4*m-1=4*d+7 := by omega
  simp only [highWeightScale,lowWeight,classTarget]
  rw [h₁,h₂,h₄,hd]
  constructor <;> ring

theorem exists_six_natural_weights (m : ℕ) (hm : 2 ≤ m)
    (X Y : Fin 2 → Fin 2 → ℕ)
    (hX : ∀ c,X c 0+X c 1=m-1) (hY : ∀ c,Y c 0+Y c 1=m-1) :
    ∃ D o₀ o₁ i₀ i₁ : ℕ,
      0 < D ∧ 0 < lowWeight m D ∧ 0 < classTarget m D ∧
      0 < o₀ ∧ 0 < o₁ ∧ 0 < i₀ ∧ 0 < i₁ ∧
      o₀+o₁=2*D*highWeightScale m ∧
      i₀+i₁=2*D*highWeightScale m ∧
      m*o₀+Y 0 0*i₀+Y 1 0*i₁+lowWeight m D*(2*m-1)=m*classTarget m D ∧
      m*o₁+Y 0 1*i₀+Y 1 1*i₁+lowWeight m D*(2*m-1)=m*classTarget m D ∧
      m*i₀+X 0 0*o₀+X 1 0*o₁+lowWeight m D*(2*m-1)=m*classTarget m D ∧
      m*i₁+X 0 1*o₀+X 1 1*o₁+lowWeight m D*(2*m-1)=m*classTarget m D := by
  obtain ⟨D,a,b,c,d,hD,ha,hb,hc,hd,hab,hcd,h₀,h₁,h₂,h₃⟩ :=
    TwoByTwoRationalMix.exists_positive_natural_four_weight_mix m hm X Y hX hY
  have hs : 0 < highWeightScale m := by
    unfold highWeightScale
    exact Nat.mul_pos (by omega) (by omega)
  have hl : 0 < lowWeight m D := by
    unfold lowWeight
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hD
  have ht : 0 < classTarget m D := by
    unfold classTarget
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hD
  have hbal := (six_scalar_balances m D hm).1
  have hbase (x : ℕ) (hx : x+D=2*m*D) : x=(2*m-1)*D := by
    have he : (2*m-1)+1=2*m := by omega
    exact Nat.add_right_cancel (calc
      x+D=2*m*D := hx
      _ = ((2*m-1)+1)*D := by rw [he]
      _ = (2*m-1)*D+D := by ring)
  have hfinish (u v w a b : ℕ) (he : m*u+a*v+b*w+D=2*m*D) :
      m*(highWeightScale m*u)+a*(highWeightScale m*v)+b*(highWeightScale m*w)+
        lowWeight m D*(2*m-1)=m*classTarget m D := by
    calc
      _ = highWeightScale m*(m*u+a*v+b*w)+lowWeight m D*(2*m-1) := by ring
      _ = highWeightScale m*((2*m-1)*D)+lowWeight m D*(2*m-1) := by rw [hbase _ he]
      _ = _ := hbal
  refine ⟨D,highWeightScale m*a,highWeightScale m*b,
    highWeightScale m*c,highWeightScale m*d,hD,hl,ht,
    Nat.mul_pos hs ha,Nat.mul_pos hs hb,Nat.mul_pos hs hc,Nat.mul_pos hs hd,?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = highWeightScale m*(a+b) := by ring
      _ = highWeightScale m*(2*D) := by rw [hab]
      _ = _ := by ring
  · calc
      _ = highWeightScale m*(c+d) := by ring
      _ = highWeightScale m*(2*D) := by rw [hcd]
      _ = _ := by ring
  · exact hfinish a c d (Y 0 0) (Y 1 0) h₀
  · exact hfinish b c d (Y 0 1) (Y 1 1) h₁
  · exact hfinish c a b (X 0 0) (X 1 0) h₂
  · exact hfinish d a b (X 0 1) (X 1 1) h₃

#print axioms six_scalar_balances
#print axioms exists_six_natural_weights
end GillibertFairTraversal.DihedralTwoCycle
