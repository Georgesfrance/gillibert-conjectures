import FairDihedralHighMatrixRows
import FairDihedralLowCounts
import FairDihedralSixNaturalWeights
import FiniteWeightedOrbitClassFairness

/-! SOURCE ONLY. The six seeds below are actual walks, not profile data.
LOW and HIGH foundations must be checked before this file is checked. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph

abbrev SixSeedIndex := Bool ⊕ (Bool × Bool)

noncomputable def sixActualPath (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (i : SixSeedIndex) :
    Σ x : Vertex m, Σ y : Vertex m, (graph m A B).Walk x y :=
  match i with
  | Sum.inl c => lowWalk m hm A B hAB c
  | Sum.inr (b,c) => actualHighWalk m hm A B hAB b c

theorem sixActualPath_isHamiltonian (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (i : SixSeedIndex) :
    (sixActualPath m hm A B hAB i).2.2.IsHamiltonian := by
  cases i with
  | inl c => exact lowWalk_isHamiltonian m hm A B hAB c
  | inr z => exact actualHighWalk_isHamiltonian m hm A B hAB z.1 z.2

def sixSeedWeight (m D o₀ o₁ i₀ i₁ : ℕ) : SixSeedIndex → ℕ
  | Sum.inl _ => lowWeight m D
  | Sum.inr (false,false) => o₀
  | Sum.inr (false,true) => o₁
  | Sum.inr (true,false) => i₀
  | Sum.inr (true,true) => i₁

/-- A finite choice of positive natural multiplicities for the actual
matrix, including all four rim equations. No graph Fairness is presumed. -/
theorem exists_actual_six_weights (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) :
    ∃ D o₀ o₁ i₀ i₁ : ℕ,
      0 < D ∧ 0 < lowWeight m D ∧ 0 < classTarget m D ∧
      0 < o₀ ∧ 0 < o₁ ∧ 0 < i₀ ∧ 0 < i₁ ∧
      o₀+o₁=2*D*highWeightScale m ∧
      i₀+i₁=2*D*highWeightScale m ∧
      m*o₀+highMatrixY m hm A B hAB 0 0*i₀+
        highMatrixY m hm A B hAB 1 0*i₁+lowWeight m D*(2*m-1)=m*classTarget m D ∧
      m*o₁+highMatrixY m hm A B hAB 0 1*i₀+
        highMatrixY m hm A B hAB 1 1*i₁+lowWeight m D*(2*m-1)=m*classTarget m D ∧
      m*i₀+highMatrixX m hm A B hAB 0 0*o₀+
        highMatrixX m hm A B hAB 1 0*o₁+lowWeight m D*(2*m-1)=m*classTarget m D ∧
      m*i₁+highMatrixX m hm A B hAB 0 1*o₀+
        highMatrixX m hm A B hAB 1 1*o₁+lowWeight m D*(2*m-1)=m*classTarget m D :=
  exists_six_natural_weights m hm (highMatrixX m hm A B hAB) (highMatrixY m hm A B hAB)
    (highMatrixX_rows m hm A B hAB) (highMatrixY_rows m hm A B hAB)

#print axioms sixActualPath_isHamiltonian
#print axioms exists_actual_six_weights
end GillibertFairTraversal.DihedralTwoCycle
