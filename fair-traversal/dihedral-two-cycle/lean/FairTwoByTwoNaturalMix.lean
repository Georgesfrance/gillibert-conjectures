import FairTwoByTwoRationalMix
import NonnegativeRationalDenominators
import Mathlib.Tactic.LinearCombination

namespace GillibertFairTraversal.TwoByTwoRationalMix

theorem clear_mix_equation (m D a b u v w : ℕ) (p q r : ℚ)
    (hu : (u : ℚ)=(D : ℚ)*p) (hv : (v : ℚ)=(D : ℚ)*q)
    (hw : (w : ℚ)=(D : ℚ)*r)
    (heq : (m : ℚ)*p+(a : ℚ)*q+(b : ℚ)*r=(m : ℚ)-1/2) :
    m*(2*u)+a*(2*v)+b*(2*w)+D=2*m*D := by
  have hQ : ((m*(2*u)+a*(2*v)+b*(2*w)+D : ℕ) : ℚ)=
      ((2*m*D : ℕ) : ℚ) := by
    push_cast
    rw [hu,hv,hw]
    linear_combination (2*(D : ℚ))*heq
  exact_mod_cast hQ

/-- Positive integer repetitions are constructed, not postulated. The
four equations are subtraction-free forms of target (2*m-1)*D. -/
theorem exists_positive_natural_four_weight_mix
    (m : ℕ) (hm : 2 ≤ m) (X Y : Fin 2 → Fin 2 → ℕ)
    (hX : ∀ r,X r 0+X r 1=m-1) (hY : ∀ r,Y r 0+Y r 1=m-1) :
    ∃ D o₀ o₁ i₀ i₁ : ℕ,
      0 < D ∧ 0 < o₀ ∧ 0 < o₁ ∧ 0 < i₀ ∧ 0 < i₁ ∧
      o₀+o₁=2*D ∧ i₀+i₁=2*D ∧
      m*o₀+Y 0 0*i₀+Y 1 0*i₁+D=2*m*D ∧
      m*o₁+Y 0 1*i₀+Y 1 1*i₁+D=2*m*D ∧
      m*i₀+X 0 0*o₀+X 1 0*o₁+D=2*m*D ∧
      m*i₁+X 0 1*o₀+X 1 1*o₁+D=2*m*D := by
  classical
  obtain ⟨o₀,o₁,i₀,i₁,ho₀,ho₁,hi₀,hi₁,hos,his,hy₀,hy₁,hx₀,hx₁⟩ :=
    exists_positive_four_weight_mix m hm X Y hX hY
  let a : Fin 4 → ℚ := ![o₀,o₁,i₀,i₁]
  have hpos : ∀ j,0 < a j := by
    intro j
    fin_cases j <;> simp [a] <;> assumption
  obtain ⟨D,hD,z,hz⟩ := GillibertFairTraversal.exists_common_natural_denominator
    a (fun j => le_of_lt (hpos j))
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  have hzpos (j : Fin 4) : 0 < z j := by
    have hp : (0 : ℚ) < z j := by rw [hz]; exact mul_pos hDQ (hpos j)
    exact_mod_cast hp
  have hz₀ : (z 0 : ℚ)=(D : ℚ)*o₀ := by simpa [a] using hz 0
  have hz₁ : (z 1 : ℚ)=(D : ℚ)*o₁ := by simpa [a] using hz 1
  have hz₂ : (z 2 : ℚ)=(D : ℚ)*i₀ := by simpa [a] using hz 2
  have hz₃ : (z 3 : ℚ)=(D : ℚ)*i₁ := by simpa [a] using hz 3
  have hoZ : z 0+z 1=D := by
    have hQ : (z 0 : ℚ)+(z 1 : ℚ)=(D : ℚ) := by
      rw [hz₀,hz₁,← mul_add,hos,mul_one]
    exact_mod_cast hQ
  have hiZ : z 2+z 3=D := by
    have hQ : (z 2 : ℚ)+(z 3 : ℚ)=(D : ℚ) := by
      rw [hz₂,hz₃,← mul_add,his,mul_one]
    exact_mod_cast hQ
  refine ⟨D,2*z 0,2*z 1,2*z 2,2*z 3,hD,
    by nlinarith [hzpos 0],by nlinarith [hzpos 1],
    by nlinarith [hzpos 2],by nlinarith [hzpos 3],?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · exact clear_mix_equation m D (Y 0 0) (Y 1 0) _ _ _ _ _ _ hz₀ hz₂ hz₃ hy₀
  · exact clear_mix_equation m D (Y 0 1) (Y 1 1) _ _ _ _ _ _ hz₁ hz₂ hz₃ hy₁
  · exact clear_mix_equation m D (X 0 0) (X 1 0) _ _ _ _ _ _ hz₂ hz₀ hz₁ hx₀
  · exact clear_mix_equation m D (X 0 1) (X 1 1) _ _ _ _ _ _ hz₃ hz₀ hz₁ hx₁

#print axioms clear_mix_equation
#print axioms exists_positive_natural_four_weight_mix
end GillibertFairTraversal.TwoByTwoRationalMix
