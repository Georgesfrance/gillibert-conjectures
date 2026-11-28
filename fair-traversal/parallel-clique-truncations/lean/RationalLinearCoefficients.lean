import NonnegativeRationalDenominators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic

/-! SOURCE ONLY until checked. A real solution of an independent
rational linear system is itself rational. The rational left inverse is
DERIVED from independence, not postulated as a final extra hypothesis. -/

namespace GillibertFairTraversal

theorem real_coefficients_rational_of_left_inverse
    {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
    (A : Matrix E I ℚ) (L : Matrix I E ℚ) (b : E → ℚ)
    (hLA : ∀ i j, (∑ e : E, L i e * A e j) = if i = j then 1 else 0)
    (coeff : I → ℝ)
    (hsol : ∀ e, (∑ j : I, (A e j : ℝ) * coeff j) = (b e : ℝ)) :
    ∀ i, coeff i = ((∑ e : E, L i e * b e : ℚ) : ℝ) := by
  classical
  have hLR (i j : I) : (∑ e : E, (L i e : ℝ) * (A e j : ℝ)) =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · have hh : (∑ e : E, L i e * A e j) = 1 := by simpa [hij] using hLA i j
      simpa [hij] using (show (∑ e : E, (L i e : ℝ) * (A e j : ℝ)) = 1 by exact_mod_cast hh)
    · have hh : (∑ e : E, L i e * A e j) = 0 := by simpa [hij] using hLA i j
      simpa [hij] using (show (∑ e : E, (L i e : ℝ) * (A e j : ℝ)) = 0 by exact_mod_cast hh)
  intro i
  calc
    coeff i = ∑ j : I, (if i = j then (1 : ℝ) else 0) * coeff j := by simp
    _ = ∑ j : I, (∑ e : E, (L i e : ℝ) * (A e j : ℝ)) * coeff j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hLR]
    _ = ∑ e : E, (L i e : ℝ) * (∑ j : I, (A e j : ℝ) * coeff j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    _ = ∑ e : E, (L i e : ℝ) * (b e : ℝ) := by simp_rw [hsol]
    _ = ((∑ e : E, L i e * b e : ℚ) : ℝ) := by norm_cast

/-- Derive a rational left inverse from the actual independence of the
real columns, then recover every coefficient by a rational formula. -/
theorem real_coefficients_rational_of_independent_rational_columns
    {I E : Type*} [Fintype I] [Fintype E]
    (A : Matrix E I ℚ) (b : E → ℚ)
    (hli : LinearIndependent ℝ (fun i : I => fun e : E => (A e i : ℝ)))
    (coeff : I → ℝ)
    (hsol : ∀ e, (∑ j : I, (A e j : ℝ) * coeff j) = (b e : ℝ)) :
    ∃ ratCoeff : I → ℚ, ∀ i, (ratCoeff i : ℝ) = coeff i := by
  classical
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hs : ∑ j : I, (v j : ℝ) • (fun e : E => (A e j : ℝ)) = 0 := by
      ext e
      have he : (∑ j : I, A e j * v j) = 0 := congrFun hv e
      have hR : (∑ j : I, (A e j : ℝ) * (v j : ℝ)) = 0 := by exact_mod_cast he
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hR
    have hz := Fintype.linearIndependent_iff.mp hli (fun j => (v j : ℝ)) hs
    ext i
    exact_mod_cast hz i
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective hker
  let B : Matrix I E ℚ := LinearMap.toMatrix' L
  have hA : LinearMap.toMatrix' A.mulVecLin = A := by
    change LinearMap.toMatrix' (Matrix.toLin' A) = A
    exact LinearMap.toMatrix'_toLin' A
  have hBA : B * A = 1 := by
    have hh := congrArg LinearMap.toMatrix' hL
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id,
      hA] using hh
  have hdual (i j : I) : (∑ e : E, B i e * A e j) = if i = j then 1 else 0 := by
    have hh := congrFun (congrFun hBA i) j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hh
  refine ⟨fun i => ∑ e : E, B i e * b e,?_⟩
  intro i
  exact (real_coefficients_rational_of_left_inverse A B b hdual coeff hsol i).symm

#print axioms real_coefficients_rational_of_left_inverse
#print axioms real_coefficients_rational_of_independent_rational_columns
end GillibertFairTraversal
