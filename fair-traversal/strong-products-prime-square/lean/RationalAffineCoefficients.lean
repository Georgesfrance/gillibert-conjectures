import RationalLinearCoefficients
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! SOURCE ONLY until checked. Rationalize the coefficients of an actual
affinely independent real convex representation of rational points.
Augmented-column independence is DERIVED from affine independence. -/

namespace GillibertFairTraversal

noncomputable def augmentedRationalColumn {I E : Type*} (a : I → E → ℚ)
    (i : I) : Option E → ℝ
  | none => 1
  | some e => (a i e : ℝ)

theorem augmented_columns_independent_of_affineIndependent
    {I E : Type*} [Fintype I] (a : I → E → ℚ)
    (ha : AffineIndependent ℝ (fun i : I => fun e : E => (a i e : ℝ))) :
    LinearIndependent ℝ (augmentedRationalColumn a) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff hzero i
  have hs : ∑ j : I, coeff j = 0 := by
    have hh := congrFun hzero none
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,augmentedRationalColumn,mul_one,Pi.zero_apply] using hh
  have hv : ∑ j : I, coeff j • (fun e : E => (a j e : ℝ)) = 0 := by
    ext e
    have hh := congrFun hzero (some e)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,augmentedRationalColumn,Pi.zero_apply] using hh
  exact ha.eq_zero_of_sum_eq_zero hs hv i (Finset.mem_univ i)

theorem rational_convex_coefficients_of_affineIndependent
    {I E : Type*} [Fintype I] [Fintype E]
    (a : I → E → ℚ) (b : E → ℚ)
    (ha : AffineIndependent ℝ (fun i : I => fun e : E => (a i e : ℝ)))
    (coeff : I → ℝ) (hnonneg : ∀ i, 0 ≤ coeff i)
    (hsum : ∑ i : I, coeff i = 1)
    (hcombo : ∀ e, (∑ i : I, (a i e : ℝ) * coeff i) = (b e : ℝ)) :
    ∃ ratCoeff : I → ℚ, (∀ i, 0 ≤ ratCoeff i) ∧
      (∑ i : I, ratCoeff i) = 1 ∧
      (∀ e, (∑ i : I, a i e * ratCoeff i) = b e) ∧
      ∀ i, (ratCoeff i : ℝ) = coeff i := by
  classical
  let A : Matrix (Option E) I ℚ := fun e i =>
    match e with | none => 1 | some e => a i e
  let B : Option E → ℚ := fun e => match e with | none => 1 | some e => b e
  have hcol : (fun i : I => fun e : Option E => (A e i : ℝ)) = augmentedRationalColumn a := by
    funext i e
    cases e <;> simp only [A,augmentedRationalColumn,Rat.cast_one]
  have hli : LinearIndependent ℝ (fun i : I => fun e : Option E => (A e i : ℝ)) := by
    rw [hcol]
    exact augmented_columns_independent_of_affineIndependent a ha
  have hsol (e : Option E) : (∑ i : I, (A e i : ℝ) * coeff i) = (B e : ℝ) := by
    cases e with
    | none => simpa only [A,B,Rat.cast_one,one_mul] using hsum
    | some e => exact hcombo e
  obtain ⟨q,hq⟩ := real_coefficients_rational_of_independent_rational_columns A B hli coeff hsol
  refine ⟨q,?_,?_,?_,hq⟩
  · intro i
    have hh : (0 : ℝ) ≤ (q i : ℝ) := by rw [hq]; exact hnonneg i
    exact_mod_cast hh
  · have hh : (∑ i : I, (q i : ℝ)) = 1 := by simp_rw [hq]; exact hsum
    exact_mod_cast hh
  · intro e
    have hh : (∑ i : I, (a i e : ℝ) * (q i : ℝ)) = (b e : ℝ) := by
      simp_rw [hq]
      exact hcombo e
    exact_mod_cast hh

#print axioms augmented_columns_independent_of_affineIndependent
#print axioms rational_convex_coefficients_of_affineIndependent
end GillibertFairTraversal
