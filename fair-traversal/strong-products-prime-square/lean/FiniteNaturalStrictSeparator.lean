import FiniteRationalStrictSeparator
import NonnegativeRationalDenominators

namespace GillibertFairTraversal
open scoped BigOperators

/- Draft: equal coordinate mass allows a uniform shift, followed by
exact denominator clearing. No separator with rational/natural weights
is supplied to the final real-to-natural theorem. -/
theorem exists_natural_strict_separator_of_equal_mass_rational_separator
    {E J : Type*} [Fintype E] [Fintype J]
    (x : E → ℚ) (y : J → E → ℚ)
    (hmass : ∀ j,(∑ e,y j e)=∑ e,x e) (q : E → ℚ)
    (hq : ∀ j,(∑ e,q e*y j e)<∑ e,q e*x e) :
    ∃ z : E → ℕ,∀ j,(∑ e,(z e : ℚ)*y j e)<∑ e,(z e : ℚ)*x e := by
  classical
  let shift : ℚ := ∑ e,|q e|
  let W : E → ℚ := fun e => q e+shift
  have hnonneg (e : E) : 0≤W e := by
    have hs : |q e|≤shift :=
      Finset.single_le_sum (fun i _ => abs_nonneg (q i)) (Finset.mem_univ e)
    have he := neg_abs_le (q e)
    dsimp only [W]
    linarith
  have hshift (v : E → ℚ) :
      (∑ e,W e*v e)=(∑ e,q e*v e)+shift*(∑ e,v e) := by
    simp only [W,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  have hW (j : J) : (∑ e,W e*y j e)<∑ e,W e*x e := by
    rw [hshift,hshift,hmass j]
    linarith [hq j]
  obtain ⟨M,hM,z,hz⟩ := exists_common_natural_denominator W hnonneg
  have hMQ : (0 : ℚ)<M := by exact_mod_cast hM
  have hZ (v : E → ℚ) :
      (∑ e,(z e : ℚ)*v e)=(M : ℚ)*(∑ e,W e*v e) := by
    simp_rw [hz,mul_assoc]
    rw [← Finset.mul_sum]
  refine ⟨z,?_⟩
  intro j
  rw [hZ,hZ]
  exact mul_lt_mul_of_pos_left (hW j) hMQ

theorem exists_natural_strict_separator_of_equal_mass_real_separator
    {E J : Type*} [Fintype E] [Fintype J]
    (x : E → ℚ) (y : J → E → ℚ)
    (hmass : ∀ j,(∑ e,y j e)=∑ e,x e) (w : E → ℝ)
    (hw : ∀ j,(∑ e,w e*(y j e : ℝ))<∑ e,w e*(x e : ℝ)) :
    ∃ z : E → ℕ,∀ j,(∑ e,(z e : ℚ)*y j e)<∑ e,(z e : ℚ)*x e := by
  obtain ⟨q,hq⟩ := exists_rational_strict_separator_of_finite_real_strict_separator x y w hw
  exact exists_natural_strict_separator_of_equal_mass_rational_separator x y hmass q hq

#print axioms exists_natural_strict_separator_of_equal_mass_rational_separator
#print axioms exists_natural_strict_separator_of_equal_mass_real_separator
end GillibertFairTraversal
