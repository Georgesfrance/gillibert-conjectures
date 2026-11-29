import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.NhdsWithin

/-!
SOURCE ONLY: not yet compiled. A real strict separator is converted into
an actual rational strict separator using density in a finite-dimensional
product. No graph assumptions, no supplied rational separator, and no
bound on the eventual numerator/denominator sizes are assumed.

The finite constraint index may be empty. The proof therefore needs no
minimum-margin witness and also handles an empty coordinate type.
-/

namespace GillibertFairTraversal
open scoped BigOperators

/-- A finite strict rational linear system which has a real solution has
a rational solution. The coefficients and right-hand sides are rational;
only the initial witness is real. -/
theorem exists_rational_solution_of_finite_strict_real_solution
    {E J : Type*} [Fintype E] [Fintype J]
    (a : J → E → ℚ) (b : J → ℚ) (w : E → ℝ)
    (hw : ∀ j, (b j : ℝ) < ∑ e, w e * (a j e : ℝ)) :
    ∃ q : E → ℚ, ∀ j, b j < ∑ e, q e * a j e := by
  classical
  let U : Set (E → ℝ) :=
    {v | ∀ j, (b j : ℝ) < ∑ e, v e * (a j e : ℝ)}
  have hUeq : U = ⋂ j, {v : E → ℝ | (b j : ℝ) < ∑ e, v e * (a j e : ℝ)} := by
    ext v
    simp only [U,Set.mem_ofPred_eq,Set.mem_iInter]
  have hUopen : IsOpen U := by
    rw [hUeq]
    apply isOpen_iInter_of_finite
    intro j
    have hc : Continuous (fun v : E → ℝ => ∑ e, v e * (a j e : ℝ)) :=
      continuous_finsetSum Finset.univ (fun e _ => (continuous_apply e).mul continuous_const)
    exact isOpen_lt continuous_const hc
  have hdense : DenseRange (fun q : E → ℚ => fun e => (q e : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hdense.exists_mem_open hUopen ⟨w,hw⟩
  refine ⟨q,?_⟩
  intro j
  apply (Rat.cast_lt (K := ℝ)).mp
  have hj := hq j
  simpa only [Rat.cast_sum,Rat.cast_mul] using hj

/-- A real strict separator of one rational vector from finitely many
rational vectors has an actual rational strict separator. This is the
graph-free interface needed by the integer-weight Fair reduction. -/
theorem exists_rational_strict_separator_of_finite_real_strict_separator
    {E J : Type*} [Fintype E] [Fintype J]
    (x : E → ℚ) (y : J → E → ℚ) (w : E → ℝ)
    (hw : ∀ j, (∑ e, w e * (y j e : ℝ)) < ∑ e, w e * (x e : ℝ)) :
    ∃ q : E → ℚ, ∀ j, (∑ e, q e * y j e) < ∑ e, q e * x e := by
  have hsystem : ∀ j, ((0 : ℚ) : ℝ) < ∑ e, w e * ((x e - y j e : ℚ) : ℝ) := by
    intro j
    simpa only [Rat.cast_zero,Rat.cast_sub,mul_sub,Finset.sum_sub_distrib,
      sub_pos] using hw j
  obtain ⟨q,hq⟩ := exists_rational_solution_of_finite_strict_real_solution
    (fun j e => x e - y j e) (fun _ => 0) w hsystem
  refine ⟨q,?_⟩
  intro j
  have hj := hq j
  simpa only [mul_sub,Finset.sum_sub_distrib,sub_pos] using hj

#print axioms exists_rational_solution_of_finite_strict_real_solution
#print axioms exists_rational_strict_separator_of_finite_real_strict_separator
end GillibertFairTraversal
