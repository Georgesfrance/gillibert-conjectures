import FiniteWeightedConvexCriterion
import NonnegativeRationalDenominators

/-! SOURCE ONLY, NOT CHECKED. Finite vectors occupying every strict
orthant admit an exact nonzero natural mixture equal to zero. The
rational coefficients follow from the existing rational convex-hull
theorem; neither rational feasibility nor an LP solution is a premise. -/
namespace GillibertFairTraversal
open scoped BigOperators

theorem zero_mem_rational_convexHull_of_strict_orthants
    {E : Type} [Fintype E]
    (v : (E → Bool) → E → ℚ)
    (hpos : ∀ s e, s e = false → 0 < v s e)
    (hneg : ∀ s e, s e = true → v s e < 0) :
    (0 : E → ℚ) ∈ convexHull ℚ (Set.range v) := by
  classical
  let S : Finset (E → ℚ) := Finset.univ.image v
  have hS : (S : Set (E → ℚ)) = Set.range v := by
    ext x
    simp [S]
  rw [← hS]
  apply rational_mem_finite_convexHull_of_forall_real_weights
  intro w
  let s : E → Bool := fun e => decide (w e < 0)
  refine ⟨v s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, ?_⟩
  simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, Finset.sum_const_zero]
  apply Finset.sum_nonneg
  intro e _
  by_cases hw : w e < 0
  · have hs : s e = true := by simp [s, hw]
    have hv : (v s e : ℝ) ≤ 0 := by exact_mod_cast (hneg s e hs).le
    exact mul_nonneg_of_nonpos_of_nonpos hw.le hv
  · have hs : s e = false := by simp [s, hw]
    have hv : 0 ≤ (v s e : ℝ) := by exact_mod_cast (hpos s e hs).le
    exact mul_nonneg (le_of_not_gt hw) hv

theorem exists_indexed_natural_mix_of_strict_orthants
    {E : Type} [Fintype E]
    (v : (E → Bool) → E → ℚ)
    (hpos : ∀ s e, s e = false → 0 < v s e)
    (hneg : ∀ s e, s e = true → v s e < 0) :
    ∃ (I : Type) (hI : Fintype I) (s : I → E → Bool) (n : I → ℕ),
      letI := hI
      0 < (∑ i : I, n i) ∧
        ∀ e, (∑ i : I, (n i : ℚ) * v (s i) e) = 0 := by
  classical
  have hz := zero_mem_rational_convexHull_of_strict_orthants v hpos hneg
  obtain ⟨I,hI,coeff,z,hcoeff,hsum,hzmem,hcombo⟩ :=
    mem_convexHull_iff_exists_fintype.mp hz
  letI : Fintype I := hI
  have hpre (i : I) : ∃ s : E → Bool, v s = z i := hzmem i
  choose s hs using hpre
  obtain ⟨M,hM,n,hn⟩ := exists_common_natural_denominator coeff hcoeff
  have htotalQ : (∑ i : I, (n i : ℚ)) = (M : ℚ) := by
    simp_rw [hn]
    rw [← Finset.mul_sum, hsum, mul_one]
  have htotal : (∑ i : I, n i) = M := by exact_mod_cast htotalQ
  refine ⟨I,hI,s,n,?_,?_⟩
  · simpa only [htotal] using hM
  · intro e
    have hcoord (i : I) : z i e = v (s i) e := congrFun (hs i).symm e
    have hzero : (∑ i : I, coeff i * v (s i) e) = 0 := by
      have hh := congrFun hcombo e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hcoord, Pi.zero_apply] using hh
    calc
      (∑ i : I, (n i : ℚ) * v (s i) e) =
          (M : ℚ) * ∑ i : I, coeff i * v (s i) e := by
        simp_rw [hn]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hzero, mul_zero]

#print axioms zero_mem_rational_convexHull_of_strict_orthants
#print axioms exists_indexed_natural_mix_of_strict_orthants
end GillibertFairTraversal
