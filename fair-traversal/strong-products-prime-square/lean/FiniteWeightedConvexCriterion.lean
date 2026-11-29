import RationalConvexHull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! SOURCE ONLY until checked. The global weighted support criterion
forces convex membership, followed by EXACT rational coefficients.
No existence of Hamiltonian paths is assumed to follow from local data. -/

namespace GillibertFairTraversal

theorem linearFunctional_eq_coordinate_weight_sum
    {E : Type*} [Fintype E] [DecidableEq E] (f : (E → ℝ) →ₗ[ℝ] ℝ) (x : E → ℝ) :
    f x = ∑ e : E, f (Pi.single e 1) * x e := by
  classical
  have hx : x = ∑ e : E, x e • Pi.single e (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  calc
    f x = f (∑ e : E, x e • Pi.single e (1 : ℝ)) := congrArg f hx
    _ = ∑ e : E, x e * f (Pi.single e 1) := by simp only [map_sum,map_smul,smul_eq_mul]
    _ = ∑ e : E, f (Pi.single e 1) * x e := by simp only [mul_comm]

theorem mem_finite_convexHull_of_forall_weights
    {E : Type*} [Fintype E] (S : Finset (E → ℝ)) (x : E → ℝ)
    (hcost : ∀ w : E → ℝ, ∃ y ∈ S,
      (∑ e : E, w e * x e) ≤ ∑ e : E, w e * y e) :
    x ∈ convexHull ℝ (S : Set (E → ℝ)) := by
  classical
  by_contra hnot
  obtain ⟨f,t,hsep,hx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (S : Set (E → ℝ)))
    (S.finite_toSet.isClosed_convexHull ℝ) hnot
  obtain ⟨y,hy,hwy⟩ := hcost (fun e => f (Pi.single e 1))
  have hfy : f y < t := hsep y (subset_convexHull ℝ (S : Set (E → ℝ)) hy)
  have hfx : f x ≤ f y := by
    change f.toLinearMap x ≤ f.toLinearMap y
    rw [linearFunctional_eq_coordinate_weight_sum f.toLinearMap x,
      linearFunctional_eq_coordinate_weight_sum f.toLinearMap y]
    exact hwy
  exact (not_lt_of_ge hfx) (hfy.trans hx)

/-- The weighted criterion gives RATIONAL convex membership for a
rational target and finitely many rational incidence vectors. -/
theorem rational_mem_finite_convexHull_of_forall_real_weights
    {E : Type*} [Fintype E] (S : Finset (E → ℚ)) (b : E → ℚ)
    (hcost : ∀ w : E → ℝ, ∃ a ∈ S,
      (∑ e : E, w e * (b e : ℝ)) ≤ ∑ e : E, w e * (a e : ℝ)) :
    b ∈ convexHull ℚ (S : Set (E → ℚ)) := by
  classical
  let T := S.image rationalVectorCast
  have hT : (T : Set (E → ℝ)) = rationalVectorCast '' (S : Set (E → ℚ)) := by
    ext x
    simp only [T,Finset.mem_coe,Finset.mem_image,Set.mem_image]
  have hb : rationalVectorCast b ∈ convexHull ℝ (T : Set (E → ℝ)) := by
    apply mem_finite_convexHull_of_forall_weights
    intro w
    obtain ⟨a,ha,hwa⟩ := hcost w
    exact ⟨rationalVectorCast a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hwa⟩
  rw [hT] at hb
  exact rational_mem_convexHull_of_real_mem (S : Set (E → ℚ)) b hb

#print axioms linearFunctional_eq_coordinate_weight_sum
#print axioms mem_finite_convexHull_of_forall_weights
#print axioms rational_mem_finite_convexHull_of_forall_real_weights
end GillibertFairTraversal
