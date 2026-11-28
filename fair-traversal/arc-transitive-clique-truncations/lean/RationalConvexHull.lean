import RationalAffineCoefficients
import Mathlib.Analysis.Convex.Caratheodory

/-! SOURCE ONLY until checked. A rational point in the REAL convex hull
of rational vectors already lies in their RATIONAL convex hull. This
derives exact rational coefficients; no rational-LP axiom is assumed. -/

namespace GillibertFairTraversal

def rationalVectorCast {E : Type*} (x : E → ℚ) : E → ℝ := fun e => (x e : ℝ)

theorem rational_mem_convexHull_of_real_mem
    {E : Type*} [Fintype E] (S : Set (E → ℚ)) (b : E → ℚ)
    (hb : rationalVectorCast b ∈ convexHull ℝ (rationalVectorCast '' S)) :
    b ∈ convexHull ℚ S := by
  classical
  obtain ⟨I,hI,z,coeff,hz,hind,hpos,hsum,hvec⟩ :=
    eq_pos_convex_span_of_mem_convexHull hb
  let : Fintype I := hI
  have hpre (i : I) : ∃ a : E → ℚ, a ∈ S ∧ rationalVectorCast a = z i :=
    hz ⟨i,rfl⟩
  choose a haS haCast using hpre
  have hfun : (fun i : I => fun e : E => (a i e : ℝ)) = z := by
    funext i
    exact haCast i
  have ha : AffineIndependent ℝ (fun i : I => fun e : E => (a i e : ℝ)) := by
    rw [hfun]
    exact hind
  have hcoords (i : I) (e : E) : (a i e : ℝ) = z i e := congrFun (haCast i) e
  have hcombo (e : E) : (∑ i : I, (a i e : ℝ) * coeff i) = (b e : ℝ) := by
    have hh := congrFun hvec e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rationalVectorCast,hcoords,mul_comm] using hh
  obtain ⟨q,hqnonneg,hqsum,hqcombo,_⟩ := rational_convex_coefficients_of_affineIndependent
    a b ha coeff (fun i => (hpos i).le) hsum hcombo
  have hvQ : ∑ i : I, q i • a i = b := by
    ext e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hqcombo e
  exact mem_convexHull_of_exists_fintype q a hqnonneg hqsum haS hvQ

#print axioms rational_mem_convexHull_of_real_mem
end GillibertFairTraversal
