import FiniteWeightedConvexCriterion
import RationalWeightedHamiltonianFamily
import GraphWalkWeight
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! SOURCE ONLY until checked. The complete GLOBAL weighted criterion
implies the EXACT catalogue Fair property. All Hamiltonian walks are
indexed finitely, rational coefficients are derived by separation and
Caratheodory, and multiplicities are made integral. This does NOT prove
the required weighted witness exists for every vertex-transitive graph. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem graphWalkWeight_eq_sum_indicator
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    graphWalkWeight w p = ∑ e : Sym2 V, if e ∈ p.edges then w e else 0 := by
  classical
  have hs : (Finset.univ.filter fun e => e ∈ p.edges) = p.edges.toFinset := by
    ext e
    simp
  calc
    graphWalkWeight w p = ∑ e ∈ p.edges.toFinset, w e :=
      (List.sum_toFinset w hp.isTrail.edges_nodup).symm
    _ = ∑ e ∈ Finset.univ.filter (fun e => e ∈ p.edges), w e := by rw [hs]
    _ = ∑ e : Sym2 V, if e ∈ p.edges then w e else 0 := by rw [Finset.sum_filter]

theorem sum_edgeSet_indicator
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    (∑ e : Sym2 V, if e ∈ G.edgeSet then w e else 0) = ∑ e : G.edgeSet, w e.val := by
  classical
  apply Finset.sum_congr_set G.edgeSet
  · intro e he; simp [he]
  · intro e he; simp [he]

/-- A positive uniform-edge weighted target reached by a genuine
Hamiltonian walk for EVERY real weight gives EXACT Fair, with no
rational-point or finite-mixture assumption left in the input. -/
theorem fair_of_forall_weighted_hamiltonian_witnesses
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℚ) (hc : 0 < c)
    (hweighted : ∀ w : Sym2 V → ℝ, ∃ a b : V, ∃ p : G.Walk a b,
      p.IsHamiltonian ∧ (c : ℝ) * (∑ e : G.edgeSet, w e.val) ≤ graphWalkWeight w p) :
    Fair G := by
  classical
  let J := Σ a : V, Σ b : V, {p : G.Path a b // p.val.IsHamiltonian}
  let : Fintype J := by dsimp [J]; infer_instance
  let a : J → V := fun j => j.1
  let b : J → V := fun j => j.2.1
  let P : ∀ j : J, G.Walk (a j) (b j) := fun j => j.2.2.val.val
  have hP (j : J) : (P j).IsHamiltonian := j.2.2.property
  let incidence : J → Sym2 V → ℚ := fun j e => if e ∈ (P j).edges then 1 else 0
  let S := Finset.univ.image incidence
  let target : Sym2 V → ℚ := fun e => if e ∈ G.edgeSet then c else 0
  have hcost : ∀ w : Sym2 V → ℝ, ∃ v ∈ S,
      (∑ e : Sym2 V, w e * (target e : ℝ)) ≤ ∑ e : Sym2 V, w e * (v e : ℝ) := by
    intro w
    obtain ⟨u,v,p,hp,hw⟩ := hweighted w
    let j : J := ⟨u,v,⟨⟨p,hp.isPath⟩,hp⟩⟩
    refine ⟨incidence j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    have htarget : (∑ e : Sym2 V, w e * (target e : ℝ)) =
        (c : ℝ) * (∑ e : G.edgeSet, w e.val) := by
      calc
        _ = (c : ℝ) * (∑ e : Sym2 V, if e ∈ G.edgeSet then w e else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ G.edgeSet <;> simp [target,he,mul_comm]
        _ = _ := by rw [sum_edgeSet_indicator]
    have hincidence : (∑ e : Sym2 V, w e * (incidence j e : ℝ)) = graphWalkWeight w p := by
      change (∑ e : Sym2 V, w e * ((if e ∈ p.edges then 1 else 0 : ℚ) : ℝ)) = _
      simp only [apply_ite,Rat.cast_one,Rat.cast_zero,mul_one,mul_zero]
      exact (graphWalkWeight_eq_sum_indicator w p hp.isPath).symm
    rw [htarget,hincidence]
    exact hw
  have htargetQ := rational_mem_finite_convexHull_of_forall_real_weights S target hcost
  obtain ⟨K,hK,coeff,z,hcoeff,hsum,hz,hcombo⟩ :=
    mem_convexHull_iff_exists_fintype.mp htargetQ
  let : Fintype K := hK
  have hindex (i : K) : ∃ j : J, incidence j = z i := by
    have hi : z i ∈ S := hz i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact ⟨j,hj⟩
  choose index hindexEq using hindex
  apply fair_of_rational_weighted_hamiltonian_family G
    (fun i => a (index i)) (fun i => b (index i)) (fun i => P (index i))
    (fun i => hP (index i)) coeff hcoeff hsum c hc
  intro e he
  have hh := congrFun hcombo e
  have hcoord (i : K) : z i e = if e ∈ (P (index i)).edges then (1 : ℚ) else 0 :=
    congrFun (hindexEq i).symm e
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hcoord,mul_ite,mul_one,mul_zero,
    target,if_pos he] using hh

#print axioms graphWalkWeight_eq_sum_indicator
#print axioms sum_edgeSet_indicator
#print axioms fair_of_forall_weighted_hamiltonian_witnesses
end GillibertFairTraversal
