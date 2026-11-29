import GraphWalkWeight
import Mathlib.Tactic.Linarith

/-! SOURCE ONLY until checked. Subtracting one constant from EVERY edge
preserves the normalized uniform-incidence Hamiltonian inequality. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem graphWalkWeight_sub_const
    {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ) (shift : ℝ)
    {a b : V} (p : G.Walk a b) :
    graphWalkWeight (fun e => w e - shift) p =
      graphWalkWeight w p - (p.length : ℝ) * shift := by
  induction p with
  | nil => simp [graphWalkWeight]
  | cons hab p ih =>
    rw [graphWalkWeight_cons,graphWalkWeight_cons,ih,Walk.length_cons]
    push_cast
    ring

theorem sum_edgeWeight_sub_const
    {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (shift : ℝ) :
    (∑ e : G.edgeSet, (w e.val - shift)) =
      (∑ e : G.edgeSet, w e.val) - (Fintype.card G.edgeSet : ℝ) * shift := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Transport a normalized-weight witness back to the original weights.
The scalar equation is the usual c=path_length/edge_count normalization. -/
theorem hamiltonian_weighted_bound_of_uniform_shift
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) (shift c : ℝ)
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian)
    (hc : c * (Fintype.card G.edgeSet : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ))
    (hbound : c * (∑ e : G.edgeSet, (w e.val - shift)) ≤
      graphWalkWeight (fun e => w e - shift) p) :
    c * (∑ e : G.edgeSet, w e.val) ≤ graphWalkWeight w p := by
  rw [sum_edgeWeight_sub_const,graphWalkWeight_sub_const,hp.length_eq] at hbound
  have heq : c * ((Fintype.card G.edgeSet : ℝ) * shift) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * shift := by rw [← mul_assoc,hc]
  nlinarith

#print axioms graphWalkWeight_sub_const
#print axioms hamiltonian_weighted_bound_of_uniform_shift
end GillibertFairTraversal
