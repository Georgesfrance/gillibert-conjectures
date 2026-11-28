import HamiltonianWeightedCriterion
import UniformWeightShift

/-! SOURCE ONLY until checked. Normalize the global criterion by the
actual Hamiltonian length and actual edge count, deriving rational c. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem fair_of_uniform_weighted_hamiltonian_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hvertices : 2 ≤ Fintype.card V)
    (hedges : 0 < Fintype.card G.edgeSet)
    (hweighted : ∀ w : Sym2 V → ℝ, ∃ a b : V, ∃ p : G.Walk a b,
      p.IsHamiltonian ∧
        (((Fintype.card V - 1 : ℕ) : ℝ) * (∑ e : G.edgeSet, w e.val)) /
          (Fintype.card G.edgeSet : ℝ) ≤ graphWalkWeight w p) :
    Fair G := by
  let c : ℚ := ((Fintype.card V - 1 : ℕ) : ℚ) / (Fintype.card G.edgeSet : ℚ)
  have hn : (0 : ℚ) < ((Fintype.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  have hm : (0 : ℚ) < (Fintype.card G.edgeSet : ℚ) := by exact_mod_cast hedges
  have hc : 0 < c := div_pos hn hm
  apply fair_of_forall_weighted_hamiltonian_witnesses G c hc
  intro w
  obtain ⟨a,b,p,hp,hbound⟩ := hweighted w
  refine ⟨a,b,p,hp,?_⟩
  have hcast : (c : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) /
      (Fintype.card G.edgeSet : ℝ) := by simp only [c,Rat.cast_div,Rat.cast_natCast]
  rw [hcast]
  convert hbound using 1; ring

#print axioms fair_of_uniform_weighted_hamiltonian_bound
end GillibertFairTraversal
