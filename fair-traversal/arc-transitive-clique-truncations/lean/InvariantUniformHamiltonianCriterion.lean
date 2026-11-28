import UniformHamiltonianCriterion
import AveragedTotalWeight

/-! SOURCE ONLY until checked. It suffices to construct actual global
Hamiltonian witnesses for weights invariant under the chosen finite
automorphism group. Averaging and exact Fair multiplicities are derived. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem fair_of_invariant_weighted_hamiltonian_witnesses
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Γ →* (G ≃g G)) (c : ℚ) (hc : 0 < c)
    (hbound : ∀ w : Sym2 V → ℝ,
      (∀ (g : Γ) (e : Sym2 V), w (e.map (ρ g)) = w e) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian ∧
        (c : ℝ) * (∑ e : G.edgeSet, w e.val) ≤ graphWalkWeight w p) :
    Fair G := by
  apply fair_of_forall_weighted_hamiltonian_witnesses G c hc
  exact arbitrary_weighted_bound_of_invariant_bound ρ (c : ℝ) hbound

theorem fair_of_invariant_uniform_weighted_hamiltonian_bound
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Γ →* (G ≃g G)) (hvertices : 2 ≤ Fintype.card V)
    (hedges : 0 < Fintype.card G.edgeSet)
    (hbound : ∀ w : Sym2 V → ℝ,
      (∀ (g : Γ) (e : Sym2 V), w (e.map (ρ g)) = w e) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian ∧
        (((Fintype.card V - 1 : ℕ) : ℝ) * (∑ e : G.edgeSet, w e.val)) /
          (Fintype.card G.edgeSet : ℝ) ≤ graphWalkWeight w p) :
    Fair G := by
  apply fair_of_uniform_weighted_hamiltonian_bound G hvertices hedges
  have hscaled : ∀ w : Sym2 V → ℝ,
      (∀ (g : Γ) (e : Sym2 V), w (e.map (ρ g)) = w e) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian ∧
        (((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card G.edgeSet : ℝ)) *
          (∑ e : G.edgeSet, w e.val) ≤ graphWalkWeight w p := by
    intro w hw
    obtain ⟨a,b,p,hp,hcost⟩ := hbound w hw
    refine ⟨a,b,p,hp,?_⟩
    convert hcost using 1; ring
  intro w
  obtain ⟨a,b,p,hp,hcost⟩ := arbitrary_weighted_bound_of_invariant_bound ρ _ hscaled w
  refine ⟨a,b,p,hp,?_⟩
  convert hcost using 1; ring

#print axioms fair_of_invariant_weighted_hamiltonian_witnesses
#print axioms fair_of_invariant_uniform_weighted_hamiltonian_bound
end GillibertFairTraversal
