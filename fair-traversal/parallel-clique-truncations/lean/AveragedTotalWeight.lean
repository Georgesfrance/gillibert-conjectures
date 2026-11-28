import InvariantWeightAveraging
import Mathlib.Algebra.BigOperators.Field

/-! SOURCE ONLY until checked. Averaging preserves the total edge weight,
so a uniform-incidence target has the same value before and after it. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem averagedEdgeWeight_total {V Γ : Type*} [Group Γ] [Fintype Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    (ρ : Γ →* (G ≃g G)) (w : Sym2 V → ℝ) :
    (∑ e : G.edgeSet, averagedEdgeWeight ρ w e.val) =
      ∑ e : G.edgeSet, w e.val := by
  have hsum (g : Γ) : (∑ e : G.edgeSet, w (e.val.map (ρ g))) =
      ∑ e : G.edgeSet, w e.val := by
    apply Fintype.sum_equiv (ρ g).mapEdgeSet
    intro e
    rfl
  have hc : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Γ)
  unfold averagedEdgeWeight
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hsum]
  simp [hc]

/-- A GLOBAL bound for invariant weights implies that global bound for
all weights, with the same uniform-edge target. This does not supply the
required invariant-weight witness and does not assert Fair. -/
theorem arbitrary_weighted_bound_of_invariant_bound
    {V Γ : Type*} [DecidableEq V] [Group Γ] [Fintype Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    (ρ : Γ →* (G ≃g G)) (c : ℝ)
    (hbound : ∀ w : Sym2 V → ℝ,
      (∀ (g : Γ) (e : Sym2 V), w (e.map (ρ g)) = w e) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian ∧
        c * (∑ e : G.edgeSet, w e.val) ≤ graphWalkWeight w p) :
    ∀ w : Sym2 V → ℝ, ∃ a b : V, ∃ p : G.Walk a b,
      p.IsHamiltonian ∧ c * (∑ e : G.edgeSet, w e.val) ≤ graphWalkWeight w p := by
  intro w
  obtain ⟨a,b,p,hp,hT⟩ := hbound (averagedEdgeWeight ρ w)
    (fun g e => averagedEdgeWeight_invariant ρ w e g)
  rw [averagedEdgeWeight_total] at hT
  obtain ⟨g,hg,hcost⟩ := exists_hamiltonian_translate_ge_of_averaged
    ρ w p hp (c * (∑ e : G.edgeSet, w e.val)) hT
  exact ⟨_,_,p.map (ρ g).toHom,hg,hcost⟩

#print axioms averagedEdgeWeight_total
#print axioms arbitrary_weighted_bound_of_invariant_bound
end GillibertFairTraversal
