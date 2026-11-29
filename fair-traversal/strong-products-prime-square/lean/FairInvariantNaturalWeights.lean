import FairNaturalWeightedCriterion
import AveragedTotalWeight

namespace GillibertFairTraversal
open SimpleGraph

private theorem walk_weight_scale {V : Type} {G : SimpleGraph V} (s : ℝ) (w : Sym2 V → ℝ)
    {a b : V} (p : G.Walk a b) :
    graphWalkWeight (fun e => s * w e) p = s * graphWalkWeight w p := by
  induction p with
  | nil => simp [graphWalkWeight]
  | cons h p ih => simp only [graphWalkWeight_cons, ih, mul_add]

theorem fair_iff_invariant_natural_weighted_bound
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Γ →* (G ≃g G))
    (hn : 2 ≤ Fintype.card V) (he : 0 < Fintype.card G.edgeSet) :
    Fair G ↔ ∀ z : Sym2 V → ℕ, (∀ g e, z (e.map (ρ g)) = z e) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian ∧
        (((Fintype.card V-1 : ℕ) : ℝ)*(∑ e : G.edgeSet,(z e.val : ℝ))) /
          (Fintype.card G.edgeSet : ℝ) ≤ graphWalkWeight (fun e => (z e : ℝ)) p := by
  classical
  constructor
  · intro fair z _
    exact (fair_iff_natural_weighted_hamiltonian_bound G hn he).mp fair z
  intro bound
  apply fair_of_natural_weighted_hamiltonian_bound G hn he
  intro z
  let w (e : Sym2 V) : ℝ := z e
  let Z (e : Sym2 V) := ∑ g : Γ, z (e.map (ρ g))
  let k : ℝ := Fintype.card Γ
  have pos : 0 < k := by
    dsimp [k]
    exact_mod_cast Fintype.card_pos (α := Γ)
  have scale (e : Sym2 V) : (Z e : ℝ) = k * averagedEdgeWeight ρ w e := by
    unfold Z averagedEdgeWeight
    push_cast
    change _ = k * (_ / k)
    field_simp [pos.ne']
    rfl
  have inv (g : Γ) (e : Sym2 V) : Z (e.map (ρ g)) = Z e := by
    exact_mod_cast (show (Z (e.map (ρ g)) : ℝ) = Z e by
      rw [scale,scale,averagedEdgeWeight_invariant])
  obtain ⟨a,b,p,hp,h⟩ := bound Z inv
  simp_rw [scale] at h
  rw [← Finset.mul_sum, averagedEdgeWeight_total, walk_weight_scale] at h
  let T := (((Fintype.card V-1 : ℕ) : ℝ)*(∑ e : G.edgeSet,w e.val)) / (Fintype.card G.edgeSet : ℝ)
  have hT : T ≤ graphWalkWeight (averagedEdgeWeight ρ w) p := by
    apply (mul_le_mul_iff_right₀ pos).mp
    calc
      k * T = _ := by unfold T; ring
      _ ≤ _ := h
  obtain ⟨g,hham,hh⟩ := exists_hamiltonian_translate_ge_of_averaged ρ w p hp T hT
  exact ⟨_,_,_,hham,hh⟩

#print axioms fair_iff_invariant_natural_weighted_bound
end GillibertFairTraversal
