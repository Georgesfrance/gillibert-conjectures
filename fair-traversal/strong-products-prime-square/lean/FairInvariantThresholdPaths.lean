import FairNaturalIntegerCriterion
import FairInvariantNaturalWeights

namespace GillibertFairTraversal
open SimpleGraph Finset

private theorem count_levels (m w : ℕ) (hw : w ≤ m) :
    (∑ i ∈ range m, if i < w then 1 else 0 : ℕ) = w := by
  have h : (range m).filter (· < w) = range w := by
    ext i
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    omega
  simp [← Finset.sum_filter, h]

private theorem walk_levels {E : Type} (w : E → ℕ) (m : ℕ) (hm : ∀ e, w e ≤ m)
    (l : List E) :
    (∑ i ∈ range m, (l.map (fun e => if i < w e then 1 else (0 : ℕ))).sum) =
      (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, count_levels m _ (hm x)]

/-- A single Hamiltonian path meeting the proportional quota at every price
threshold suffices for that invariant price assignment. -/
theorem fair_of_invariant_threshold_paths
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Γ →* (G ≃g G))
    (hn : 2 ≤ Fintype.card V) (he : 0 < Fintype.card G.edgeSet)
    (paths : ∀ z : Sym2 V → ℕ, (∀ g e, z (e.map (ρ g)) = z e) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian ∧ ∀ i : ℕ,
        (Fintype.card V - 1) * (∑ e : G.edgeSet, if i < z e.val then 1 else 0) ≤
        Fintype.card G.edgeSet * (p.edges.map (fun e => if i < z e then 1 else (0 : ℕ))).sum) :
    Fair G := by
  classical
  apply (fair_iff_invariant_natural_weighted_bound G ρ hn he).mpr
  intro z hz
  obtain ⟨a,b,p,hp,h⟩ := paths z hz
  refine ⟨a,b,p,hp,(natural_uniform_bound_iff_cross_multiplied G he z p).mpr ?_⟩
  let m := univ.sup z
  have hm (e) : z e ≤ m := Finset.le_sup (mem_univ e)
  have acc := Finset.sum_le_sum (s := range m) (fun i _ => h i)
  simp only [← Finset.mul_sum, walk_levels z m hm] at acc
  rw [Finset.sum_comm] at acc
  simpa only [count_levels m _ (hm _), graphWalkNaturalWeight] using acc

#print axioms fair_of_invariant_threshold_paths
end GillibertFairTraversal
