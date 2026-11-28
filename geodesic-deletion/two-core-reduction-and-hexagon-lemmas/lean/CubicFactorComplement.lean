import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem cubic_two_factor_complement_degree_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hFG : F ≤ G) (hG : ∀ x, G.degree x = 3) (hF : ∀ x, F.degree x = 2) :
    ∀ x, (G \ F).degree x = 1 := by
  classical
  intro x
  have hsub : F.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    exact (G.mem_neighborFinset x y).mpr (hFG ((F.mem_neighborFinset x y).mp hy))
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_sdiff,
    Finset.card_sdiff]
  rw [Finset.inter_eq_left.mpr hsub]
  simp [hG,hF]

theorem two_factor_complement_decomposition
    {V : Type*} (G F : SimpleGraph V) (hFG : F ≤ G) : G = F ⊔ (G \ F) := by
  apply le_antisymm
  · intro x y hxy
    by_cases hF : F.Adj x y
    · exact Or.inl hF
    · exact Or.inr ⟨hxy,hF⟩
  · intro x y hxy
    exact hxy.elim (fun h => hFG h) (fun h => h.1)

theorem two_factor_complement_disjoint
    {V : Type*} (G F : SimpleGraph V) :
    ∀ x y, (G \ F).Adj x y → ¬ F.Adj x y := by
  intro x y hxy
  exact hxy.2

theorem two_factor_complement_invariant
    {V : Type*} (G F : SimpleGraph V)
    (hF : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y) :
    ∀ (φ : G ≃g G) x y, (G \ F).Adj (φ x) (φ y) ↔ (G \ F).Adj x y := by
  intro φ x y
  have hG : G.Adj (φ x) (φ y) ↔ G.Adj x y := by
    constructor
    · intro h
      simpa using φ.symm.toHom.map_adj h
    · exact φ.toHom.map_adj
  change (G.Adj (φ x) (φ y) ∧ ¬ F.Adj (φ x) (φ y)) ↔
    (G.Adj x y ∧ ¬ F.Adj x y)
  rw [hG,hF φ x y]

#print axioms cubic_two_factor_complement_degree_one
#print axioms two_factor_complement_invariant
end GillibertGeodesicDeletion
