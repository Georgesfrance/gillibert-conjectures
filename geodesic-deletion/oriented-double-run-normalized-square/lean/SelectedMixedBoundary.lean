import SelectedOrientationBalance

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- At a selected degree-two vertex, one matching neighbour and one
cycle neighbour force an orientation imbalance. -/
theorem matching_pair_forces_orientation_boundary
    {V : Type*} (H : SimpleGraph V) (σ : Equiv.Perm V)
    (x m f : V) (hN : H.neighborSet x = {m,f})
    (hmout : m ≠ σ x) (hmin : m ≠ σ.symm x)
    (hf : f = σ x ∨ f = σ.symm x)
    (hne : σ x ≠ σ.symm x) :
    (H.Adj x (σ x) ∧ ¬ H.Adj x (σ.symm x)) ∨
    (H.Adj x (σ.symm x) ∧ ¬ H.Adj x (σ x)) := by
  have hadj (y : V) : H.Adj x y ↔ y = m ∨ y = f := by
    change y ∈ H.neighborSet x ↔ _
    rw [hN]
    simp
  rcases hf with rfl | rfl
  · exact Or.inl ⟨(hadj _).mpr (Or.inr rfl),fun h =>
      ((hadj _).mp h).elim (fun he => hmin he.symm) (fun he => hne he.symm)⟩
  · exact Or.inr ⟨(hadj _).mpr (Or.inr rfl),fun h =>
      ((hadj _).mp h).elim (fun he => hmout he.symm) (fun he => hne he)⟩

/-- Concrete version for a selected subgraph of a matching/cycle
decomposition. No orbit or vertex-transitivity assumption is hidden. -/
theorem matching_pair_forces_orientation_boundary_of_decomposition
    {V : Type*} (G F M H : SimpleGraph V) (σ : Equiv.Perm V)
    (hHG : H ≤ G)
    (hdecomp : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x)
    (x m f : V) (hN : H.neighborSet x = {m,f}) (hmf : m ≠ f)
    (hM : M.Adj x m) (hunique : ∀ y, M.Adj x y → y = m)
    (hne : σ x ≠ σ.symm x) :
    (H.Adj x (σ x) ∧ ¬ H.Adj x (σ.symm x)) ∨
    (H.Adj x (σ.symm x) ∧ ¬ H.Adj x (σ x)) := by
  have hxf : H.Adj x f := by
    change f ∈ H.neighborSet x
    rw [hN]
    simp
  have hF : F.Adj x f := by
    rcases hdecomp x f (hHG hxf) with h | h
    · exact h
    · exact False.elim (hmf (hunique f h).symm)
  have hmo : m ≠ σ x := by
    intro he
    exact hdis x m hM ((horient x m).mpr (Or.inl he))
  have hmi : m ≠ σ.symm x := by
    intro he
    exact hdis x m hM ((horient x m).mpr (Or.inr he))
  exact matching_pair_forces_orientation_boundary H σ x m f hN hmo hmi
    ((horient x f).mp hF) hne

/-- A single matching edge at a selected degree-two vertex supplies
both internal orientation types, provided the excluded roots balance. -/
theorem selected_matching_vertex_supplies_both_internal_types
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M H : SimpleGraph V) (σ : Equiv.Perm V) (R : Set V)
    (hHG : H ≤ G)
    (hdecomp : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x)
    (hunique : ∀ x y z, M.Adj x y → M.Adj x z → y = z)
    (hne : ∀ x, σ x ≠ σ.symm x)
    (hR : ∀ x ∈ R, H.Adj x (σ x) ↔ H.Adj x (σ.symm x))
    (x m : V) (hM : M.Adj x m) (hH : H.Adj x m)
    (hpair : ∃ a b, a ≠ b ∧ H.neighborSet x = {a,b}) :
    (∃ y, y ∉ R ∧ H.Adj y (σ y) ∧ ¬ H.Adj y (σ.symm y)) ∧
    (∃ y, y ∉ R ∧ H.Adj y (σ.symm y) ∧ ¬ H.Adj y (σ y)) := by
  obtain ⟨a,b,hab,hN⟩ := hpair
  have hmm : m = a ∨ m = b := by
    have hh : m ∈ H.neighborSet x := hH
    simpa only [hN,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  have hex : (∃ y, H.Adj y (σ y) ∧ ¬ H.Adj y (σ.symm y)) ∨
      (∃ y, H.Adj y (σ.symm y) ∧ ¬ H.Adj y (σ y)) := by
    have localBoundary (f : V) (hN' : H.neighborSet x = {m,f}) (hmf : m ≠ f) :=
      matching_pair_forces_orientation_boundary_of_decomposition G F M H σ
        hHG hdecomp hdis horient x m f hN' hmf hM
        (fun y hy => hunique x y m hy hM) (hne x)
    have hh := hmm.elim
      (fun hm => localBoundary b (by simpa only [hm] using hN) (by simpa only [hm] using hab))
      (fun hm => localBoundary a (by simpa only [hm,Set.pair_comm] using hN)
        (by simpa only [hm] using hab.symm))
    exact hh.elim (fun h => Or.inl ⟨x,h⟩) (fun h => Or.inr ⟨x,h⟩)
  exact selected_orientation_has_both_boundaries_outside H σ R hR hex

#print axioms matching_pair_forces_orientation_boundary
#print axioms matching_pair_forces_orientation_boundary_of_decomposition
#print axioms selected_matching_vertex_supplies_both_internal_types
end GillibertGeodesicDeletion
