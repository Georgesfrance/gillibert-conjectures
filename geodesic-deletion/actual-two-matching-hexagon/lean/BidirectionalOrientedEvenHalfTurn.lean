import OrientedEvenFactorHalfTurn

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- An equivariant nonmutual orientation supplies a half-turn in either
cycle direction. The initial direction is derived, not assumed. -/
theorem even_factor_cycle_half_turn_of_orientation_any_direction
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (f : V → V) (hf : ∀ x, F.Adj x (f x))
    (heq : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hbij : Function.Bijective f) (hnonmut : ∀ x, f (f x) ≠ x)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle) (r : ℕ) (hlen : c.length = 2*r) :
    ∃ χ : G ≃g G, χ u = c.getVert r ∧ χ (c.getVert r) = u ∧
      ∀ i, i ≤ r → χ (c.getVert i) = c.getVert (i+r) := by
  have hthree := hc.three_le_length
  have hedge := degree_two_nonmutual_selection_orients_edges F hdeg f hf hbij hnonmut
  have hfirst : F.Adj u (c.getVert 1) := by
    simpa only [Walk.getVert_zero] using c.adj_getVert_succ (by omega : 0 < c.length)
  rcases (hedge u (c.getVert 1)).mp hfirst with he | he
  · exact even_factor_cycle_half_turn_of_equivariant_orientation G F hdeg hVT hinv
      f hf heq hbij hnonmut c hc r hlen he
  · let σ : Equiv.Perm V := Equiv.ofBijective f hbij
    have hgf : ∀ x, F.Adj x (σ.symm x) := by
      intro x
      have hh := (hf (σ.symm x)).symm
      change F.Adj (σ (σ.symm x)) (σ.symm x) at hh
      simpa only [σ.apply_symm_apply] using hh
    have hgeq : ∀ (φ : G ≃g G) x, σ.symm (φ x) = φ (σ.symm x) := by
      intro φ x
      apply σ.injective
      have hh := heq φ (σ.symm x)
      change σ (φ (σ.symm x)) = φ (σ (σ.symm x)) at hh
      simpa only [σ.apply_symm_apply] using hh.symm
    have hgnonmut : ∀ x, σ.symm (σ.symm x) ≠ x := by
      intro x hx
      apply hnonmut x
      change σ (σ x) = x
      have hh := congrArg σ (congrArg σ hx)
      simpa only [σ.apply_symm_apply] using hh.symm
    have hcfirst : c.getVert 1 = σ.symm u := by
      apply σ.injective
      change f (c.getVert 1) = σ (σ.symm u)
      simpa only [σ.apply_symm_apply] using he.symm
    exact even_factor_cycle_half_turn_of_equivariant_orientation G F hdeg hVT hinv
      σ.symm hgf hgeq σ.symm.bijective hgnonmut c hc r hlen hcfirst

#print axioms even_factor_cycle_half_turn_of_orientation_any_direction
end GillibertGeodesicDeletion
