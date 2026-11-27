import EquivariantOddOrientation

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem equivariant_choices_equal_of_one_value
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (f g : V → V)
    (hf : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hg : ∀ (φ : G ≃g G) x, g (φ x) = φ (g x))
    (u : V) (hu : f u = g u) : ∀ x, f x = g x := by
  intro x
  obtain ⟨φ,hφ⟩ := hVT u x
  rw [← hφ,hf φ u,hg φ u,hu]

/-- Once one equivariant neighbour choice orients a two-factor
nonmutually, every equivariant neighbour choice is nonmutual.
No oddness assumption on the factor cycles is needed. -/
theorem equivariant_factor_selections_nonmutual_of_orientation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (f : V → V) (hf : ∀ x, F.Adj x (f x))
    (heqf : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hbij : Function.Bijective f) (hnonmut : ∀ x, f (f x) ≠ x)
    (g : V → V) (hg : ∀ x, F.Adj x (g x))
    (heqg : ∀ (φ : G ≃g G) x, g (φ x) = φ (g x)) :
    ∀ u, g (g u) ≠ u := by
  intro u hmut
  have hedge := degree_two_nonmutual_selection_orients_edges F hdeg f hf hbij hnonmut
  rcases (hedge u (g u)).mp (hg u) with he | he
  · have hfg := equivariant_choices_equal_of_one_value G hVT f g heqf heqg u he.symm
    apply hnonmut u
    rw [hfg (f u),hfg u,hmut]
  · have hfg : ∀ x, f (g x) = x := by
      intro x
      obtain ⟨φ,hφ⟩ := hVT u x
      rw [← hφ,heqg φ u,heqf φ (g u),← he]
    have hh := hfg (g u)
    rw [hmut] at hh
    exact hnonmut u ((congrArg f hh).trans he.symm)

#print axioms equivariant_factor_selections_nonmutual_of_orientation
end GillibertGeodesicDeletion
