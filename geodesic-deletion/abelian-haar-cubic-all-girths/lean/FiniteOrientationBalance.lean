import Mathlib

namespace GillibertGeodesicDeletion

/-- The sources and targets of a finite set of selected edges of an
injective successor orientation have equally many unbalanced vertices. -/
theorem card_orientation_boundary_eq {V : Type*} [DecidableEq V]
    (D : Finset V) (succ : V → V) (hinj : Function.Injective succ) :
    (D \ D.image succ).card = (D.image succ \ D).card := by
  rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm,
    Finset.card_image_of_injective D hinj]

theorem both_orientation_boundaries_nonempty {V : Type*} [DecidableEq V]
    (D : Finset V) (succ : V → V) (hinj : Function.Injective succ)
    (h : (D \ D.image succ).Nonempty ∨ (D.image succ \ D).Nonempty) :
    (D \ D.image succ).Nonempty ∧ (D.image succ \ D).Nonempty := by
  have heq := card_orientation_boundary_eq D succ hinj
  simp only [← Finset.card_pos] at h ⊢
  omega

#print axioms both_orientation_boundaries_nonempty
end GillibertGeodesicDeletion
