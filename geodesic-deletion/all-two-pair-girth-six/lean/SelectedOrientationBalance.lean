import FiniteOrientationBalance

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A finite selected graph has both types of unbalanced vertices for
any permutation orientation, as soon as it has either type. -/
theorem selected_orientation_has_both_boundaries
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (σ : Equiv.Perm V)
    (hex : (∃ x, H.Adj x (σ x) ∧ ¬ H.Adj x (σ.symm x)) ∨
      (∃ x, H.Adj x (σ.symm x) ∧ ¬ H.Adj x (σ x))) :
    (∃ x, H.Adj x (σ x) ∧ ¬ H.Adj x (σ.symm x)) ∧
    (∃ x, H.Adj x (σ.symm x) ∧ ¬ H.Adj x (σ x)) := by
  classical
  let D := Finset.univ.filter (fun x => H.Adj x (σ x))
  have hD (x : V) : x ∈ D ↔ H.Adj x (σ x) := by simp [D]
  have hI (x : V) : x ∈ D.image σ ↔ H.Adj x (σ.symm x) := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa using (hD y).mp hy |>.symm
    · intro hx
      apply Finset.mem_image.mpr
      refine ⟨σ.symm x,?_,by simp⟩
      apply (hD _).mpr
      simpa using hx.symm
  have hout : (D \ D.image σ).Nonempty ↔
      ∃ x, H.Adj x (σ x) ∧ ¬ H.Adj x (σ.symm x) := by
    simp only [Finset.Nonempty,Finset.mem_sdiff,hD,hI]
  have hin : (D.image σ \ D).Nonempty ↔
      ∃ x, H.Adj x (σ.symm x) ∧ ¬ H.Adj x (σ x) := by
    simp only [Finset.Nonempty,Finset.mem_sdiff,hD,hI]
  have hh := both_orientation_boundaries_nonempty D σ σ.injective
    (hex.elim (fun h => Or.inl (hout.mpr h)) (fun h => Or.inr (hin.mpr h)))
  exact ⟨hout.mp hh.1,hin.mp hh.2⟩

/-- If the roots are balanced, both witnesses are internal vertices.
This is the form used for a selected equal-arm theta. -/
theorem selected_orientation_has_both_boundaries_outside
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (σ : Equiv.Perm V) (R : Set V)
    (hR : ∀ x ∈ R, H.Adj x (σ x) ↔ H.Adj x (σ.symm x))
    (hex : (∃ x, H.Adj x (σ x) ∧ ¬ H.Adj x (σ.symm x)) ∨
      (∃ x, H.Adj x (σ.symm x) ∧ ¬ H.Adj x (σ x))) :
    (∃ x, x ∉ R ∧ H.Adj x (σ x) ∧ ¬ H.Adj x (σ.symm x)) ∧
    (∃ x, x ∉ R ∧ H.Adj x (σ.symm x) ∧ ¬ H.Adj x (σ x)) := by
  obtain ⟨⟨x,hxo,hxi⟩,⟨y,hyi,hyo⟩⟩ :=
    selected_orientation_has_both_boundaries H σ hex
  exact ⟨⟨x,(fun hx => hxi ((hR x hx).mp hxo)),hxo,hxi⟩,
    ⟨y,(fun hy => hyo ((hR y hy).mpr hyi)),hyi,hyo⟩⟩

#print axioms selected_orientation_has_both_boundaries
#print axioms selected_orientation_has_both_boundaries_outside
end GillibertGeodesicDeletion
