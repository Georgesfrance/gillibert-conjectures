import HaarAbelianHalfSquareModel

namespace GillibertGeodesicDeletion
open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- The actual right degree is the size of S, with no regularity assumption. -/
theorem abelianHaarGraph_right_degree
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (b : A) :
    (abelianHaarGraph (S : Set A)).degree (Sum.inr b)=S.card := by
  classical
  let H := abelianHaarGraph (S : Set A)
  let f : ↥S → H.neighborSet (Sum.inr b) := fun s =>
    ⟨Sum.inl (b+s.val),by
      change (b+s.val)-b ∈ S
      simpa only [add_sub_cancel_left] using s.property⟩
  have hinj : Function.Injective f := by
    intro s t he
    exact Subtype.ext (add_left_cancel (Sum.inl.inj (congrArg Subtype.val he)))
  have hsurj : Function.Surjective f := by
    intro z
    cases hz : z.val with
    | inl a =>
      have ha : a-b ∈ S := by
        have h := z.property
        rw [hz] at h
        exact h
      refine ⟨⟨a-b,ha⟩,?_⟩
      apply Subtype.ext
      change Sum.inl (b+(a-b))=z.val
      rw [hz]
      congr 1
      abel
    | inr a =>
      have h := z.property
      rw [hz] at h
      exact h.elim
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  rw [Fintype.card_coe,H.card_neighborSet_eq_degree] at hc
  exact hc.symm

theorem abelianHaarGraph_left_degree
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (a : A) :
    (abelianHaarGraph (S : Set A)).degree (Sum.inl a)=S.card := by
  classical
  let H := abelianHaarGraph (S : Set A)
  let f : ↥S → H.neighborSet (Sum.inl a) := fun s =>
    ⟨Sum.inr (a-s.val),by
      change a-(a-s.val) ∈ S
      simpa only [sub_sub_cancel] using s.property⟩
  have hinj : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    have hh := Sum.inr.inj (congrArg Subtype.val he)
    have := congrArg (fun z => a-z) hh
    simpa only [sub_sub_cancel] using this
  have hsurj : Function.Surjective f := by
    intro z
    cases hz : z.val with
    | inr b =>
      have hb : a-b ∈ S := by
        have h := z.property
        rw [hz] at h
        exact h
      refine ⟨⟨a-b,hb⟩,?_⟩
      apply Subtype.ext
      change Sum.inr (a-(a-b))=z.val
      simpa only [sub_sub_cancel] using hz.symm
    | inl b =>
      have h := z.property
      rw [hz] at h
      exact h.elim
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  rw [Fintype.card_coe,H.card_neighborSet_eq_degree] at hc
  exact hc.symm

theorem abelianHaarGraph_degree_eq_card
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (x : A ⊕ A) :
    (abelianHaarGraph (S : Set A)).degree x=S.card := by
  cases x with
  | inl a => exact abelianHaarGraph_left_degree S a
  | inr b => exact abelianHaarGraph_right_degree S b

#print axioms abelianHaarGraph_right_degree
#print axioms abelianHaarGraph_left_degree
#print axioms abelianHaarGraph_degree_eq_card
end GillibertGeodesicDeletion
