import HaarAbelianSideSwap

namespace GillibertGeodesicDeletion
open SimpleGraph

def haarTranslate {A : Type*} [AddCommGroup A] (t : A) : A ⊕ A → A ⊕ A
  | .inl a => .inl (a+t)
  | .inr b => .inr (b+t)

def abelianHaarTranslationIso {A : Type*} [AddCommGroup A] (S : Set A) (t : A) :
    abelianHaarGraph S ≃g abelianHaarGraph S where
  toEquiv :=
    { toFun := haarTranslate t
      invFun := haarTranslate (-t)
      left_inv := by intro x; cases x <;> simp [haarTranslate,add_assoc]
      right_inv := by intro x; cases x <;> simp [haarTranslate,add_assoc] }
  map_rel_iff' := by
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b => rfl
      | inr b =>
        change ((a+t)-(b+t) ∈ S) ↔ a-b ∈ S
        have he : (a+t)-(b+t) = a-b := by abel
        rw [he]
    | inr a =>
      cases y with
      | inl b =>
        change ((b+t)-(a+t) ∈ S) ↔ b-a ∈ S
        have he : (b+t)-(a+t) = b-a := by abel
        rw [he]
      | inr b => rfl

theorem abelianHaarGraph_vertexTransitive
    {A : Type*} [AddCommGroup A] (S : Set A) :
    ∀ x y,∃ φ : abelianHaarGraph S ≃g abelianHaarGraph S,φ x = y := by
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      refine ⟨abelianHaarTranslationIso S (b-a),?_⟩
      change Sum.inl (a+(b-a)) = Sum.inl b
      congr 1
      abel
    | inr b =>
      refine ⟨(abelianHaarSideSwapIso S).trans (abelianHaarTranslationIso S (b+a)),?_⟩
      change Sum.inr (-a+(b+a)) = Sum.inr b
      congr 1
      abel
  | inr a =>
    cases y with
    | inl b =>
      refine ⟨(abelianHaarSideSwapIso S).trans (abelianHaarTranslationIso S (b+a)),?_⟩
      change Sum.inl (-a+(b+a)) = Sum.inl b
      congr 1
      abel
    | inr b =>
      refine ⟨abelianHaarTranslationIso S (b-a),?_⟩
      change Sum.inr (a+(b-a)) = Sum.inr b
      congr 1
      abel

#print axioms abelianHaarGraph_vertexTransitive
end GillibertGeodesicDeletion
