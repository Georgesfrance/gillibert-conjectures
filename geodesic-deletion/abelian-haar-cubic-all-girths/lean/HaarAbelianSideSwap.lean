import HaarAbelianHalfSquareModel

namespace GillibertGeodesicDeletion
open SimpleGraph

def haarNegatingSideSwap {A : Type*} [AddCommGroup A] : A ⊕ A → A ⊕ A
  | .inl a => .inr (-a)
  | .inr b => .inl (-b)

/-- This involution preserves the original connection set S exactly:
the transformed cross difference is (-b)-(-a)=a-b. -/
def abelianHaarSideSwapIso {A : Type*} [AddCommGroup A] (S : Set A) :
    abelianHaarGraph S ≃g abelianHaarGraph S where
  toEquiv :=
    { toFun := haarNegatingSideSwap
      invFun := haarNegatingSideSwap
      left_inv := by intro x; cases x <;> simp [haarNegatingSideSwap]
      right_inv := by intro x; cases x <;> simp [haarNegatingSideSwap] }
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;>
      simp [abelianHaarGraph,haarNegatingSideSwap,sub_eq_add_neg,add_comm]

@[simp] theorem abelianHaarSideSwapIso_apply_left
    {A : Type*} [AddCommGroup A] (S : Set A) (a : A) :
    abelianHaarSideSwapIso S (Sum.inl a)=Sum.inr (-a) := rfl

@[simp] theorem abelianHaarSideSwapIso_apply_right
    {A : Type*} [AddCommGroup A] (S : Set A) (b : A) :
    abelianHaarSideSwapIso S (Sum.inr b)=Sum.inl (-b) := rfl

#print axioms abelianHaarSideSwapIso
end GillibertGeodesicDeletion
