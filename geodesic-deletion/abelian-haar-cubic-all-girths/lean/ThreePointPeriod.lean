import Mathlib

namespace GillibertGeodesicDeletion

private theorem period_at_first {A : Type*} [AddCommGroup A]
    (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hm : ∀ x, x = 0 ∨ x = a ∨ x = b → a+x = 0 ∨ a+x = a ∨ a+x = b) :
    b = -a := by
  have htwo := hm a (Or.inr (Or.inl rfl))
  have hthird := hm b (Or.inr (Or.inr rfl))
  rcases htwo with htwo | htwo | htwo
  · rcases hthird with hthird | hthird | hthird
    · exact False.elim (hab (add_left_cancel (htwo.trans hthird.symm)))
    · exact False.elim (hb (add_left_cancel (hthird.trans (add_zero a).symm)))
    · exact False.elim (ha (add_right_cancel (hthird.trans (zero_add b).symm)))
  · exact False.elim (ha (add_left_cancel (htwo.trans (add_zero a).symm)))
  · rcases hthird with hthird | hthird | hthird
    · calc
        b = (a+b)-a := by abel
        _ = -a := by rw [hthird]; simp
    · exact False.elim (hb (add_left_cancel (hthird.trans (add_zero a).symm)))
    · exact False.elim (ha (add_right_cancel (hthird.trans (zero_add b).symm)))

/-- A three-point set containing zero and stable under a nonzero translation
must have its other two points opposite. No finite-group assumption is needed. -/
theorem three_point_translation_forces_opposites {A : Type*} [AddCommGroup A]
    (a b h : A) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hh : h ≠ 0)
    (hm : ∀ x, x = 0 ∨ x = a ∨ x = b → h+x = 0 ∨ h+x = a ∨ h+x = b) :
    b = -a := by
  have hmem := hm 0 (Or.inl rfl)
  simp only [add_zero] at hmem
  rcases hmem with he | he | he
  · exact False.elim (hh he)
  · subst h
    exact period_at_first a b ha hb hab hm
  · subst h
    have hab' : b ≠ a := Ne.symm hab
    have hswap := period_at_first b a hb ha hab' (by
      intro x hx
      have ht := hm x (by aesop)
      aesop)
    calc
      b = -(-b) := by simp
      _ = -a := congrArg Neg.neg hswap.symm

#print axioms three_point_translation_forces_opposites
end GillibertGeodesicDeletion
