import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Actual left translations for a graph whose adjacency is exactly
right multiplication by its generating set. No normality is assumed. -/
def rightGeneratorLeftTranslationIso
    {H : Type*} [Group H] (G : SimpleGraph H) (S : Set H)
    (hstep : ∀ x s, s∈S → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → ∃ s∈S, y=x*s) (k : H) : G ≃g G where
  toEquiv := Equiv.mulLeft k
  map_rel_iff' := by
    intro x y
    change G.Adj (k*x) (k*y) ↔ G.Adj x y
    constructor
    · intro h
      obtain ⟨s,hs,he⟩ := hall (k*x) (k*y) h
      have hy : y=x*s := mul_left_cancel (by simpa only [mul_assoc] using he)
      simpa only [hy] using hstep x s hs
    · intro h
      obtain ⟨s,hs,he⟩ := hall x y h
      simpa only [he,mul_assoc] using hstep (k*x) s hs

@[simp] theorem rightGeneratorLeftTranslationIso_apply
    {H : Type*} [Group H] (G : SimpleGraph H) (S : Set H)
    (hstep : ∀ x s, s∈S → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → ∃ s∈S, y=x*s) (k x : H) :
    rightGeneratorLeftTranslationIso G S hstep hall k x = k*x := rfl

#print axioms rightGeneratorLeftTranslationIso
end GillibertGeodesicDeletion
