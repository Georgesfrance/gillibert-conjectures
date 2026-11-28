import FairGeneralizedPetersenGraph

namespace GillibertFairTraversal.GeneralizedPetersen
open SimpleGraph

theorem opposite_signed_steps_iff (n : ℕ) (x y c : ZMod n) :
    (y=x+ -c ∨ x=y+ -c) ↔ (y=x+c ∨ x=y+c) := by
  constructor
  · rintro (h | h)
    · right
      calc x = (x+ -c)+c := by abel
           _ = y+c := by rw [h]
    · left
      calc y = (y+ -c)+c := by abel
           _ = x+c := by rw [h]
  · rintro (h | h)
    · right
      calc x = (x+c)+ -c := by abel
           _ = y+ -c := by rw [h]
    · left
      calc y = (y+c)+ -c := by abel
           _ = x+ -c := by rw [h]

theorem adjacency_opposite_step_iff (n k l : ℕ)
    (h : (l : ZMod n)= -(k : ZMod n)) (x y : Bool × ZMod n) :
    (graph n l).Adj x y ↔ (graph n k).Adj x y := by
  have hsteps (b : Bool) (a c : ZMod n) :
      (c=step n l b a ∨ a=step n l b c) ↔
        (c=step n k b a ∨ a=step n k b c) := by
    cases b
    · rfl
    · change (c=a+(l : ZMod n) ∨ a=c+(l : ZMod n)) ↔
        (c=a+(k : ZMod n) ∨ a=c+(k : ZMod n))
      rw [h]
      exact opposite_signed_steps_iff n a c (k : ZMod n)
  change (x≠y ∧ ((x.1=y.1 ∧ _) ∨ (x.1≠y.1 ∧ x.2=y.2))) ↔
    (x≠y ∧ ((x.1=y.1 ∧ _) ∨ (x.1≠y.1 ∧ x.2=y.2)))
  exact and_congr Iff.rfl
    (or_congr (and_congr Iff.rfl (hsteps x.1 x.2 y.2)) Iff.rfl)

/-- The actual graphs with opposite inner steps are identical up to
the identity equivalence on their vertex set; only the two signed inner
edge directions are exchanged. No parity, unit, or size assumption. -/
def oppositeStepIso (n k l : ℕ) (h : (l : ZMod n)= -(k : ZMod n)) :
    graph n k ≃g graph n l where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro x y
    exact adjacency_opposite_step_iff n k l h x y

@[simp] theorem oppositeStepIso_apply (n k l : ℕ) (h)
    (x : Bool × ZMod n) : oppositeStepIso n k l h x=x := rfl

@[simp] theorem oppositeStepIso_symm_apply (n k l : ℕ) (h)
    (x : Bool × ZMod n) : (oppositeStepIso n k l h).symm x=x := rfl

#print axioms adjacency_opposite_step_iff
#print axioms oppositeStepIso
end GillibertFairTraversal.GeneralizedPetersen
