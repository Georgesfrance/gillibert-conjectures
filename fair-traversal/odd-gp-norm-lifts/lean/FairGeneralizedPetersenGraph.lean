import Mathlib

namespace GillibertFairTraversal.GeneralizedPetersen
open SimpleGraph

/-- Actual GP(n,k), with false for the outer ring and true for the inner. -/
def step (n k : ℕ) (b : Bool) (x : ZMod n) : ZMod n :=
  x + if b then (k : ZMod n) else 1

def graph (n k : ℕ) : SimpleGraph (Bool × ZMod n) where
  Adj x y := x≠y ∧
    ((x.1=y.1 ∧ (y.2=step n k x.1 x.2 ∨ x.2=step n k x.1 y.2)) ∨
      (x.1≠y.1 ∧ x.2=y.2))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with ⟨hb,hstep⟩ | ⟨hb,hcoord⟩
    · apply Or.inl
      refine ⟨hb.symm,?_⟩
      rw [← hb]
      exact hstep.symm
    · exact Or.inr ⟨hb.symm,hcoord.symm⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance (n k : ℕ) : DecidableRel (graph n k).Adj := fun x y =>
  inferInstanceAs (Decidable (x≠y ∧
    ((x.1=y.1 ∧ (y.2=step n k x.1 x.2 ∨ x.2=step n k x.1 y.2)) ∨
      (x.1≠y.1 ∧ x.2=y.2))))

theorem spoke_adj (n k : ℕ) (i : ZMod n) :
    (graph n k).Adj (false,i) (true,i) :=
  ⟨by simp,Or.inr ⟨by simp,rfl⟩⟩

#print axioms graph
#print axioms spoke_adj
end GillibertFairTraversal.GeneralizedPetersen
