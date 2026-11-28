import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- Actual cyclic voltage graph. The inequality guard removes loops even
for degenerate p; the intended Fair theorem will assume p>=3. -/
def bundle {V : Type*} (H : SimpleGraph V) (p : ℕ)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v) : SimpleGraph (V × ZMod p) where
  Adj x y := x ≠ y ∧
    ((x.1=y.1 ∧ (y.2=x.2+1 ∨ x.2=y.2+1)) ∨
      (H.Adj x.1 y.1 ∧ y.2=x.2+α x.1 y.1))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with ⟨heq,hphase⟩ | ⟨he,hphase⟩
    · exact Or.inl ⟨heq.symm,hphase.elim Or.inr Or.inl⟩
    · apply Or.inr
      refine ⟨he.symm,?_⟩
      rw [hphase,hα _ _ he]
      abel⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℕ) [DecidableEq (ZMod p)] (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v) :
    DecidableRel (bundle H p α hα).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧
    ((x.1=y.1 ∧ (y.2=x.2+1 ∨ x.2=y.2+1)) ∨
      (H.Adj x.1 y.1 ∧ y.2=x.2+α x.1 y.1))))

theorem external_edge {V : Type*} (H : SimpleGraph V) (p : ℕ)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (h : H.Adj u v) (s : ZMod p) :
    (bundle H p α hα).Adj (u,s) (v,s+α u v) := by
  refine ⟨?_,Or.inr ⟨h,rfl⟩⟩
  intro heq
  exact h.ne (congrArg Prod.fst heq)

theorem vertical_edge_of_one_ne_zero {V : Type*} (H : SimpleGraph V) (p : ℕ)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    (h1 : (1 : ZMod p) ≠ 0) (u : V) (s : ZMod p) :
    (bundle H p α hα).Adj (u,s) (u,s+1) := by
  refine ⟨?_,Or.inl ⟨rfl,Or.inl rfl⟩⟩
  intro heq
  have hh : s=s+1 := congrArg Prod.snd heq
  have hh' : s+0=s+1 := by simpa only [add_zero] using hh
  have hz : (0 : ZMod p)=1 := add_left_cancel hh'
  exact h1 hz.symm

#print axioms external_edge
#print axioms vertical_edge_of_one_ne_zero
end GillibertFairTraversal.CyclicVoltage
