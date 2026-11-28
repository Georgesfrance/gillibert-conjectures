import Mathlib
import FairCyclicVoltageResidueStep

/-! SOURCE ONLY: CRT model for the odd involutory GP construction.
No compilation or Hamiltonian claim has been made for this source.
false = outer u, true = inner v. The first coordinate has circumference
r; the second has circumference s. The permitted forward steps are
(+1,+1) on u and (+1,-1) on v. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph

abbrev Coord (r s : ℕ) := ZMod r × ZMod s
abbrev Vertex (r s : ℕ) := Bool × Coord r s

def step {r s : ℕ} (b : Bool) (x : Coord r s) : Coord r s :=
  if b then (x.1+1,x.2-1) else (x.1+1,x.2+1)

def graph (r s : ℕ) : SimpleGraph (Vertex r s) where
  Adj x y := x≠y ∧
    ((x.1=y.1 ∧ (y.2=step x.1 x.2 ∨ x.2=step x.1 y.2)) ∨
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

instance (r s : ℕ) : DecidableRel (graph r s).Adj := fun x y =>
  inferInstanceAs (Decidable (x≠y ∧
    ((x.1=y.1 ∧ (y.2=step x.1 x.2 ∨ x.2=step x.1 y.2)) ∨
      (x.1≠y.1 ∧ x.2=y.2))))

theorem spoke_adj (r s : ℕ) (a : ZMod r) (y : ZMod s) :
    (graph r s).Adj (false,(a,y)) (true,(a,y)) :=
  ⟨by simp,Or.inr ⟨by simp,rfl⟩⟩

theorem forward_adj (r s : ℕ) (hr : 3 ≤ r) (b : Bool) (x : Coord r s) :
    (graph r s).Adj (b,x) (b,step b x) := by
  have hone : (1 : ZMod r)≠0 := CyclicVoltage.cyclic_one_ne_zero r hr
  have hfst : (step b x).1=x.1+1 := by cases b <;> rfl
  have hne : (b,x)≠(b,step b x) := by
    intro he
    have hc := congrArg (fun v : Vertex r s => v.2.1) he
    rw [hfst] at hc
    apply hone
    apply add_left_cancel (a := x.1)
    simpa using hc.symm
  exact ⟨hne,Or.inl ⟨rfl,Or.inl rfl⟩⟩

theorem outer_forward_adj (r s : ℕ) (hr : 3 ≤ r)
    (a : ZMod r) (y : ZMod s) :
    (graph r s).Adj (false,(a,y)) (false,(a+1,y+1)) :=
  forward_adj r s hr false (a,y)

theorem inner_forward_adj (r s : ℕ) (hr : 3 ≤ r)
    (a : ZMod r) (y : ZMod s) :
    (graph r s).Adj (true,(a,y)) (true,(a+1,y-1)) :=
  forward_adj r s hr true (a,y)

theorem inner_backward_adj (r s : ℕ) (hr : 3 ≤ r)
    (a : ZMod r) (y : ZMod s) :
    (graph r s).Adj (true,(a,y)) (true,(a-1,y+1)) := by
  have h := (inner_forward_adj r s hr (a-1) (y+1)).symm
  simpa using h

#print axioms spoke_adj
#print axioms forward_adj
#print axioms inner_backward_adj
end GillibertFairTraversal.OddGPCRT
