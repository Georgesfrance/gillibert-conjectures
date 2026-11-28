import FairCyclicTwoChoiceGraph
import FairCyclicTwoGeneratorUnitDifference
import FairCyclicVoltageResidueStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! SOURCE ONLY. Open macros have a real coordinate equivalence.
The branch block is arbitrary; all other fixed choices are parameters. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open scoped BigOperators

def blockAt {c : ℕ} (branch : ZMod c) (i : ℕ) : ZMod c := branch+1+i

def macroPrefix {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (i : ℕ) : ZMod mu :=
  ∑ j ∈ Finset.range i,fixedChoice alpha beta choice (blockAt branch j)

@[simp] theorem prefix_zero {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) : macroPrefix alpha beta choice branch 0=0 := by
  simp [macroPrefix]

theorem prefix_succ {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (i : ℕ) :
    macroPrefix alpha beta choice branch (i+1)=macroPrefix alpha beta choice branch i+
      fixedChoice alpha beta choice (blockAt branch i) := by
  exact Finset.sum_range_succ _ _

def jumpA {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) : ZMod mu :=
  macroPrefix alpha beta choice branch (c-1)+alpha branch

def jumpB {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) : ZMod mu :=
  macroPrefix alpha beta choice branch (c-1)+beta branch

theorem jump_difference {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) :
    jumpB alpha beta choice branch-jumpA alpha beta choice branch=beta branch-alpha branch := by
  unfold jumpA jumpB
  abel

theorem exists_macro_base_order (c mu : ℕ) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunit : IsUnit (beta branch-alpha branch)) :
    ∃ e : Fin mu ≃ ZMod mu,∀ i (hi : i+1<mu),
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+jumpA alpha beta choice branch ∨
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+jumpB alpha beta choice branch := by
  apply CyclicTwoGenerator.exists_two_generator_order_of_unitDifference mu hmu
  simpa only [jump_difference] using hunit

def portEquiv (c : ℕ) [NeZero c] (branch : ZMod c) :
    Fin c × Fin 2 ≃ ZMod c × Bool where
  toFun z := if z.2.val=0 then (branch+ZMod.finEquiv c z.1,true)
    else (branch+1+ZMod.finEquiv c z.1,false)
  invFun z := if z.2 then ((ZMod.finEquiv c).symm (z.1-branch),0)
    else ((ZMod.finEquiv c).symm (z.1-branch-1),1)
  left_inv := by
    rintro ⟨i,r⟩
    have hr : r=0 ∨ r=1 := by
      have hh := r.isLt
      have hv : r.val=0 ∨ r.val=1 := by omega
      rcases hv with hv | hv
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Fin.ext hv)
    rcases hr with rfl | rfl <;>
      simp [sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
  right_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp [sub_eq_add_neg,add_assoc,add_left_comm,add_comm]

def macroChart (c mu : ℕ) [NeZero c] (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (e : Fin mu ≃ ZMod mu) :
    Fin mu × (Fin c × Fin 2) ≃ Vertex c mu where
  toFun z := (portEquiv c branch z.2,e z.1+macroPrefix alpha beta choice branch z.2.1.val)
  invFun v := let ir := (portEquiv c branch).symm v.1
    (e.symm (v.2-macroPrefix alpha beta choice branch ir.1.val),ir)
  left_inv := by
    rintro ⟨q,⟨i,r⟩⟩
    simp only [Equiv.symm_apply_apply,add_sub_cancel_right,Prod.mk.eta]
  right_inv := by
    rintro ⟨ir,x⟩
    simp only [Equiv.apply_symm_apply,sub_add_cancel,Prod.mk.eta]

def macroVertexOrder (c mu : ℕ) [NeZero c] (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (e : Fin mu ≃ ZMod mu) :
    Fin (mu*(c*2)) ≃ Vertex c mu :=
  (finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)).trans
      (macroChart c mu alpha beta choice branch e)

theorem macroVertexOrder_even (c mu : ℕ) [NeZero c]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool)
    (branch : ZMod c) (e : Fin mu ≃ ZMod mu) (q : Fin mu) (i : Fin c) :
    macroVertexOrder c mu alpha beta choice branch e
      (finProdFinEquiv (q,finProdFinEquiv (i,(0 : Fin 2))))=
      rightPort (branch+(i.val : ZMod c)) (e q+macroPrefix alpha beta choice branch i.val) := by
  simp [macroVertexOrder,macroChart,portEquiv,rightPort,
    CyclicVoltage.residue_fin_eq_natCast]

theorem macroVertexOrder_odd (c mu : ℕ) [NeZero c]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool)
    (branch : ZMod c) (e : Fin mu ≃ ZMod mu) (q : Fin mu) (i : Fin c) :
    macroVertexOrder c mu alpha beta choice branch e
      (finProdFinEquiv (q,finProdFinEquiv (i,(1 : Fin 2))))=
      leftPort (blockAt branch i.val) (e q+macroPrefix alpha beta choice branch i.val) := by
  simp [macroVertexOrder,macroChart,portEquiv,leftPort,blockAt,
    CyclicVoltage.residue_fin_eq_natCast]

theorem blockAt_last (c : ℕ) [NeZero c] (branch : ZMod c) :
    blockAt branch (c-1)=branch := by
  have hc : 0 < c := NeZero.pos c
  have he : c-1+1=c := by omega
  have hh := congrArg (fun j : ℕ => (j : ZMod c)) he
  simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at hh
  unfold blockAt
  calc
    branch+1+((c-1 : ℕ) : ZMod c)=branch+(((c-1 : ℕ) : ZMod c)+1) := by abel
    _ = branch := by rw [hh,add_zero]

#print axioms exists_macro_base_order
#print axioms macroChart
#print axioms macroVertexOrder
#print axioms macroVertexOrder_even
#print axioms macroVertexOrder_odd
end GillibertFairTraversal.CyclicTwoChoice
