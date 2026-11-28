import FairDihedralTwoCycleGraph
import FairCyclicTwoGeneratorUnitDifference
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! Source under construction: actual quartet coordinates for the four HIGH paths.
This module has not yet been checked. No Hamiltonian path is assumed. -/
namespace GillibertFairTraversal.DihedralTwoCycle

def highStep {m : ℕ} (A B : ZMod m) (b c d : Bool) : ZMod m :=
  reflectionIndex A B (!b) d - reflectionIndex A B b c

theorem highStep_difference {m : ℕ} (A B : ZMod m) (b c : Bool) :
    highStep A B b c true - highStep A B b c false =
      if b then 1 else B-A := by
  cases b <;> cases c <;> simp [highStep,reflectionIndex]

theorem highStep_unit {m : ℕ} (A B : ZMod m) (b c : Bool)
    (hAB : IsUnit (B-A)) :
    IsUnit (highStep A B b c true-highStep A B b c false) := by
  rw [highStep_difference]
  cases b
  · exact hAB
  · exact isUnit_one

theorem exists_high_base_order (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (hAB : IsUnit (B-A)) (b c : Bool) :
    ∃ e : Fin m ≃ ZMod m, ∀ i (hi : i+1 < m),
      e ⟨i+1,hi⟩ = e ⟨i,by omega⟩ + highStep A B b c false ∨
      e ⟨i+1,hi⟩ = e ⟨i,by omega⟩ + highStep A B b c true := by
  exact CyclicTwoGenerator.exists_two_generator_order_of_unitDifference m hm
    (highStep A B b c false) (highStep A B b c true) (highStep_unit A B b c hAB)

/-- The pair records graph layer and dihedral constructor kind. -/
def highCode (b : Bool) : Fin 4 ≃ Bool × Bool where
  toFun j := if j.val=0 then (!b,false) else if j.val=1 then (b,false)
    else if j.val=2 then (b,true) else (!b,true)
  invFun x := if x.2 then (if x.1=b then 2 else 3)
    else (if x.1=b then 1 else 0)
  left_inv := by intro j; fin_cases j <;> cases b <;> decide
  right_inv := by rintro ⟨l,t⟩; cases b <;> cases l <;> cases t <;> decide

def highShear {m : ℕ} (C : ZMod m) : Bool × ZMod m ≃ Bool × ZMod m where
  toFun x := (x.1,if x.1 then C-x.2 else x.2)
  invFun x := (x.1,if x.1 then C-x.2 else x.2)
  left_inv := by rintro ⟨t,i⟩; cases t <;> simp
  right_inv := by rintro ⟨t,i⟩; cases t <;> simp

def highGroupEquiv {m : ℕ} (C : ZMod m) : Bool × ZMod m ≃ DihedralGroup m :=
  (highShear C).trans (groupCoordEquiv m)

@[simp] theorem highGroupEquiv_false {m : ℕ} (C i : ZMod m) :
    highGroupEquiv C (false,i) = DihedralGroup.r i := rfl

@[simp] theorem highGroupEquiv_true {m : ℕ} (C i : ZMod m) :
    highGroupEquiv C (true,i) = DihedralGroup.sr (C-i) := rfl

/-- A genuine bijection, not merely a vertex list with unproved coverage. -/
def highQuartetEquiv (m : ℕ) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) : Fin m × Fin 4 ≃ Vertex m where
  toFun x := ((highCode b x.2).1,
    highGroupEquiv (reflectionIndex A B b c) ((highCode b x.2).2,e x.1))
  invFun x := let w := (highGroupEquiv (reflectionIndex A B b c)).symm x.2
    (e.symm w.2,(highCode b).symm (x.1,w.1))
  left_inv := by
    rintro ⟨i,j⟩
    simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv := by
    rintro ⟨l,h⟩
    simp only [Equiv.apply_symm_apply,Prod.mk.eta]

def highVertexOrder (m : ℕ) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) : Fin (m*4) ≃ Vertex m :=
  finProdFinEquiv.symm.trans (highQuartetEquiv m A B b c e)

@[simp] theorem highVertexOrder_quartet (m : ℕ) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (i : Fin m) (j : Fin 4) :
    highVertexOrder m A B b c e (finProdFinEquiv (i,j)) =
      ((highCode b j).1,
       highGroupEquiv (reflectionIndex A B b c) ((highCode b j).2,e i)) := by
  simp [highVertexOrder,highQuartetEquiv]

theorem high_bridge_adj (m : ℕ) (A B : ZMod m) (b c d : Bool) (i : ZMod m) :
    (graph m A B).Adj
      (!b,DihedralGroup.sr (reflectionIndex A B b c-i))
      (!b,DihedralGroup.r (i+highStep A B b c d)) := by
  have he : reflectionIndex A B (!b) d-(reflectionIndex A B b c-i) =
      i+highStep A B b c d := by unfold highStep; abel
  simpa only [he] using
    rim_adj_sr m A B (!b) d (reflectionIndex A B b c-i)

#print axioms highStep_unit
#print axioms exists_high_base_order
#print axioms highVertexOrder_quartet
#print axioms high_bridge_adj
end GillibertFairTraversal.DihedralTwoCycle
