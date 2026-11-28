import FairEvenGPGraph
import Mathlib.Logic.Equiv.Fin.Basic

/-! Source-only: the quartet order is an actual equivalence, not a
supplied Hamiltonian path. Published cyclic-voltage sources stay fixed. -/
namespace GillibertFairTraversal.EvenGP

def quartetCode : Fin 4 ≃ Bool × Fin 2 where
  toFun r := (decide (r.val=0 ∨ r.val=3),if r.val<2 then 0 else 1)
  invFun x := if x.1 then (if x.2=0 then 0 else 3)
    else (if x.2=0 then 1 else 2)
  left_inv r := by fin_cases r <;> rfl
  right_inv x := by
    rcases x with ⟨s,t⟩
    cases s <;> fin_cases t <;> rfl

def parityResidueEquiv (m : ℕ) [NeZero m] :
    (ZMod m × Fin 2) ≃ ZMod (2*m) :=
  (Equiv.prodCongr (ZMod.finEquiv m).toEquiv.symm (Equiv.refl _)).trans
    (finProdFinEquiv.trans ((finCongr (Nat.mul_comm m 2)).trans
      (ZMod.finEquiv (2*m)).toEquiv))

theorem residue_inverse_val (m : ℕ) [NeZero m] (x : ZMod m) :
    ((ZMod.finEquiv m).symm x).val=x.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

theorem parityResidueEquiv_apply (m : ℕ) [NeZero m]
    (x : ZMod m) (r : Fin 2) :
    parityResidueEquiv m (x,r)=doubleLabel m x+(r.val : ZMod (2*m)) := by
  change ZMod.finEquiv (2*m)
    (finCongr (Nat.mul_comm m 2)
      (finProdFinEquiv (((ZMod.finEquiv m).symm x),r)))=_
  rw [CyclicVoltage.residue_fin_eq_natCast]
  change ((r.val+2*((ZMod.finEquiv m).symm x).val : ℕ) : ZMod (2*m))=_
  rw [residue_inverse_val]
  simp only [doubleLabel,Nat.cast_add,Nat.cast_mul]
  ring

def quartetEquiv (m : ℕ) [NeZero m] (e : Fin m ≃ ZMod m) :
    (Fin m × Fin 4) ≃ (Bool × ZMod (2*m)) where
  toFun j := ((quartetCode j.2).1,
    parityResidueEquiv m (e j.1,(quartetCode j.2).2))
  invFun x := (e.symm ((parityResidueEquiv m).symm x.2).1,
    quartetCode.symm (x.1,((parityResidueEquiv m).symm x.2).2))
  left_inv j := by
    rcases j with ⟨i,r⟩
    simp
  right_inv x := by
    rcases x with ⟨s,t⟩
    simp

def quartetVertexOrder (m : ℕ) [NeZero m] (e : Fin m ≃ ZMod m) :
    Fin (m*4) ≃ (Bool × ZMod (2*m)) :=
  finProdFinEquiv.symm.trans (quartetEquiv m e)

theorem quartetVertexOrder_apply (m : ℕ) [NeZero m]
    (e : Fin m ≃ ZMod m) (i : Fin m) (r : Fin 4) :
    quartetVertexOrder m e (finProdFinEquiv (i,r))=
      ((quartetCode r).1,doubleLabel m (e i)+((quartetCode r).2.val : ZMod (2*m))) := by
  simp only [quartetVertexOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
  change ((quartetCode r).1,parityResidueEquiv m (e i,(quartetCode r).2))=_
  rw [parityResidueEquiv_apply]

@[simp] theorem quartetVertexOrder_zero (m : ℕ) [NeZero m]
    (e : Fin m ≃ ZMod m) (i : Fin m) :
    quartetVertexOrder m e (finProdFinEquiv (i,(0 : Fin 4)))=
      (true,doubleLabel m (e i)) := by
  rw [quartetVertexOrder_apply]
  simp [quartetCode]

@[simp] theorem quartetVertexOrder_one (m : ℕ) [NeZero m]
    (e : Fin m ≃ ZMod m) (i : Fin m) :
    quartetVertexOrder m e (finProdFinEquiv (i,(1 : Fin 4)))=
      (false,doubleLabel m (e i)) := by
  rw [quartetVertexOrder_apply]
  simp [quartetCode]

@[simp] theorem quartetVertexOrder_two (m : ℕ) [NeZero m]
    (e : Fin m ≃ ZMod m) (i : Fin m) :
    quartetVertexOrder m e (finProdFinEquiv (i,(2 : Fin 4)))=
      (false,doubleLabel m (e i)+1) := by
  rw [quartetVertexOrder_apply]
  simp [quartetCode]

@[simp] theorem quartetVertexOrder_three (m : ℕ) [NeZero m]
    (e : Fin m ≃ ZMod m) (i : Fin m) :
    quartetVertexOrder m e (finProdFinEquiv (i,(3 : Fin 4)))=
      (true,doubleLabel m (e i)+1) := by
  rw [quartetVertexOrder_apply]
  simp [quartetCode]

#print axioms parityResidueEquiv_apply
#print axioms quartetEquiv
#print axioms quartetVertexOrder_apply
end GillibertFairTraversal.EvenGP
