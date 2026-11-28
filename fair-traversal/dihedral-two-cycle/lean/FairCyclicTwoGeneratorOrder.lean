import FairCyclicTwoGeneratorCoordinates
import FairCyclicVoltageIndexStep
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel

namespace GillibertFairTraversal.CyclicTwoGenerator
noncomputable section

variable {m : ℕ} [NeZero m]

/-- An actual bijective vertex order, with the generator cosets as blocks. -/
def twoGeneratorOrder (a b : ZMod m) (hab : a+b=1) : Fin m ≃ ZMod m :=
  (finCongr (blockCount_mul_order a).symm).trans
    (finProdFinEquiv.symm.trans (blockEquiv a b hab))

theorem twoGeneratorOrder_apply (a b : ZMod m) (hab : a+b=1) (k : Fin m) :
    twoGeneratorOrder a b hab k=
      (k.val/addOrderOf a) • (b-a)+(k.val%addOrderOf a) • a := rfl

theorem twoGeneratorOrder_step (a b : ZMod m) (hab : a+b=1)
    (k : ℕ) (hk : k+1 < m) :
    twoGeneratorOrder a b hab ⟨k+1,hk⟩=
        twoGeneratorOrder a b hab ⟨k,by omega⟩+a ∨
      twoGeneratorOrder a b hab ⟨k+1,hk⟩=
        twoGeneratorOrder a b hab ⟨k,by omega⟩+b := by
  rw [twoGeneratorOrder_apply,twoGeneratorOrder_apply]
  let h := addOrderOf a
  have hh : 0 < h := addOrderOf_pos a
  have hz : h • a=0 := addOrderOf_nsmul_eq_zero a
  by_cases h1 : h=1
  · have ha : a=0 := by simpa only [h1,one_nsmul] using hz
    right
    change ((k+1)/h) • (b-a)+((k+1)%h) • a=
      (k/h) • (b-a)+(k%h) • a+b
    simp only [h1,Nat.div_one,Nat.mod_one,zero_nsmul,ha,sub_zero,add_zero,
      add_nsmul,one_nsmul]
  · rcases CyclicVoltage.successor_quotient_remainder k h (by omega) with hs | hs
    · left
      change ((k+1)/h) • (b-a)+((k+1)%h) • a=
        (k/h) • (b-a)+(k%h) • a+a
      rw [hs.2.1,hs.2.2,add_nsmul,one_nsmul,add_assoc]
    · right
      have hlast : (k%h) • a = -a := by
        apply eq_neg_of_add_eq_zero_left
        rw [← succ_nsmul,hs.1]
        exact hz
      change ((k+1)/h) • (b-a)+((k+1)%h) • a=
        (k/h) • (b-a)+(k%h) • a+b
      rw [hs.2.1,hs.2.2,zero_nsmul,add_zero,add_nsmul,one_nsmul,hlast]
      abel

/-- No path or coset-enumeration premise is supplied: the order is constructed. -/
theorem exists_two_generator_order (m : ℕ) (hm : 2 ≤ m)
    (a b : ZMod m) (hab : a+b=1) :
    ∃ e : Fin m ≃ ZMod m, ∀ k (hk : k+1 < m),
      e ⟨k+1,hk⟩=e ⟨k,by omega⟩+a ∨
        e ⟨k+1,hk⟩=e ⟨k,by omega⟩+b := by
  let : NeZero m := ⟨by omega⟩
  exact ⟨twoGeneratorOrder a b hab,twoGeneratorOrder_step a b hab⟩

#print axioms twoGeneratorOrder
#print axioms twoGeneratorOrder_step
#print axioms exists_two_generator_order
end
end GillibertFairTraversal.CyclicTwoGenerator
