import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace GillibertFairTraversal.CyclicTwoGenerator

noncomputable section

variable {m : ℕ} [NeZero m]

def blockCount (a : ZMod m) : ℕ := m.gcd a.val

theorem blockCount_pos (a : ZMod m) : 0 < blockCount a :=
  Nat.gcd_pos_of_pos_left _ (NeZero.pos m)

theorem blockCount_mul_order (a : ZMod m) :
    blockCount a * addOrderOf a = m := by
  have ha := ZMod.addOrderOf_coe a.val (NeZero.ne m)
  rw [ZMod.natCast_zmod_val] at ha
  rw [ha]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left m a.val)

def blockValue (a b : ZMod m)
    (z : Fin (blockCount a) × Fin (addOrderOf a)) : ZMod m :=
  z.1.val • (b-a) + z.2.val • a

theorem blockValue_injective (a b : ZMod m) (hab : a+b=1) :
    Function.Injective (blockValue a b) := by
  let d := blockCount a
  have hd : 0 < d := blockCount_pos a
  let : NeZero d := ⟨by omega⟩
  let π : ZMod m →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left m a.val) _
  have hπa : π a=0 := by
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right m a.val)
  have hπb : π b=1 := by
    have hh := congrArg π hab
    simpa only [map_add,map_one,hπa,zero_add] using hh
  have hπc : π (b-a)=1 := by simp only [map_sub,hπb,hπa,sub_zero]
  intro z w h
  have hfirst : z.1=w.1 := by
    have hh := congrArg π h
    change π (z.1.val • (b-a)+z.2.val • a)=
      π (w.1.val • (b-a)+w.2.val • a) at hh
    simp only [nsmul_eq_mul,map_add,map_mul,map_natCast,hπc,hπa,mul_one,mul_zero,add_zero] at hh
    apply Fin.ext
    have hv := congrArg ZMod.val hh
    have hz : z.1.val < d := z.1.isLt
    have hw : w.1.val < d := w.1.isLt
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hw] using hv
  have hsecond : z.2=w.2 := by
    have hh : z.2.val • a=w.2.val • a := by
      apply add_left_cancel (a := z.1.val • (b-a))
      simpa only [blockValue,hfirst] using h
    apply Fin.ext
    exact nsmul_injOn_Iio_addOrderOf z.2.isLt w.2.isLt hh
  exact Prod.ext hfirst hsecond

def blockEquiv (a b : ZMod m) (hab : a+b=1) :
    Fin (blockCount a) × Fin (addOrderOf a) ≃ ZMod m :=
  Equiv.ofBijective (blockValue a b)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨blockValue_injective a b hab, by
        simpa only [Fintype.card_prod,Fintype.card_fin,ZMod.card] using
          blockCount_mul_order a⟩)

@[simp] theorem blockEquiv_apply (a b : ZMod m) (hab : a+b=1)
    (z : Fin (blockCount a) × Fin (addOrderOf a)) :
    blockEquiv a b hab z=z.1.val • (b-a)+z.2.val • a := rfl

#print axioms blockCount_mul_order
#print axioms blockValue_injective
#print axioms blockEquiv
end
end GillibertFairTraversal.CyclicTwoGenerator
