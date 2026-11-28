import FairCyclicTwoGeneratorOrder

/-! SOURCE ONLY until a separate check is authorized and succeeds.
Actual directed order with steps a or b when b-a is a unit. Frozen
two-generator and odd-GP modules remain unchanged. -/
namespace GillibertFairTraversal.CyclicTwoGenerator
noncomputable section

variable {m : ℕ} [NeZero m]

theorem blockValue_injective_of_unitDifference
    (a b : ZMod m) (hunit : IsUnit (b-a)) :
    Function.Injective (blockValue a b) := by
  let d := blockCount a
  have hd : 0 < d := blockCount_pos a
  have : NeZero d := ⟨by omega⟩
  let π : ZMod m →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left m a.val) _
  have hπa : π a=0 := by
    rw [← ZMod.natCast_zmod_val a,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right m a.val)
  obtain ⟨u,hu⟩ := hunit
  have hprod : π (b-a)*π ((u⁻¹ : (ZMod m)ˣ) : ZMod m)=1 := by
    rw [← hu,← map_mul]
    simp
  intro z w h
  have hfirst : z.1=w.1 := by
    have hh := congrArg π h
    change π (z.1.val • (b-a)+z.2.val • a)=
      π (w.1.val • (b-a)+w.2.val • a) at hh
    simp only [nsmul_eq_mul,map_add,map_mul,map_natCast,hπa,mul_zero,add_zero] at hh
    have hi := congrArg (fun x : ZMod d => x*π ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hh
    have hnat : (z.1.val : ZMod d)=(w.1.val : ZMod d) := by
      simpa only [mul_assoc,hprod,mul_one] using hi
    apply Fin.ext
    have hv := congrArg ZMod.val hnat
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

def unitDifferenceBlockEquiv (a b : ZMod m) (hunit : IsUnit (b-a)) :
    Fin (blockCount a) × Fin (addOrderOf a) ≃ ZMod m :=
  Equiv.ofBijective (blockValue a b)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨blockValue_injective_of_unitDifference a b hunit,by
        simpa only [Fintype.card_prod,Fintype.card_fin,ZMod.card] using
          blockCount_mul_order a⟩)

@[simp] theorem unitDifferenceBlockEquiv_apply
    (a b : ZMod m) (hunit : IsUnit (b-a))
    (z : Fin (blockCount a) × Fin (addOrderOf a)) :
    unitDifferenceBlockEquiv a b hunit z=z.1.val • (b-a)+z.2.val • a := rfl

def unitDifferenceOrder (a b : ZMod m) (hunit : IsUnit (b-a)) : Fin m ≃ ZMod m :=
  (finCongr (blockCount_mul_order a).symm).trans
    (finProdFinEquiv.symm.trans (unitDifferenceBlockEquiv a b hunit))

theorem unitDifferenceOrder_apply (a b : ZMod m) (hunit : IsUnit (b-a)) (k : Fin m) :
    unitDifferenceOrder a b hunit k=
      (k.val/addOrderOf a) • (b-a)+(k.val%addOrderOf a) • a := rfl

/-- The block arithmetic itself needs neither a+b=1 nor a unit hypothesis.
The unit enters only the proof that these labels enumerate every vertex. -/
theorem blockFormula_step (a b : ZMod m) (k : ℕ) :
    ((k+1)/addOrderOf a) • (b-a)+((k+1)%addOrderOf a) • a=
        (k/addOrderOf a) • (b-a)+(k%addOrderOf a) • a+a ∨
      ((k+1)/addOrderOf a) • (b-a)+((k+1)%addOrderOf a) • a=
        (k/addOrderOf a) • (b-a)+(k%addOrderOf a) • a+b := by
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

theorem unitDifferenceOrder_step (a b : ZMod m) (hunit : IsUnit (b-a))
    (k : ℕ) (hk : k+1 < m) :
    unitDifferenceOrder a b hunit ⟨k+1,hk⟩=
        unitDifferenceOrder a b hunit ⟨k,by omega⟩+a ∨
      unitDifferenceOrder a b hunit ⟨k+1,hk⟩=
        unitDifferenceOrder a b hunit ⟨k,by omega⟩+b := by
  rw [unitDifferenceOrder_apply,unitDifferenceOrder_apply]
  exact blockFormula_step a b k

/-- Construct a true bijective order under the sole generator-difference
unit condition; no order or Hamiltonian path is supplied as an input. -/
theorem exists_two_generator_order_of_unitDifference (m : ℕ) (hm : 2 ≤ m)
    (a b : ZMod m) (hunit : IsUnit (b-a)) :
    ∃ e : Fin m ≃ ZMod m,∀ k (hk : k+1 < m),
      e ⟨k+1,hk⟩=e ⟨k,by omega⟩+a ∨ e ⟨k+1,hk⟩=e ⟨k,by omega⟩+b := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨unitDifferenceOrder a b hunit,unitDifferenceOrder_step a b hunit⟩

#print axioms blockValue_injective_of_unitDifference
#print axioms unitDifferenceBlockEquiv
#print axioms blockFormula_step
#print axioms unitDifferenceOrder_step
#print axioms exists_two_generator_order_of_unitDifference
end
end GillibertFairTraversal.CyclicTwoGenerator
