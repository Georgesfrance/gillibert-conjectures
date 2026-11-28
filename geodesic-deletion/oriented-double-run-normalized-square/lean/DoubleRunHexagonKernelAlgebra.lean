import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

namespace GillibertGeodesicDeletion

private theorem inv_of_square_one {H : Type*} [Group H] (a : H)
    (ha : a*a=1) : a⁻¹=a := by
  calc
    a⁻¹=a⁻¹*1 := by simp
    _=a⁻¹*(a*a) := by rw [ha]
    _=a := by group

theorem inverter_square_commutes
    {H : Type*} [Group H] (x y : H)
    (h : y*x*y⁻¹=x⁻¹) : Commute x (y*y) := by
  have hinv : y*x⁻¹*y⁻¹=x := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv h
  have hh : (y*y)*x*(y*y)⁻¹=x := by
    calc
      (y*y)*x*(y*y)⁻¹=y*(y*x*y⁻¹)*y⁻¹ := by group
      _=y*x⁻¹*y⁻¹ := by rw [h]
      _=x := hinv
  have he := congrArg (fun z => z*(y*y)) hh
  have he' : (y*y)*x=x*(y*y) := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using he
  exact he'.symm

theorem double_run_mixed_step_inverts_factor_square
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=(f*f)⁻¹) :
    (f*m)*(f*f)*(f*m)⁻¹=(f*f)⁻¹ := by
  have hmi := inv_of_square_one m hm
  calc
    (f*m)*(f*f)*(f*m)⁻¹=f*(m*(f*f)*m)*f⁻¹ := by
      rw [mul_inv_rev,hmi]
      group
    _=f*(f*f)⁻¹*f⁻¹ := by rw [hr]
    _=(f*f)⁻¹ := by group

theorem double_run_factor_conjugates_mixed_step
    {H : Type*} [Group H] (f m : H) (hm : m*m=1) :
    f*(f*m)*f⁻¹=(f*f)*(f*m)⁻¹ := by
  rw [mul_inv_rev,inv_of_square_one m hm]
  group

theorem factor_conjugates_mixed_square_to_inverse
    {H : Type*} [Group H] (f x y : H)
    (hYX : y*x*y⁻¹=x⁻¹) (hFY : f*y*f⁻¹=x*y⁻¹) :
    f*(y*y)*f⁻¹=(y*y)⁻¹ := by
  have hinv : y*x⁻¹*y⁻¹=x := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv hYX
  have hback : y⁻¹*x*y=x⁻¹ := by
    calc
      y⁻¹*x*y=y⁻¹*(y*x⁻¹*y⁻¹)*y := by rw [hinv]
      _=x⁻¹ := by group
  calc
    f*(y*y)*f⁻¹=(f*y*f⁻¹)*(f*y*f⁻¹) := by group
    _=(x*y⁻¹)*(x*y⁻¹) := by rw [hFY]
    _=x*(y⁻¹*x*y)*(y*y)⁻¹ := by group
    _=x*x⁻¹*(y*y)⁻¹ := by rw [hback]
    _=(y*y)⁻¹ := by group

theorem commuting_inverter_forces_square_one
    {H : Type*} [Group H] (x v : H) (hc : Commute v x)
    (hi : v*x*v⁻¹=x⁻¹) : x*x=1 := by
  have he : v*x*v⁻¹=x := by rw [hc.eq]; group
  have hxi : x=x⁻¹ := he.symm.trans hi
  calc
    x*x=x⁻¹*x := congrArg (fun z => z*x) hxi
    _=1 := inv_mul_cancel x

/-- The delicate fC case of the normal-kernel argument. No unique
normal form, finiteness, graph symmetry or kernel-stability hypothesis
is assumed: only the displayed actual expression in the abelian core. -/
theorem double_run_factor_in_square_core_forces_mixed_square_one
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=(f*f)⁻¹)
    (i j : ℤ) (hf : f=(f*f)^i*((f*m)*(f*m))^j) :
    (f*m)*(f*m)=1 := by
  let x := f*f
  let y := f*m
  let z := y*y
  have hYX : y*x*y⁻¹=x⁻¹ := double_run_mixed_step_inverts_factor_square f m hm hr
  have hFY : f*y*f⁻¹=x*y⁻¹ := double_run_factor_conjugates_mixed_step f m hm
  have hXZ : Commute x z := inverter_square_commutes x y hYX
  have hFZ : f*z*f⁻¹=z⁻¹ := factor_conjugates_mixed_square_to_inverse f x y hYX hFY
  have hf' : f=x^i*z^j := hf
  have hcFZ : Commute f z := by
    rw [hf']
    exact (hXZ.zpow_left i).mul_left ((Commute.refl z).zpow_left j)
  have hZZ : z*z=1 := commuting_inverter_forces_square_one z f hcFZ hFZ
  have hZZj : (z^j)*(z^j)=1 := by
    rw [← (Commute.refl z).mul_zpow j,hZZ,one_zpow]
  have hZjinv : (z^j)⁻¹=z^j := inv_of_square_one (z^j) hZZj
  have hYZ : Commute y z := by
    exact (Commute.refl y).mul_right (Commute.refl y)
  have hYXi : y*x^i*y⁻¹=(x⁻¹)^i := by
    rw [← conj_zpow,hYX]
  have hYZj : y*z^j*y⁻¹=z^j := by
    rw [(hYZ.zpow_right j).eq]
    group
  have hYF : y*f*y⁻¹=f⁻¹ := by
    calc
      y*f*y⁻¹=(y*x^i*y⁻¹)*(y*z^j*y⁻¹) := by rw [hf']; group
      _=(x⁻¹)^i*z^j := by rw [hYXi,hYZj]
      _=(x^i)⁻¹*(z^j)⁻¹ := by simp only [inv_zpow,hZjinv]
      _=(z^j)⁻¹*(x^i)⁻¹ := (hXZ.zpow_zpow i j).inv_left.inv_right.eq
      _=f⁻¹ := by rw [hf',mul_inv_rev]
  have hYFinv : y*f⁻¹*y⁻¹=f := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv hYF
  have hleft : y*f⁻¹=f*y := by
    calc
      y*f⁻¹=(y*f⁻¹*y⁻¹)*y := by group
      _=f*y := by rw [hYFinv]
  have hright : y*f⁻¹=f*y⁻¹ := by
    have he := congrArg (fun t => f⁻¹*t) hFY
    change f⁻¹*(f*y*f⁻¹)=f⁻¹*((f*f)*y⁻¹) at he
    simpa only [mul_assoc,inv_mul_cancel_left] using he
  have hyinv : y=y⁻¹ := mul_left_cancel (hleft.symm.trans hright)
  change y*y=1
  calc
    y*y=y⁻¹*y := congrArg (fun t => t*y) hyinv
    _=1 := inv_mul_cancel y

#print axioms inverter_square_commutes
#print axioms double_run_mixed_step_inverts_factor_square
#print axioms double_run_factor_conjugates_mixed_step
#print axioms factor_conjugates_mixed_square_to_inverse
#print axioms commuting_inverter_forces_square_one
#print axioms double_run_factor_in_square_core_forces_mixed_square_one
end GillibertGeodesicDeletion
