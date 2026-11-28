import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Group

namespace GillibertGeodesicDeletion

/-- Both signed 1+3 conjugation relations force f^8=1. This is an
actual group identity and does not classify arbitrary six-letter words. -/
theorem one_three_double_run_forces_eighth_power_one
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*f*m=f^3 ∨ m*f*m=(f^3)⁻¹) : f^8=1 := by
  have hcancel (x : H) : m*(m*x)=x := by rw [← mul_assoc,hm,one_mul]
  let φ : H →* H :=
    { toFun := fun x => m*x*m
      map_one' := by simp only [mul_one,hm]
      map_mul' := by intro a b; simp only [mul_assoc,hcancel] }
  have hφφ (x : H) : φ (φ x)=x := by
    change m*(m*x*m)*m=x
    simp only [mul_assoc,hcancel,hm,mul_one]
  have h9 : f^9=f := by
    rcases hr with hp | hn
    · have hφf : φ f=f^3 := hp
      have hh := congrArg φ hφf
      rw [hφφ,map_pow,hφf] at hh
      have hpow : (f^3)^3=f^9 := by group
      rw [hpow] at hh
      exact hh.symm
    · have hφf : φ f=(f^3)⁻¹ := hn
      have hh := congrArg φ hφf
      rw [hφφ,map_inv,map_pow,hφf] at hh
      have hpow : (((f^3)⁻¹)^3)⁻¹=f^9 := by group
      rw [hpow] at hh
      exact hh.symm
  have hh := congrArg (fun x => x*f⁻¹) h9
  have hpow : f^9*f⁻¹=f^8 := by group
  rw [hpow,mul_inv_cancel] at hh
  exact hh

/-- The signed 1+3 branch is already contained in the proved normalized
commuting-or-inverting square family. No order-16 classification is used. -/
theorem one_three_double_run_supplies_normalized_square_relation
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*f*m=f^3 ∨ m*f*m=(f^3)⁻¹) :
    m*(f*f)*m=f*f ∨ m*(f*f)*m=(f*f)⁻¹ := by
  have h8 := one_three_double_run_forces_eighth_power_one f m hm hr
  have hcancel (x : H) : m*(m*x)=x := by rw [← mul_assoc,hm,one_mul]
  have h2 : m*(f*f)*m=(m*f*m)*(m*f*m) := by simp only [mul_assoc,hcancel]
  rcases hr with hp | hn
  · right
    rw [hp] at h2
    have hprod : ((f^3)*(f^3))*(f*f)=1 := by
      calc
        ((f^3)*(f^3))*(f*f)=f^8 := by group
        _=1 := h8
    have hh := congrArg (fun x => x*(f*f)⁻¹) hprod
    have he : (f^3)*(f^3)=(f*f)⁻¹ := by
      simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using hh
    exact h2.trans he
  · left
    rw [hn] at h2
    have hprod : ((f^3)⁻¹*(f^3)⁻¹)*(f*f)⁻¹=1 := by
      calc
        ((f^3)⁻¹*(f^3)⁻¹)*(f*f)⁻¹=(f^8)⁻¹ := by group
        _=1 := by rw [h8,inv_one]
    exact h2.trans (mul_inv_eq_one.mp hprod)

#print axioms one_three_double_run_forces_eighth_power_one
#print axioms one_three_double_run_supplies_normalized_square_relation
end GillibertGeodesicDeletion
