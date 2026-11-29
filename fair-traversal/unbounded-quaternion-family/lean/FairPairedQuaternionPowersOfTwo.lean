import FairPairedQuaternionParameterClasses
import FairPairedQuaternionAllEven

namespace GillibertFairTraversal.QuaternionParameterClasses
open PairedPhysicalLift PairedPrimeRouting QuaternionPrimitive

theorem same_steps_iff (q j k : Nat) (hq : 0<q) (quat : Bool) :
    physicalStep q j hq quat = physicalStep q k hq quat ↔ j%q=k%q := by
  constructor
  · intro h
    let z : Physical q := ⟨origin,by change 0<4 ∧ 0<3*q; omega⟩
    have eq := congrArg (fun f : Physical q → Fin 3 → Physical q => (f z 2).val.2.1) h
    change (step q j quat origin 2).2.1=(step q k quat origin 2).2.1 at eq
    cases quat <;> simp [step,origin,Nat.mul_mod_mul_left] at eq <;> omega
  · exact same_steps q j k hq quat

#print axioms same_steps_iff

theorem same_zero_parameter (m j : Nat) (hm : 0<m) (h : 2*m ∣ j) :
    UniformFamily m j hm := by
  have he : j% (2*m)=0%(2*m) := by rw [Nat.mod_eq_zero_of_dvd h,Nat.zero_mod]
  apply (congruent_family hm he).2
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h
  · exact QuaternionZeroFinal.even_m_zero_quaternion_uniform_family m hm h
  · exact QuaternionConstantTours.all_even_parameters m 0 h

private theorem two_coprime_odd (n : Nat) (h : n%2=1) : Nat.Coprime 2 n := by
  change Nat.gcd 2 n=1
  rw [Nat.gcd_rec,h]
  simp

theorem power_two_even_parameter (r k : Nat) :
    UniformFamily (2^r) (2*k) (Nat.pow_pos (by decide)) := by
  cases r with
  | zero =>
    exact PairedPrimeRouting.QuaternionConstantTours.all_even_parameters 1 k (by decide)
  | succ r =>
    cases r with
    | zero => exact all_parameters_at_two _
    | succ t =>
      let m := 2^(t+2)
      have hm : 0<m := Nat.pow_pos (by decide)
      have eq : m=2^t*4 := by simp [m,Nat.pow_succ,Nat.mul_assoc]
      have hc3 : Nat.Coprime m 3 := (two_coprime_odd 3 (by decide)).pow_left _
      apply QuaternionEvenIntegration.primitive_even_m_quaternion_uniform_family m (2*k) hm
        (by omega) (by omega) (QuaternionEvenIntegration.zero_C_primitive_of_four_divides m hm (by omega) hc3)
      exact (two_coprime_odd (3+8*(2*k)) (by omega)).pow_left _

#print axioms power_two_even_parameter

#print axioms same_zero_parameter
end GillibertFairTraversal.QuaternionParameterClasses