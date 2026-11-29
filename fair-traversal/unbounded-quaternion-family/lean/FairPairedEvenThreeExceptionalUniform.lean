import FairPairedEvenThreeExceptionalMix
import FairPairedQuaternionEvenMUniformFamily

namespace GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
open QuaternionPrimitive QuaternionEvenIntegration
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- The previously exceptional pair of residues: all positive powers of three,
twice the odd size, with odd parameter divisible by three. -/
theorem exceptional_even_three_power_uniform (e j : Nat) (hj : j%2=1) (h3 : 3 ∣ j) :
    UniformFamily (2*3^(e+1)) j (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) := by
  let m := 2*3^(e+1)
  have hm : 0<m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have heven : m%2=0 := by dsimp only [m]; omega
  let b := selectNegative j
  obtain ⟨pos,hpos⟩ := positive_seed (3^(e+1)) j (odd_three_power _) hj
    (exceptional_positive_unit e j hj h3)
  have positive : SeedProfile m j hm pos (14*m+1) (24*m-2) (10*m) := by
    simpa only [m,show 14*(2*3^(e+1))=28*3^(e+1) by omega,
      show 24*(2*3^(e+1))=48*3^(e+1) by omega,show 10*(2*3^(e+1))=20*3^(e+1) by omega] using hpos
  obtain ⟨neg,hneg⟩ := negative_seed (2*3^e) j
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega) hj h3 b (exceptional_negative_unit e j)
  have size : 3*(2*3^e)=m := by dsimp only [m]; rw [Nat.pow_succ]; omega
  have negative : SeedProfile m j hm neg ((if b then 10 else 14)*m) (18*m-1) ((if b then 20 else 16)*m) := by
    have eqn : 54*(2*3^e)=18*m := by rw [←size]; omega
    simpa only [size,eqn] using hneg
  have coprime : Nat.gcd (2*m) (2+3*j)=1 := exceptional_B_unit e j hj
  have low := quaternion_low_seed m j hm heven false
  have mirror := quaternion_low_seed m j hm heven true
  have low' : SeedProfile m j hm (typedB m j false) (18*m) (12*m) (18*m-1) := by
    simpa only [coprime,Bool.false_eq_true,if_false,Nat.add_sub_cancel] using low
  have mirror' : SeedProfile m j hm (typedB m j true) (18*m-1) (12*m) (18*m) := by
    simpa only [coprime,if_true,Nat.add_sub_cancel] using mirror
  exact exceptional_family_from_four_seeds_of_size m j hm b _ _ pos neg low' mirror' positive negative

/-- Exponent form matching m=2*3^e with e at least one. -/
theorem exceptional_even_three_power_uniform_of_positive_exponent (e j : Nat) (he : 0<e)
    (hj : j%2=1) (h3 : 3 ∣ j) :
    UniformFamily (2*3^e) j (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) := by
  have ee : e=(e-1)+1 := by omega
  simpa only [←ee] using exceptional_even_three_power_uniform (e-1) j hj h3

#print axioms exceptional_even_three_power_uniform
#print axioms exceptional_even_three_power_uniform_of_positive_exponent
end GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
