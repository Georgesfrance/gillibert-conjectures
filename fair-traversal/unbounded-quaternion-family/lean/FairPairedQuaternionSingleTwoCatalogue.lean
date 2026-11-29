import FairPairedPhysicalMathlib
import FairPairedQuaternionSingleTwoAll

namespace GillibertFairTraversal.PairedPhysicalCatalogue

theorem fair_single_two_every_parameter (p s j : ℕ)
    (hp : QuaternionPrimePowers.Prime p) (hodd : p % 2 = 1) (hthree : p ≠ 3) :
    Fair (graph (2*p^(s+1)) j
      (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (by have := hp.1; omega))) true) :=
  fair_of_quaternion_uniform_family (2*p^(s+1)) j
    (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (by have := hp.1; omega)))
    (QuaternionSingleTwo.uniform_every_parameter p s j hp hodd hthree)

theorem fair_single_two_odd_parameter (p s j : ℕ)
    (hp : QuaternionPrimePowers.Prime p) (hodd : p % 2 = 1) (hj : j % 2 = 1)
    (hgood : p ≠ 3 ∨ j % 3 ≠ 0) :
    Fair (graph (2*p^(s+1)) j
      (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (by have := hp.1; omega))) true) :=
  fair_of_quaternion_uniform_family (2*p^(s+1)) j
    (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (by have := hp.1; omega)))
    (QuaternionSingleTwo.uniform_odd_parameter p s j hp hodd hj hgood)

theorem fair_single_two_composite_criterion (n j : ℕ)
    (hodd : n % 2 = 1) (hj : j % 2 = 1) (g : Fin 5)
    (hok : ∀ b, let i := QuaternionSingleTwo.pair g b
      (QuaternionSingleTwo.lin i j + 2*QuaternionSingleTwo.twist i) % 4 = 2 ∧
        Nat.Coprime n (QuaternionSingleTwo.lin i j).natAbs) :
    Fair (graph (2*n) j (by omega) true) :=
  fair_of_quaternion_uniform_family (2*n) j (by omega)
    (QuaternionSingleTwo.uniform_composite_criterion n j hodd hj g hok)

#print axioms fair_single_two_every_parameter
#print axioms fair_single_two_odd_parameter
#print axioms fair_single_two_composite_criterion
end GillibertFairTraversal.PairedPhysicalCatalogue
