import FairPairedPhysicalMathlib
import FairPairedQuaternionBoundaryUniform
import FairPairedQuaternionOddCongruences

namespace GillibertFairTraversal.PairedPhysicalCatalogue

theorem fair_of_signed_one (n j : ℕ) (hodd : n % 2 = 1) (hj : j % 2 = 1)
    (h : (n : ℤ) ∣ (j : ℤ)-1 ∨ (n : ℤ) ∣ (j : ℤ)+1) :
    Fair (graph (2*n) j (by omega) true) :=
  fair_of_quaternion_uniform_family (2*n) j (by omega)
    (QuaternionBoundaryCut.uniform_of_signed_one n j hodd hj h)

theorem fair_boundary_parameter_one (n : ℕ) (hodd : n % 2 = 1) :
    Fair (graph (2*n) 1 (by omega) true) :=
  fair_of_signed_one n 1 hodd (by decide) (Or.inl (by simp))

theorem fair_of_odd_congruences (n j : ℕ) (hodd : n % 2 = 1) (hj : j % 2 = 1)
    (h : n ∣ 2*j+1 ∨ n ∣ 3*j+1 ∨ n ∣ 8*j+5 ∨ n ∣ 29*j+11 ∨ n ∣ 72*j+43 ∨
      (j % 4 = 3 ∧ (n ∣ j+1 ∨ n ∣ 21*j+13))) :
    Fair (graph (2*n) j (by omega) true) :=
  fair_of_quaternion_uniform_family (2*n) j (by omega)
    (QuaternionSingleTwo.uniform_of_odd_congruences n j hodd hj h)

#print axioms fair_of_signed_one
#print axioms fair_boundary_parameter_one
#print axioms fair_of_odd_congruences
end GillibertFairTraversal.PairedPhysicalCatalogue
