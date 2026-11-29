import FairPairedQuaternionSplitBaseOpenPath
import FairPairedUniformVoltage

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionSplitBase
open PairedPrimeRouting CyclicLift

theorem E_return (m j : Nat) (hm : 0<m) :
    (digits E).foldl (step (2*m) j true) origin=(0,(6*(3+8*j))%(6*m),false) := by
  rw [UniformVoltage.physical_E_voltage m j hm true]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change ((18+48*(j : Int))%(6*m : Int)).toNat=(6*(3+8*j))%(6*m)
      have hn : 18+48*(j : Int)=((6*(3+8*j) : Nat) : Int) := by
        simp only [Int.natCast_mul,Int.natCast_add]
        omega
      rw [hn]
      exact congrArg Int.toNat (Int.natCast_emod (6*(3+8*j)) (6*m)).symm
    · rfl

theorem C_return (m j : Nat) (hm : 0<m) (heven : m%2=0) :
    (digits C).foldl (step (2*m) j true) origin=(0,(6*(3+m/2))%(6*m),false) := by
  rw [UniformVoltage.physical_C_voltage m j hm true]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change ((18+3*(m : Int))%(6*m : Int)).toNat=(6*(3+m/2))%(6*m)
      have hn : 18+3*(m : Int)=((6*(3+m/2) : Nat) : Int) := by
        simp only [Int.natCast_mul,Int.natCast_add]
        omega
      rw [hn]
      exact congrArg Int.toNat (Int.natCast_emod (6*(3+m/2)) (6*m)).symm
    · rfl

theorem quaternion_E_open_path (m j : Nat) (hm : 0<m) (heven : m%2=0)
    (hc : Nat.Coprime m (3+8*j)) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) true
        (p i) (letter48 E (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  have chart : ChartFor (j%2) E := by
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
    · rw [h]; exact six_physical_base_charts.2.1
    · rw [h]; exact six_physical_base_charts.2.2.1
  exact quaternion_tour_open_path_of_residue E m j (3+8*j) hm heven hc chart
    (by decide) (E_return m j hm)

theorem quaternion_C_open_path (m j : Nat) (hm : 0<m) (heven : m%2=0)
    (hj : j%2=0) (hc : Nat.Coprime m (3+m/2)) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) true
        (p i) (letter48 C (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  have chart : ChartFor (j%2) C := by rw [hj]; exact six_physical_base_charts.1
  exact quaternion_tour_open_path_of_residue C m j (3+m/2) hm heven hc chart
    (by decide) (C_return m j hm heven)

theorem zero_C_component_divides_six (m : Nat) (heven : m%2=0) :
    Nat.gcd m (3+m/2) ∣ 6 := by
  have hd := Nat.dvd_sub
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right m (3+m/2)) 2)
    (Nat.gcd_dvd_left m (3+m/2))
  have he : 2*(3+m/2)-m=6 := by omega
  rwa [he] at hd

theorem zero_C_component_cases (m : Nat) (hm : 0<m) (heven : m%2=0) :
    Nat.gcd m (3+m/2)=1 ∨ Nat.gcd m (3+m/2)=2 ∨
      Nat.gcd m (3+m/2)=3 ∨ Nat.gcd m (3+m/2)=6 := by
  have hd := zero_C_component_divides_six m heven
  have hp := Nat.gcd_pos_of_pos_left (3+m/2) hm
  have hle := Nat.le_of_dvd (by decide : 0<6) hd
  have finite : ∀ d : Fin 7,0<d.val → d.val ∣ 6 →
      d.val=1 ∨ d.val=2 ∨ d.val=3 ∨ d.val=6 := by decide
  exact finite ⟨Nat.gcd m (3+m/2),by omega⟩ hp hd

#print axioms quaternion_E_open_path
#print axioms quaternion_C_open_path
#print axioms zero_C_component_cases
end GillibertFairTraversal.PairedPhysicalLift.QuaternionSplitBase
