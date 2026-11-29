import FairPairedQuaternionUnitTours
import FairPairedQuaternionOpenPath

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionUnitTours
open UniformVoltage PairedPhysicalLift CyclicLift

def oddDisplacement (m k : Nat) (i : Fin 3) :=
  if i=0 then 1+4*k+4*m else if i=1 then 2+3*k+5*m else (1+7*m)/2

theorem odd_primitive (m k : Nat) (odd : m%2=1) (ha : Nat.Coprime m (1+4*k)) (hb : Nat.Coprime m (2+3*k)) (i : Fin 3) :
    Nat.Coprime m (oddDisplacement m k i) := by
  unfold oddDisplacement
  split
  · change Nat.gcd m (1+4*k+4*m)=1
    simpa only [Nat.gcd_add_mul_right_right] using ha.gcd_eq_one
  split
  · change Nat.gcd m (2+3*k+5*m)=1
    simpa only [Nat.gcd_add_mul_right_right] using hb.gcd_eq_one
  · have double : 2*((1+7*m)/2)=1+7*m := by omega
    apply Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ 2)
    rw [double]
    change Nat.gcd m (1+7*m)=1
    simp

theorem odd_physical_return (m k : Nat) (hm : 0<m) (odd : m%2=1) (i : Fin 3) :
    (digits (word i)).foldl (step (2*m) (2*k+1) true) origin =
      (0,(6*oddDisplacement m k i)%(6*m),false) := by
  have valid : ∀ a : Fin 3, (digits (word a)).all (· < 3) = true := by decide
  have h := trace_fold_decodes m (2*k+1) hm true (digits (word i)) (fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp (valid i) c hc)) traceOrigin
  rw [voltage_trace i] at h
  have start : UniformVoltage.decode m (expand m (2*k+1) traceOrigin)=origin := by simp [UniformVoltage.decode,expand,traceOrigin,origin]
  rw [start] at h
  rw [←h]
  have reduceHeight (z : Int) (n : Nat) (e : z=(n : Int)) :
      (z%(6*m : Int)).toNat=n%(6*m) := by
    rw [e]
    exact congrArg Int.toNat (Int.natCast_emod n (6*m)).symm
  by_cases a : i=0 <;> by_cases b : i=1 <;>
    simp only [oddDisplacement,a,b,show (1 : Fin 3)≠0 by decide,show (0 : Fin 3)≠1 by decide,
      if_true,if_false,expand,UniformVoltage.decode] <;>
    first | rfl | congr 2 <;> apply reduceHeight <;> simp only [Int.natCast_mul,Int.natCast_add] <;> omega

theorem odd_hamiltonian_paths (m k : Nat) (odd : m%2=1) (ha : Nat.Coprime m (1+4*k)) (hb : Nat.Coprime m (2+3*k)) (a : Fin 3) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i r,p i=p r → i=r) ∧ (∀ z,∃ i,p i=z) ∧
      ∀ (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) (2*k+1) (by omega) true
        (p i) (letter48 (word a) (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩ := by
  have letters : ∀ b : Fin 3, List.ofFn (fun i => (letter48 (word b) i).val)=digits (word b) := by decide
  exact quaternion_primitive_tour_open_path (word a) m (2*k+1) (oddDisplacement m k a) (by omega)
    odd (odd_primitive m k odd ha hb a) (by simpa only [show (2*k+1)%2=1 by omega] using chart a) (letters a) (odd_physical_return m k (by omega) odd a)

def displacement (m : Nat) := oddDisplacement m 0

theorem primitive (m : Nat) (odd : m%2=1) (i : Fin 3) :
    Nat.Coprime m (displacement m i) := by
  apply odd_primitive m 0 odd (by simp)
  change Nat.gcd m 2=1
  rw [Nat.gcd_comm,Nat.gcd_rec,odd]
  decide

theorem physical_return (m : Nat) (hm : 0<m) (odd : m%2=1) (i : Fin 3) :
    (digits (word i)).foldl (step (2*m) 1 true) origin =
      (0,(6*displacement m i)%(6*m),false) :=
  odd_physical_return m 0 hm odd i

theorem hamiltonian_paths (m : Nat) (odd : m%2=1) (a : Fin 3) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i r,p i=p r → i=r) ∧ (∀ z,∃ i,p i=z) ∧
      ∀ (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) 1 (by omega) true
        (p i) (letter48 (word a) (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩ :=
  odd_hamiltonian_paths m 0 odd (by simp) (by
    change Nat.gcd m 2=1
    rw [Nat.gcd_comm,Nat.gcd_rec,odd]
    decide) a

#print axioms odd_primitive
#print axioms odd_physical_return
#print axioms odd_hamiltonian_paths
end GillibertFairTraversal.PairedPrimeRouting.QuaternionUnitTours
