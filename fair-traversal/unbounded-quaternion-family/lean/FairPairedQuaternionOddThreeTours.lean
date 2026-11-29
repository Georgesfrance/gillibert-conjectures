import FairPairedQuaternionFamilyCore
import FairPairedQuaternionUnitTours

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionOddThree
open UniformVoltage PairedPhysicalLift CyclicLift
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def word (i : Fin 3) : String :=
  if i=0 then "021210102121212012101021202120210121201020121021"
  else if i=1 then "210120101010212101021021012021201012102010201021"
  else QuaternionUnitTours.word 2

private def pos (a : Fin 3) (i : Fin 48) : Fin 48 :=
  Fin.ofNat 48 (code 2 (((digits (word a)).take i.val).foldl (step 2 1 true) origin))

theorem chart (a : Fin 3) :
    ∃ base : Fin 48 → Physical 2,
      base 0=decode48 0 ∧ (∀ i k,base i=base k → i=k) ∧ (∀ v,∃ i,base i=v) ∧
      ∀ i,physicalStep 2 1 (by decide) true (base i) (letter48 (word a) i)=base (next48 i) := by
  have cert : ∀ b : Fin 3,pos b 0=0 ∧ (∀ i j,pos b i=pos b j → i=j) ∧
      (∀ z,∃ i,pos b i=z) ∧ ∀ i,physicalStep 2 1 (by decide) true
        (decode48 (pos b i)) (letter48 (word b) i)=decode48 (pos b (next48 i)) := by decide
  obtain ⟨h0,hi,hs,he⟩ := cert a
  refine ⟨fun i => decode48 (pos a i),congrArg decode48 h0,?_,?_,he⟩
  · intro i j h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨i,h⟩ := hs (encode48 z)
    exact ⟨i,(congrArg decode48 h).trans (decode_encode48 z)⟩

theorem profiles : ∀ i : Fin 3,
    profile (digits (word i))=(if i=0 then [13,18,17] else if i=1 then [17,18,13] else [17,15,16]) ∧
    (digits (word i)).length=48 ∧ (digits (word i))[47]?=some 1 := by decide

theorem voltage_trace : ∀ i : Fin 3,(digits (word i)).foldl (traceStep true) traceOrigin=
    (if i=0 then ⟨0,0,9,9,false⟩ else if i=1 then ⟨0,0,9,7,false⟩ else ⟨0,3,0,7,false⟩) := by decide

def displacement (m j : Nat) (i : Fin 3) :=
  if i=0 then (9*j+9*m)/2 else if i=1 then (9*j+7*m)/2 else (1+7*m)/2

theorem primitive (m j : Nat) (hm : m%2=1) (hj : j%2=1)
    (hc : Nat.Coprime m (3*j)) (i : Fin 3) : Nat.Coprime m (displacement m j i) := by
  have h3 : Nat.Coprime m 3 := hc.coprime_dvd_right (Nat.dvd_mul_right 3 j)
  have h9 : Nat.Coprime m (9*j) := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h3,hc⟩
    simpa only [show 3*(3*j)=9*j by omega] using h
  unfold displacement
  split
  · have double : 2*((9*j+9*m)/2)=9*j+9*m := by omega
    apply Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ 2)
    rw [double]
    change Nat.gcd m ((9*j)+9*m)=1
    simpa only [Nat.gcd_add_mul_right_right] using h9.gcd_eq_one
  split
  · have double : 2*((9*j+7*m)/2)=9*j+7*m := by omega
    apply Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ 2)
    rw [double]
    change Nat.gcd m ((9*j)+7*m)=1
    simpa only [Nat.gcd_add_mul_right_right] using h9.gcd_eq_one
  · have double : 2*((1+7*m)/2)=1+7*m := by omega
    apply Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ 2)
    rw [double]
    change Nat.gcd m (1+7*m)=1
    simp

theorem physical_return (m j : Nat) (hm : 0<m) (oddm : m%2=1) (oddj : j%2=1) (i : Fin 3) :
    (digits (word i)).foldl (step (2*m) j true) origin=
      (0,(6*displacement m j i)%(6*m),false) := by
  have valid : ∀ a : Fin 3,(digits (word a)).all (· < 3)=true := by decide
  have h := trace_fold_decodes m j hm true (digits (word i)) (fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp (valid i) c hc)) traceOrigin
  rw [voltage_trace i] at h
  have start : UniformVoltage.decode m (expand m j traceOrigin)=origin := by
    simp [UniformVoltage.decode,expand,traceOrigin,origin]
  rw [start] at h
  rw [←h]
  have reduceHeight (z : Int) (n : Nat) (e : z=(n:Int)) :
      (z%(6*m:Int)).toNat=n%(6*m) := by
    rw [e]
    exact congrArg Int.toNat (Int.natCast_emod n (6*m)).symm
  by_cases a : i=0 <;> by_cases b : i=1 <;>
    simp only [displacement,a,b,show (1:Fin 3)≠0 by decide,show (0:Fin 3)≠1 by decide,
      if_true,if_false,expand,UniformVoltage.decode] <;>
    first | rfl | congr 2 <;> apply reduceHeight <;> simp only [Int.natCast_mul] <;> omega

theorem hamiltonian_paths (m j : Nat) (hm : m%2=1) (hj : j%2=1)
    (hc : Nat.Coprime m (3*j)) (a : Fin 3) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i r,p i=p r → i=r) ∧ (∀ z,∃ i,p i=z) ∧
      ∀ (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) true
        (p i) (letter48 (word a) (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩ := by
  have letters : ∀ b : Fin 3,List.ofFn (fun i => (letter48 (word b) i).val)=digits (word b) := by decide
  exact quaternion_primitive_tour_open_path (word a) m j (displacement m j a) (by omega)
    hm (primitive m j hm hj hc a) (by simpa only [hj] using chart a) (letters a)
    (physical_return m j (by omega) hm hj a)

#print axioms chart
#print axioms profiles
#print axioms voltage_trace
#print axioms primitive
#print axioms physical_return
#print axioms hamiltonian_paths
end GillibertFairTraversal.PairedPrimeRouting.QuaternionOddThree
