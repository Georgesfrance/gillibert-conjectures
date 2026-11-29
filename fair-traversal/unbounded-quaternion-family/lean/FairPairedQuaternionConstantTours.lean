import FairPairedUniformVoltage
import FairPairedPhysicalBaseCharts

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionConstantTours
open UniformVoltage
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def word (high : Fin 3) : String :=
  if high=0 then "012102010121021201012020212010101201210102121201" else if high=1 then "202120210121020201012121020201210102121202021021" else "202020212010120201012102120102120121010202101021"

private def pos (high : Fin 3) (i : Fin 48) : Fin 48 :=
  Fin.ofNat 48 (code 2 (((digits (word high)).take i.val).foldl (step 2 0 true) origin))

theorem chart (high : Fin 3) :
    ∃ base : Fin 48 → Physical 2,
      base 0 = decode48 0 ∧ (∀ i k, base i=base k → i=k) ∧
      (∀ v, ∃ i, base i=v) ∧
      ∀ i, physicalStep 2 0 (by decide) true (base i) (letter48 (word high) i) =
        base (next48 i) := by
  have cert : ∀ b : Fin 3, pos b 0=0 ∧
      (∀ i j, pos b i=pos b j → i=j) ∧ (∀ z,∃ i,pos b i=z) ∧
      ∀ i, physicalStep 2 0 (by decide) true (decode48 (pos b i)) (letter48 (word b) i) =
        decode48 (pos b (next48 i)) := by decide
  obtain ⟨h0,hi,hs,he⟩ := cert high
  refine ⟨fun i => decode48 (pos high i),congrArg decode48 h0,?_,?_,he⟩
  · intro i j h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨i,h⟩ := hs (encode48 z)
    exact ⟨i,(congrArg decode48 h).trans (decode_encode48 z)⟩

theorem profiles : ∀ i : Fin 3,
    profile (digits (word i)) =
      (if i=0 then [16,18,14] else if i=1 then [15,15,18] else [17,15,16]) ∧
    (digits (word i)).length=48 ∧ (digits (word i))[47]?=some 1 := by decide

theorem voltage_trace : ∀ i : Fin 3,
    (digits (word i)).foldl (traceStep true) traceOrigin =
      (if i=0 then ⟨0,6,0,8,false⟩ else if i=1 then ⟨0,9,0,9,false⟩
        else ⟨0,3,0,7,false⟩) := by decide

/-- At even j the three candidate open lifted profiles balance for every positive size. -/
theorem weights_balance (m : Nat) (hm : 0<m) :
    let x := 6*m+4
    let y := 6*m+1
    let z := 6*m-5
    0<x ∧ 0<y ∧ 0<z ∧
    x*(16*m)+y*(15*m)+z*(17*m) =
      x*(18*m-1)+y*(15*m-1)+z*(15*m-1) ∧
    x*(16*m)+y*(15*m)+z*(17*m) =
      x*(14*m)+y*(18*m)+z*(16*m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  dsimp
  refine ⟨by omega,by omega,by omega,?_,?_⟩ <;>
    simp [Nat.mul_succ] <;> grind

#print axioms chart
#print axioms profiles
#print axioms voltage_trace
#print axioms weights_balance
end GillibertFairTraversal.PairedPrimeRouting.QuaternionConstantTours
