import FairPairedUniformVoltage
import FairPairedPhysicalBaseCharts

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionTours
open UniformVoltage
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def word (high : Bool) : String :=
  if high then "012101012121012101012121012101012121012101012121"
  else "202020210202020120202021020202012020202102020201"

private def pos (high : Bool) (i : Fin 48) : Fin 48 :=
  Fin.ofNat 48 (code 2 (((digits (word high)).take i.val).foldl (step 2 0 true) origin))

theorem chart (high : Bool) :
    ∃ base : Fin 48 → Physical 2,
      base 0 = decode48 0 ∧ (∀ i k, base i=base k → i=k) ∧
      (∀ v, ∃ i, base i=v) ∧
      ∀ i, physicalStep 2 0 (by decide) true (base i) (letter48 (word high) i) =
        base (next48 i) := by
  have cert : ∀ b : Bool, pos b 0=0 ∧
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

theorem profiles (high : Bool) :
    profile (digits (word high)) = (if high then [12,24,12] else [21,6,21]) ∧
    (digits (word high)).length = 48 ∧ (digits (word high))[47]?=some 1 := by
  cases high <;> decide

theorem physical_return (m k : Nat) (hm : 0<m) (high : Bool) :
    let u := if high then 4+12*k+3*m else 1+3*k+5*m
    (digits (word high)).foldl (step (2*m) (2*k) true) origin =
      (0,(6*u)%(6*m),false) := by
  intro u
  let w := digits (word high)
  have t : w.foldl (traceStep true) traceOrigin =
      ⟨0,if high then 24 else 6,if high then 12 else 3,if high then 6 else 10,false⟩ := by
    cases high <;> decide
  have valid : w.all (· < 3) = true := by cases high <;> decide
  have h := trace_fold_decodes m (2*k) hm true w (fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp valid c hc)) traceOrigin
  rw [t] at h
  have start : decode m (expand m (2*k) traceOrigin)=origin := by simp [decode,expand,traceOrigin,origin]
  rw [start] at h
  change w.foldl (step (2*m) (2*k) true) origin = _
  rw [←h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  rotate_left
  · rfl
  change (((if high then 24 else 6)+3*((2*k:Nat):Int)*(if high then 12 else 3)+
    3*m*(if high then 6 else 10))%(6*m : Int)).toNat = (6*u)%(6*m)
  have num : (if high then 24 else 6)+3*((2*k:Nat):Int)*(if high then 12 else 3)+
      3*m*(if high then 6 else 10) = ((6*u : Nat) : Int) := by
    cases high <;> simp [u,Int.natCast_mul,Int.natCast_add] <;> omega
  rw [num]
  exact congrArg Int.toNat (Int.natCast_emod (6*u) (6*m)).symm

theorem primitive_return (m k : Nat) (odd : m%2=1)
    (hc : Nat.Coprime m (1+3*k)) (high : Bool) :
    Nat.Coprime m (if high then 4+12*k+3*m else 1+3*k+5*m) := by
  have two : Nat.Coprime m 2 := by
    change Nat.gcd m 2=1
    rw [Nat.gcd_comm,Nat.gcd_rec,odd]
    decide
  cases high
  · change Nat.gcd m ((1+3*k)+5*m)=1
    simpa only [Nat.gcd_add_mul_right_right] using (show Nat.gcd m (1+3*k)=1 from hc)
  · change Nat.gcd m ((4+12*k)+3*m)=1
    rw [Nat.gcd_add_mul_right_right,show 4+12*k=(2*2)*(1+3*k) by omega]
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨two,two⟩,hc⟩

#print axioms primitive_return
#print axioms chart
#print axioms profiles
#print axioms physical_return
end GillibertFairTraversal.PairedPrimeRouting.QuaternionTours
