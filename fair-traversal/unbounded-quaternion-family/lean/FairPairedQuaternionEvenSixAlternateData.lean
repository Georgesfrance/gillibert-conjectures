import FairPairedQuaternionEvenTwoThreeTours
import FairPairedQuaternionPhaseZeroWord
import FairPairedQuaternionSplitBaseTours

namespace GillibertFairTraversal.QuaternionEvenSixAlternate
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPhaseZeroRoute
open QuaternionZeroSplice (orient small)
abbrev w := QuaternionEvenTwoThreeTours.word 1
def base (i : Fin 48) : Physical 2 :=
  physicalPrefix 2 0 (by decide) false (by decide) (letter48 w) (decode48 0) i.val

set_option maxRecDepth 100000 in
theorem base_injective : ∀ (i k : Fin 48),base i=base k → i=k := by decide
set_option maxRecDepth 100000 in
theorem base_onto_codes : ∀ (i : Fin 48),∃ k,base k=decode48 i := by decide
theorem base_surjective : ∀ z,∃ i,base i=z := by
  intro z
  obtain ⟨i,h⟩ := base_onto_codes (encode48 z)
  exact ⟨i,h.trans (decode_encode48 z)⟩
set_option maxRecDepth 100000 in
theorem base_cycle : ∀ i,physicalStep 2 0 (by decide) false (base i) (letter48 w i)=
    base (fmod 48 (i.val+1) (by decide)) := by decide
theorem base_zero : base 0=decode48 0 := rfl

def back (_ : Fin 3) : Bool := false
def port (r : Fin 3) : Fin 48 := if r.val=0 then 2 else if r.val=1 then 30 else 14
def cut (_ : Fin 3) : Fin 3 := 1
def join (r : Fin 3) : Fin 3 := if r.val=0 then 2 else 0
def label (_ : Fin 3) (i : Fin 48) := letter48 w i
def q (x : Fin 3 × Fin 48) : Physical 6 := small (by decide) false w base id back x

set_option maxRecDepth 100000 in
theorem cuts : ∀ (r : Fin 3) (s : Fin 48),q (r,s)=q (r,port r) →
    q (r,intTranslate 48 (by decide) (-1) s)=physicalStep 6 0 (by decide) false (q (r,port r)) (cut r) := by decide
set_option maxRecDepth 100000 in
theorem joins : ∀ (r : Fin 3) (hr : r.val+1<3),
    physicalStep 6 0 (by decide) false (physicalStep 6 0 (by decide) false (q (r,port r)) (cut r)) (join r)=
      q (⟨r.val+1,hr⟩,port ⟨r.val+1,hr⟩) := by decide

theorem physical_return (m j : Nat) (hm : 0<m) :
    (digits w).foldl (step (2*m) j true) origin=(0,(6*(3+10*j))%(6*m),false) := by
  have letters : (digits w).all (·<3)=true := by decide
  have valid : ∀ c∈digits w,c<3 := by
    intro c hc
    exact of_decide_eq_true ((List.all_eq_true.mp letters) c hc)
  have ht : (digits w).foldl (UniformVoltage.traceStep true) UniformVoltage.traceOrigin=
      ⟨0,18,20,10,false⟩ := by decide
  have h := UniformVoltage.trace_fold_decodes m j hm true (digits w) valid UniformVoltage.traceOrigin
  rw [ht] at h
  have he : 18+3*(j:Int)*20+3*(m:Int)*10=
      ((6*(3+10*j):Nat):Int)+(6*m)*5 := by
    simp only [Int.natCast_mul,Int.natCast_add]
    omega
  have hret : (digits w).foldl (step (2*m) j true) origin=
      UniformVoltage.decode m (UniformVoltage.expand m j ⟨0,18,20,10,false⟩) := by
    simpa only [UniformVoltage.traceOrigin,UniformVoltage.decode,UniformVoltage.expand,origin,
      Int.mul_zero,Int.add_zero,Int.zero_emod,Int.toNat_zero] using h.symm
  rw [hret]
  simp only [UniformVoltage.decode,UniformVoltage.expand,he]
  have kill : (((6*(3+10*j):Nat):Int)+(6*(m:Int))*5)%(6*(m:Int))=
      ((6*(3+10*j):Nat):Int)%(6*(m:Int)) := Int.add_mul_emod_self_left _ _ _
  rw [kill]
  exact Prod.ext rfl (Prod.ext (congrArg Int.toNat (Int.natCast_emod (6*(3+10*j)) (6*m)).symm) rfl)

#print axioms cuts
#print axioms joins
#print axioms physical_return
end GillibertFairTraversal.QuaternionEvenSixAlternate
