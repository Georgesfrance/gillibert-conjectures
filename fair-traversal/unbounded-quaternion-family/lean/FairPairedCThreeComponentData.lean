import FairPairedCanonicalComponentProjection
import FairPairedPhysicalBaseCharts

namespace GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
open PairedPrimeRouting CyclicLift

def base (i : Fin 48) : Physical 2 :=
  physicalPrefix 2 0 (by decide) false (by decide) (letter48 C)
    (decode48 0) i.val

def quotient (x : Fin 3 × Fin 48) : Physical 6 :=
  quotientComponentChart (by decide) (by decide) 0 false base (letter48 C) x

def row (i : Fin 3) : Fin 3 :=
  if i.val=0 then 0 else if i.val=1 then 2 else 1

def port (i : Fin 3) : Fin 48 :=
  if i.val=0 then 0 else if i.val=1 then 18 else 36

def cutColour (i : Fin 3) : Fin 3 := if i.val=1 then 0 else 2

def entry (i : Fin 3) : Physical 6 := quotient (row i,port i)
def exit (i : Fin 3) : Physical 6 :=
  physicalStep 6 0 (by decide) false (entry i) (cutColour i)

set_option maxRecDepth 100000 in
theorem base_injective : ∀ i k,base i=base k → i=k := by decide

set_option maxRecDepth 100000 in
theorem base_onto_codes : ∀ i : Fin 48,∃ k,base k=decode48 i := by decide

theorem base_surjective : ∀ z,∃ i,base i=z := by
  intro z
  obtain ⟨i,hi⟩ := base_onto_codes (encode48 z)
  exact ⟨i,hi.trans (decode_encode48 z)⟩

set_option maxRecDepth 100000 in
theorem base_cycle : ∀ i,physicalStep 2 0 (by decide) false (base i) (letter48 C i)=
    base (fmod 48 (i.val+1) (by decide)) := by decide

theorem base_zero : base 0=decode48 0 := rfl

theorem row_injective : ∀ i k,row i=row k → i=k := by decide
theorem row_surjective : ∀ r,∃ i,row i=r := by decide

set_option maxRecDepth 100000 in
theorem quotient_cuts : ∀ (i : Fin 3) (s : Fin 48),
    quotient (row i,s)=entry i →
    quotient (row i,intTranslate 48 (by decide) (-1) s)=exit i := by decide

set_option maxRecDepth 100000 in
theorem quotient_joins : ∀ (i : Fin 3) (hi : i.val+1<3),
    physicalStep 6 0 (by decide) false (exit i) 1=entry ⟨i.val+1,hi⟩ := by decide

#print axioms base_injective
#print axioms base_surjective
#print axioms base_cycle
#print axioms quotient_cuts
#print axioms quotient_joins
end GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
