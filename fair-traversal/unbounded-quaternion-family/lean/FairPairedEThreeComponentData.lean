import FairPairedCanonicalComponentProjection
import FairPairedPhysicalBaseCharts
import FairPairedBackwardArc

namespace GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
open PairedPrimeRouting CyclicLift PairedBackwardArc

def base (i : Fin 48) : Physical 2 :=
  physicalPrefix 2 0 (by decide) false (by decide) (letter48 E) (decode48 0) i.val

def orientation {b : Nat} (hb : 0<b) (r : Fin 3) (s : Fin b) : Fin b :=
  if r.val=0 then backIndex hb ⟨0,hb⟩ s else s

def rowLetter (r : Fin 3) (i : Fin 48) : Fin 3 :=
  if r.val=0 then letter48 E (fmod 48 (47-i.val) (by decide)) else letter48 E i

def quotient (x : Fin 3 × Fin 48) : Physical 6 :=
  quotientComponentChart (by decide) (by decide) 0 false base (letter48 E)
    (x.1,orientation (by decide) x.1 x.2)

def port (r : Fin 3) : Fin 48 := if r.val=0 then 0 else if r.val=1 then 30 else 12
def cutColour (r : Fin 3) : Fin 3 := if r.val=0 then 0 else 1
def entry (r : Fin 3) : Physical 6 := quotient (r,port r)
def exit (r : Fin 3) : Physical 6 := physicalStep 6 0 (by decide) false (entry r) (cutColour r)

set_option maxRecDepth 100000 in
theorem base_injective : ∀ i k,base i=base k → i=k := by decide
set_option maxRecDepth 100000 in
theorem base_onto_codes : ∀ i : Fin 48,∃ k,base k=decode48 i := by decide
theorem base_surjective : ∀ z,∃ i,base i=z := by
  intro z
  obtain ⟨i,hi⟩ := base_onto_codes (encode48 z)
  exact ⟨i,hi.trans (decode_encode48 z)⟩
set_option maxRecDepth 100000 in
theorem base_cycle : ∀ i,physicalStep 2 0 (by decide) false (base i) (letter48 E i)=
    base (fmod 48 (i.val+1) (by decide)) := by decide
theorem base_zero : base 0=decode48 0 := rfl

theorem orientation_injective {b : Nat} (hb : 0<b) (r : Fin 3) :
    ∀ s t,orientation hb r s=orientation hb r t → s=t := by
  unfold orientation
  split
  · exact backIndex_injective hb _
  · exact fun _ _ h => h

theorem orientation_surjective {b : Nat} (hb : 0<b) (r : Fin 3) :
    ∀ t,∃ s,orientation hb r s=t := by
  unfold orientation
  split
  · exact backIndex_surjective hb _
  · exact fun t => ⟨t,rfl⟩

theorem orientation_remainder (L : Nat) (hL : 0<L) (r : Fin 3) (s : Fin (L*48)) :
    fmod 48 (orientation (by omega) r s).val (by decide)=
      orientation (by decide) r (fmod 48 s.val (by decide)) := by
  unfold orientation
  split
  · rw [backIndex,intTranslate_nat,backIndex,intTranslate_nat]
    apply Fin.ext
    change ((L*48-(s.val+1)+1)%(L*48))%48=(48-(s.val%48+1)+1)%48
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 48 L)]
    have := s.isLt
    omega
  · rfl

theorem quotient_injective : ∀ x y,quotient x=quotient y → x=y := by
  intro x y h
  have hh := quotientComponentChart_injective (by decide : 0<3) (by decide : 0<48)
    0 false base (letter48 E) base_injective _ _ h
  have hr := congrArg (fun z : Fin 3 × Fin 48 => z.1) hh
  have hs := congrArg (fun z : Fin 3 × Fin 48 => z.2) hh
  change x.1=y.1 at hr
  change orientation (by decide) x.1 x.2=orientation (by decide) y.1 y.2 at hs
  rw [hr] at hs
  exact Prod.ext hr (orientation_injective (by decide) _ _ _ hs)

set_option maxRecDepth 100000 in
theorem quotient_cuts : ∀ (r : Fin 3) (s : Fin 48),quotient (r,s)=entry r →
    quotient (r,intTranslate 48 (by decide) (-1) s)=exit r := by decide
set_option maxRecDepth 100000 in
theorem quotient_joins : ∀ (r : Fin 3) (hr : r.val+1<3),
    physicalStep 6 0 (by decide) false (exit r) 2=entry ⟨r.val+1,hr⟩ := by decide
set_option maxRecDepth 100000 in
theorem quotient_projects_to_base : ∀ (r : Fin 3) (s : Fin 48),
    physicalProject (by decide : 0<2) (quotient (r,s))=base (orientation (by decide) r s) := by decide
set_option maxRecDepth 100000 in
theorem oriented_base_cycle : ∀ (r : Fin 3) (s : Fin 48),
    physicalStep 2 0 (by decide) false (base (orientation (by decide) r s)) (rowLetter r s)=
      base (orientation (by decide) r (fmod 48 (s.val+1) (by decide))) := by decide

#print axioms quotient_cuts
#print axioms quotient_joins
#print axioms orientation_remainder
#print axioms oriented_base_cycle
end GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
