import FairPairedQuaternionPhaseZeroWord
import FairPairedQuaternionSplitBaseTours
import FairPairedEThreeComponentData

namespace GillibertFairTraversal.QuaternionEvenSixE3
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPhaseZeroRoute
open QuaternionZeroSplice (orient small)

abbrev base := EThreeComponent.base
def back (r : Fin 3) : Bool := r.val=0
def port (r : Fin 3) : Fin 48 := if r.val=0 then 0 else if r.val=1 then 30 else 12
def cut (r : Fin 3) : Fin 3 := if r.val=0 then 0 else 1
def join (_ : Fin 3) : Fin 3 := 2
def label (r : Fin 3) (i : Fin 48) : Fin 3 := EThreeComponent.rowLetter r i
def small (x : Fin 3 × Fin 48) : Physical 6 :=
  QuaternionZeroSplice.small (by decide : 0<3) false E base id back x

set_option maxRecDepth 100000 in
theorem cuts : ∀ (r : Fin 3) (s : Fin 48),small (r,s)=small (r,port r) →
    small (r,intTranslate 48 (by decide) (-1) s)=physicalStep 6 0 (by decide) false (small (r,port r)) (cut r) := by decide
set_option maxRecDepth 100000 in
theorem joins : ∀ (r : Fin 3) (hr : r.val+1<3),
    physicalStep 6 0 (by decide) false (physicalStep 6 0 (by decide) false (small (r,port r)) (cut r)) (join r)=
      small (⟨r.val+1,hr⟩,port ⟨r.val+1,hr⟩) := by decide

theorem fibre_return (L k : Nat) (hL : 0<L) :
    fibre (physicalPrefix (2*(3*L)) (6*k) (by omega) true (by decide) (letter48 E)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (3*L) (3*(1+16*k)) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(3*L)) (6*k) (by omega) true (by decide) (letter48 E)
    (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(3*(1+16*k))%(3*L)
  have letters : List.ofFn (fun i => (letter48 E i).val)=digits E := by decide
  have hz : base 0=decode48 0 := EThreeComponent.base_zero
  rw [physicalPrefix_eq_word_fold,letters,hz]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (3*L))).val=origin := rfl
  rw [start,QuaternionSplitBase.E_return (3*L) (6*k) (by omega)]
  change (6*(3+8*(6*k)))%(6*(3*L))/6=(3*(1+16*k))%(3*L)
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3+8*(6*k)),Nat.mul_div_cancel _ (by decide : 0<6)]
  congr 1
  omega

def word (L : Nat) := PeriodicBlockWord.word (by decide : 0<3) label port join L

set_option maxRecDepth 100000 in
theorem quaternion_E3_seed (L k : Nat) (hL : 0<L) (even : L%2=0) (hc : Nat.Coprime L (1+16*k)) :
    QuaternionPrimitive.SeedProfile (3*L) (6*k) (by omega) (word L) (42*L-1) (54*L-2) (48*L+2) := by
  have centralBase : (3*(2*(3*L))/2)%6=0 := by omega
  have centralSmall : (3*(2*(3*L))/2)%(3*(2*3))=
      (if false then 3*(2*3)/2 else 0)%(3*(2*3)) := by change (3*(2*(3*L))/2)%18=0; omega
  obtain ⟨proj,cycle,route⟩ := actual_phase_zero_component_route (by decide : 0<3) hL
    hc (6*k) (by omega) (by omega) E base EThreeComponent.base_injective EThreeComponent.base_surjective
    EThreeComponent.base_cycle false centralBase centralSmall id (fun _ _ h => h) (fun r => ⟨r,rfl⟩)
    back port cut join cuts joins (fibre_return L k hL)
  have baseLabel : ∀ (r : Fin 3) (i : Fin 48),physicalStep 2 0 (by decide) false
      (base (orient (by decide) (back r) i)) (label r i)=
      base (orient (by decide) (back r) (fmod 48 (i.val+1) (by decide))) := by decide
  have seed := actual_phase_zero_component_hamilton_word (by decide : 0<3) hL (6*k) (by omega) (by omega) E base
    EThreeComponent.base_injective false id (fun _ _ h => h) back port cut join centralBase centralSmall
    label baseLabel joins proj cycle route
  have baseCounts : ∀ (r : Fin 3) (a : Fin 48) (c : Fin 3),
      (PeriodicBlockWord.full (label r) a 1).count c=(if c.val=0 then 14 else if c.val=1 then 18 else 16) := by decide
  have last : ∀ r,label r (fmod 48 (47+(port r).val) (by decide))=cut r := by decide
  have h0 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 0 14
    (fun r a => baseCounts r a 0) last
  have h1 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 1 18
    (fun r a => baseCounts r a 1) last
  have h2 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 2 16
    (fun r a => baseCounts r a 2) last
  change (word L).count 0+1=3*(L*14)+0 at h0
  change (word L).count 1+2=3*(L*18)+0 at h1
  change (word L).count 2+0=3*(L*16)+2 at h2
  exact ⟨seed,by omega,by omega,by omega⟩

#print axioms quaternion_E3_seed
end GillibertFairTraversal.QuaternionEvenSixE3
