import FairPairedQuaternionEvenPhaseWord
import FairPairedQuaternionZeroC2
import FairPairedQuaternionZeroC6
import FairPairedQuaternionSplitBaseTours

namespace GillibertFairTraversal.QuaternionEvenC2
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionEvenPhaseRoute
open QuaternionZeroSplice (orient)

abbrev base := CThreeComponent.base
def phase (b : Bool) := if b then 2 else 0
def back (b : Bool) (r : Fin 2) : Bool := b && decide (r.val=0)
def port (b : Bool) (r : Fin 2) : Fin 48 := if r.val=0 then 0 else if b then 46 else 18
def cut (b : Bool) (r : Fin 2) : Fin 3 := if b then (if r.val=0 then 0 else 1) else (if r.val=0 then 2 else 0)
def join (b : Bool) (_ : Fin 2) : Fin 3 := if b then 2 else 1
def label (b : Bool) (r : Fin 2) (i : Fin 48) : Fin 3 :=
  if back b r then letter48 C (fmod 48 (47-i.val) (by decide)) else letter48 C i
def q (b : Bool) (x : Fin 2 × Fin 48) : Physical 4 :=
  small (by decide) (phase b) true C base id (back b) x

set_option maxRecDepth 100000 in
theorem cuts : ∀ (b : Bool) (r : Fin 2) (s : Fin 48),q b (r,s)=q b (r,port b r) →
    q b (r,intTranslate 48 (by decide) (-1) s)=physicalStep 4 (phase b) (by decide) true (q b (r,port b r)) (cut b r) := by decide
set_option maxRecDepth 100000 in
theorem joins : ∀ (b : Bool) (r : Fin 2) (hr : r.val+1<2),
    physicalStep 4 (phase b) (by decide) true (physicalStep 4 (phase b) (by decide) true (q b (r,port b r)) (cut b r)) (join b r)=
      q b (⟨r.val+1,hr⟩,port b ⟨r.val+1,hr⟩) := by decide

theorem fibre_return (L j : Nat) (hL : 0<L) (odd : L%2=1) :
    fibre (physicalPrefix (2*(2*L)) j (by omega) true (by decide) (letter48 C)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (2*L) (2*((3+L)/2)) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(2*L)) j (by omega) true (by decide) (letter48 C)
    (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(2*((3+L)/2))%(2*L)
  have letters : List.ofFn (fun i => (letter48 C i).val)=digits C := by decide
  have hz : base 0=decode48 0 := CThreeComponent.base_zero
  rw [physicalPrefix_eq_word_fold,letters,hz]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (2*L))).val=origin := rfl
  rw [start,QuaternionSplitBase.C_return (2*L) j (by omega) (by omega)]
  change (6*(3+(2*L)/2))%(6*(2*L))/6=(2*((3+L)/2))%(2*L)
  rw [show (2*L)/2=L by omega,Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3+L),Nat.mul_div_cancel _ (by decide : 0<6)]
  · rw [show 2*((3+L)/2)=3+L by omega]

def word (L : Nat) (b : Bool) := PeriodicBlockWord.word (by decide : 0<2) (label b) (port b) (join b) L

set_option maxRecDepth 100000 in
theorem quaternion_C2_seed (L j : Nat) (hL : 0<L) (odd : L%2=1) (hc3 : Nat.Coprime L 3) (b : Bool) (hphase : j%4=phase b) (hj : j%2=0) :
    QuaternionPrimitive.SeedProfile (2*L) j (by omega) (word L b) (44*L-1) (if b then 36*L-1 else 36*L+1) (if b then 16*L+1 else 16*L-1) := by
  have centralBase : (3*(2*(2*L))/2)%6=0 := by omega
  have centralSmall : (3*(2*(2*L))/2)%(3*(2*2))=
      (if true then 3*(2*2)/2 else 0)%(3*(2*2)) := by change (3*(2*(2*L))/2)%12=6; omega
  obtain ⟨proj,cycle,route⟩ := actual_even_phase_component_route (by decide : 0<2) hL
    (QuaternionZeroC2.half_voltage_coprime L odd hc3) (phase b) j hj hphase C base CThreeComponent.base_injective CThreeComponent.base_surjective
    CThreeComponent.base_cycle true centralBase centralSmall id (fun _ _ h => h) (fun r => ⟨r,rfl⟩)
    (back b) (port b) (cut b) (join b) (cuts b) (joins b) (fibre_return L j hL odd)
  have baseLabel : ∀ (r : Fin 2) (i : Fin 48),physicalStep 2 0 (by decide) false
      (base (orient (by decide) (back b r) i)) (label b r i)=
      base (orient (by decide) (back b r) (fmod 48 (i.val+1) (by decide))) := by cases b <;> decide
  have seed := actual_even_phase_component_hamilton_word (by decide : 0<2) hL (phase b) j hj hphase C base
    CThreeComponent.base_injective true id (fun _ _ h => h) (back b) (port b) (cut b) (join b) centralBase centralSmall
    (label b) baseLabel (joins b) proj cycle route
  have baseCounts : ∀ (r : Fin 2) (a : Fin 48) (c : Fin 3),
      (PeriodicBlockWord.full (label b r) a 1).count c=(if c.val=0 then 22 else if c.val=1 then 18 else 8) := by
    intro r a c
    cases hb : back b r
    · have hl : label b r=letter48 C := by funext i; simp only [label,hb,Bool.false_eq_true,if_false]
      rw [hl]
      exact QuaternionZeroC6.forward_counts a c
    · have hl : label b r=(fun i => letter48 C (fmod 48 (47-i.val) (by decide))) := by
        funext i
        simp only [label,hb,if_true]
      rw [hl]
      exact QuaternionZeroC6.backward_counts a c
  have last : ∀ r,label b r (fmod 48 (47+(port b r).val) (by decide))=cut b r := by cases b <;> decide
  have h0 := PeriodicBlockWord.word_count (by decide : 0<2) (label b) (port b) (join b) (cut b) L hL 0 22
    (fun r a => baseCounts r a 0) last
  have h1 := PeriodicBlockWord.word_count (by decide : 0<2) (label b) (port b) (join b) (cut b) L hL 1 18
    (fun r a => baseCounts r a 1) last
  have h2 := PeriodicBlockWord.word_count (by decide : 0<2) (label b) (port b) (join b) (cut b) L hL 2 8
    (fun r a => baseCounts r a 2) last
  have ha0 : (word L b).count 0+1=2*(L*22)+0 := by cases b <;> exact h0
  have hs : (word L b).count 1+(if b then 1 else 0)=2*(L*18)+(if b then 0 else 1) := by
    cases b <;> exact h1
  have ht : (word L b).count 2+(if b then 0 else 1)=2*(L*8)+(if b then 1 else 0) := by
    cases b <;> exact h2
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hs ht ⊢ <;> exact ⟨seed,by omega,by omega,by omega⟩

#print axioms quaternion_C2_seed
end GillibertFairTraversal.QuaternionEvenC2
