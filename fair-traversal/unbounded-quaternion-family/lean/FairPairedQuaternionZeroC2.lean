import FairPairedQuaternionZeroWord
import FairPairedQuaternionSplitBaseTours

namespace GillibertFairTraversal.QuaternionZeroC2
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionZeroSplice

abbrev base := CThreeComponent.base
def back (_ : Fin 2) : Bool := false
def port (r : Fin 2) : Fin 48 := if r.val=0 then 0 else 18
def cut (r : Fin 2) : Fin 3 := if r.val=0 then 2 else 0
def join (_ : Fin 2) : Fin 3 := 1
def label (_ : Fin 2) (i : Fin 48) : Fin 3 := letter48 C i
def small (x : Fin 2 × Fin 48) : Physical 4 :=
  QuaternionZeroSplice.small (by decide : 0<2) true C base id back x

set_option maxRecDepth 100000 in
theorem cuts : ∀ (r : Fin 2) (s : Fin 48),small (r,s)=small (r,port r) →
    small (r,intTranslate 48 (by decide) (-1) s)=physicalStep 4 0 (by decide) true (small (r,port r)) (cut r) := by decide
set_option maxRecDepth 100000 in
theorem joins : ∀ (r : Fin 2) (hr : r.val+1<2),
    physicalStep 4 0 (by decide) true (physicalStep 4 0 (by decide) true (small (r,port r)) (cut r)) (join r)=
      small (⟨r.val+1,hr⟩,port ⟨r.val+1,hr⟩) := by decide

theorem half_voltage_coprime (L : Nat) (odd : L%2=1) (hc : Nat.Coprime L 3) :
    Nat.Coprime L ((3+L)/2) := by
  have he : 2*((3+L)/2)=3+L := by omega
  have hh : Nat.Coprime L (2*((3+L)/2)) := by
    rw [he]
    change Nat.gcd L (3+L)=1
    simpa only [Nat.gcd_add_self_right] using (show Nat.gcd L 3=1 from hc)
  exact (Nat.coprime_mul_iff_right.mp hh).2

theorem fibre_return (L : Nat) (hL : 0<L) (odd : L%2=1) :
    fibre (physicalPrefix (2*(2*L)) 0 (by omega) true (by decide) (letter48 C)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (2*L) (2*((3+L)/2)) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(2*L)) 0 (by omega) true (by decide) (letter48 C)
    (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(2*((3+L)/2))%(2*L)
  have letters : List.ofFn (fun i => (letter48 C i).val)=digits C := by decide
  have hz : base 0=decode48 0 := CThreeComponent.base_zero
  rw [physicalPrefix_eq_word_fold,letters,hz]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (2*L))).val=origin := rfl
  rw [start,QuaternionSplitBase.C_return (2*L) 0 (by omega) (by omega)]
  change (6*(3+(2*L)/2))%(6*(2*L))/6=(2*((3+L)/2))%(2*L)
  rw [show (2*L)/2=L by omega,Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3+L),Nat.mul_div_cancel _ (by decide : 0<6)]
  · rw [show 2*((3+L)/2)=3+L by omega]

def word (L : Nat) := PeriodicBlockWord.word (by decide : 0<2) label port join L

set_option maxRecDepth 100000 in
theorem quaternion_C2_seed (L : Nat) (hL : 0<L) (odd : L%2=1) (hc3 : Nat.Coprime L 3) :
    QuaternionPrimitive.SeedProfile (2*L) 0 (by omega) (word L) (44*L-1) (36*L+1) (16*L-1) := by
  have centralBase : (3*(2*(2*L))/2)%6=0 := by omega
  have centralSmall : (3*(2*(2*L))/2)%(3*(2*2))=
      (if true then 3*(2*2)/2 else 0)%(3*(2*2)) := by change (3*(2*(2*L))/2)%12=6; omega
  obtain ⟨proj,cycle,route⟩ := actual_zero_component_route (by decide : 0<2) hL
    (half_voltage_coprime L odd hc3) C base CThreeComponent.base_injective CThreeComponent.base_surjective
    CThreeComponent.base_cycle true centralBase centralSmall id (fun _ _ h => h) (fun r => ⟨r,rfl⟩)
    back port cut join cuts joins (fibre_return L hL odd)
  have baseLabel : ∀ (r : Fin 2) (i : Fin 48),physicalStep 2 0 (by decide) false
      (base (orient (by decide) (back r) i)) (label r i)=
      base (orient (by decide) (back r) (fmod 48 (i.val+1) (by decide))) := by decide
  have seed := actual_zero_component_hamilton_word (by decide : 0<2) hL C base
    CThreeComponent.base_injective true id (fun _ _ h => h) back port cut join centralBase centralSmall
    label baseLabel joins proj cycle route
  have baseCounts : ∀ (r : Fin 2) (a : Fin 48) (c : Fin 3),
      (PeriodicBlockWord.full (label r) a 1).count c=(if c.val=0 then 22 else if c.val=1 then 18 else 8) := by decide
  have last : ∀ r,label r (fmod 48 (47+(port r).val) (by decide))=cut r := by decide
  have h0 := PeriodicBlockWord.word_count (by decide : 0<2) label port join cut L hL 0 22
    (fun r a => baseCounts r a 0) last
  have h1 := PeriodicBlockWord.word_count (by decide : 0<2) label port join cut L hL 1 18
    (fun r a => baseCounts r a 1) last
  have h2 := PeriodicBlockWord.word_count (by decide : 0<2) label port join cut L hL 2 8
    (fun r a => baseCounts r a 2) last
  change (word L).count 0+1=2*(L*22)+0 at h0
  change (word L).count 1+0=2*(L*18)+1 at h1
  change (word L).count 2+1=2*(L*8)+0 at h2
  exact ⟨seed,by omega,by omega,by omega⟩

#print axioms quaternion_C2_seed
end GillibertFairTraversal.QuaternionZeroC2
