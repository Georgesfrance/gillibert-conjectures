import FairPairedQuaternionPhaseZeroWord
import FairPairedQuaternionSplitBaseTours


namespace GillibertFairTraversal.QuaternionEvenSixC3
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPhaseZeroRoute
open QuaternionZeroSplice (orient small)

abbrev base := CThreeComponent.base
def row := CThreeComponent.row
def back (_ : Fin 3) : Bool := false
def port (r : Fin 3) : Fin 48 := if r.val=0 then 0 else if r.val=1 then 18 else 36
def cut (r : Fin 3) : Fin 3 := if r.val=1 then 0 else 2
def join (_ : Fin 3) : Fin 3 := 1
def label (_ : Fin 3) (i : Fin 48) : Fin 3 := letter48 C i
def small (x : Fin 3 × Fin 48) : Physical 6 :=
  QuaternionZeroSplice.small (by decide : 0<3) false C base row back x

set_option maxRecDepth 100000 in
theorem cuts : ∀ (r : Fin 3) (s : Fin 48),small (r,s)=small (r,port r) →
    small (r,intTranslate 48 (by decide) (-1) s)=physicalStep 6 0 (by decide) false (small (r,port r)) (cut r) := by decide
set_option maxRecDepth 100000 in
theorem joins : ∀ (r : Fin 3) (hr : r.val+1<3),
    physicalStep 6 0 (by decide) false (physicalStep 6 0 (by decide) false (small (r,port r)) (cut r)) (join r)=
      small (⟨r.val+1,hr⟩,port ⟨r.val+1,hr⟩) := by decide

set_option maxRecDepth 100000 in
theorem row_inj : ∀ (x y : Fin 3),row x=row y → x=y := by decide
set_option maxRecDepth 100000 in
theorem row_onto : ∀ r, ∃ s,row s=r := by decide

theorem half_voltage_coprime (L : Nat) (hL : 0<L) (four : L%4=0) : Nat.Coprime L (1+L/2) := by
  let g := Nat.gcd L (1+L/2)
  have ga : g ∣ L := Nat.gcd_dvd_left _ _
  have gb : g ∣ (1+L/2) := Nat.gcd_dvd_right _ _
  have gd : g ∣ 2 := by
    have hx := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd gb 2) ga
    simpa only [show 2*(1+L/2)-L=2 by omega] using hx
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ hL
  have gle : g ≤ 2 := Nat.le_of_dvd (by decide) gd
  have gn : g≠2 := by
    intro he
    rw [he] at gb
    have := Nat.mod_eq_zero_of_dvd gb
    omega
  show g=1
  omega

theorem fibre_return (L j : Nat) (hL : 0<L) (four : L%4=0) :
    fibre (physicalPrefix (2*(3*L)) j (by omega) true (by decide) (letter48 C)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (3*L) (3*(1+L/2)) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(3*L)) j (by omega) true (by decide) (letter48 C)
    (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6= (3*(1+L/2))%(3*L)
  have letters : List.ofFn (fun i => (letter48 C i).val)=digits C := by decide
  have hz : base 0=decode48 0 := CThreeComponent.base_zero
  rw [physicalPrefix_eq_word_fold,letters,hz]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (3*L))).val=origin := rfl
  rw [start,QuaternionSplitBase.C_return (3*L) j (by omega) (by omega)]
  change (6*(3+(3*L)/2))%(6*(3*L))/6= (3*(1+L/2))%(3*L)
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3+(3*L)/2),Nat.mul_div_cancel _ (by decide : 0<6)]
  congr 1
  omega

def word (L : Nat) := PeriodicBlockWord.word (by decide : 0<3) label port join L

set_option maxRecDepth 100000 in
theorem quaternion_C3_seed (L j : Nat) (hL : 0<L) (four : L%4=0) (hj : j%6=0) :
    QuaternionPrimitive.SeedProfile (3*L) j (by omega) (word L) (66*L-1) (54*L+2) (24*L-2) := by
  have centralBase : (3*(2*(3*L))/2)%6=0 := by omega
  have centralSmall : (3*(2*(3*L))/2)%(3*(2*3))=
      (if false then 3*(2*3)/2 else 0)%(3*(2*3)) := by change (3*(2*(3*L))/2)%18=0; omega
  obtain ⟨proj,cycle,route⟩ := actual_phase_zero_component_route (by decide : 0<3) hL
    (half_voltage_coprime L hL four) j (by omega) hj C base CThreeComponent.base_injective CThreeComponent.base_surjective
    CThreeComponent.base_cycle false centralBase centralSmall row row_inj row_onto
    back port cut join cuts joins (fibre_return L j hL four)
  have baseLabel : ∀ (r : Fin 3) (i : Fin 48),physicalStep 2 0 (by decide) false
      (base (orient (by decide) (back r) i)) (label r i)=
      base (orient (by decide) (back r) (fmod 48 (i.val+1) (by decide))) := by decide
  have seed := actual_phase_zero_component_hamilton_word (by decide : 0<3) hL j (by omega) hj C base
    CThreeComponent.base_injective false row row_inj back port cut join centralBase centralSmall
    label baseLabel joins proj cycle route
  have baseCounts : ∀ (r : Fin 3) (a : Fin 48) (c : Fin 3),
      (PeriodicBlockWord.full (label r) a 1).count c=(if c.val=0 then 22 else if c.val=1 then 18 else 8) := by decide
  have last : ∀ r,label r (fmod 48 (47+(port r).val) (by decide))=cut r := by decide
  have h0 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 0 22
    (fun r a => baseCounts r a 0) last
  have h1 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 1 18
    (fun r a => baseCounts r a 1) last
  have h2 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 2 8
    (fun r a => baseCounts r a 2) last
  change (word L).count 0+1=3*(L*22)+0 at h0
  change (word L).count 1+0=3*(L*18)+2 at h1
  change (word L).count 2+2=3*(L*8)+0 at h2
  exact ⟨seed,by omega,by omega,by omega⟩

#print axioms quaternion_C3_seed
end GillibertFairTraversal.QuaternionEvenSixC3
