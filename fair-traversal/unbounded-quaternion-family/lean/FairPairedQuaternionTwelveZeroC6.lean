import FairPairedQuaternionEvenPhaseWord
import FairPairedQuaternionSplitBaseTours


namespace GillibertFairTraversal.QuaternionTwelveZeroC6
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionEvenPhaseRoute
open QuaternionZeroSplice (orient)

abbrev base := CThreeComponent.base
def row (r : Fin 6) : Fin 6 := if r.val=0 then 0 else if r.val=1 then 5 else if r.val=2 then 2 else if r.val=3 then 1 else if r.val=4 then 4 else 3
def back (r : Fin 6) : Bool := r.val=1 || r.val=2 || r.val=3
def port (r : Fin 6) : Fin 48 := if r.val=0 then 0 else if r.val=1 then 30 else if r.val=2 then 32 else if r.val=3 then 12 else if r.val=4 then 34 else 2
def cut (r : Fin 6) : Fin 3 := if r.val<3 then 2 else if r.val=3 then 0 else 1
def join (r : Fin 6) : Fin 3 := if r.val=1 then 0 else if r.val<3 then 1 else 2
def label (r : Fin 6) (i : Fin 48) : Fin 3 :=
  if back r then letter48 C (fmod 48 (47-i.val) (by decide)) else letter48 C i

set_option maxRecDepth 100000 in
theorem forward_counts : ∀ (a : Fin 48) (c : Fin 3),
    (PeriodicBlockWord.full (letter48 C) a 1).count c=
      (if c.val=0 then 22 else if c.val=1 then 18 else 8) := by decide
set_option maxRecDepth 100000 in
theorem backward_counts : ∀ (a : Fin 48) (c : Fin 3),
    (PeriodicBlockWord.full (fun i => letter48 C (fmod 48 (47-i.val) (by decide))) a 1).count c=
      (if c.val=0 then 22 else if c.val=1 then 18 else 8) := by decide
def small (x : Fin 6 × Fin 48) : Physical 12 :=
  QuaternionEvenPhaseRoute.small (by decide : 0<6) 0 true C base row back x

set_option maxRecDepth 100000 in
theorem cuts : ∀ (r : Fin 6) (s : Fin 48),small (r,s)=small (r,port r) →
    small (r,intTranslate 48 (by decide) (-1) s)=physicalStep 12 0 (by decide) true (small (r,port r)) (cut r) := by decide
set_option maxRecDepth 100000 in
theorem joins : ∀ (r : Fin 6) (hr : r.val+1<6),
    physicalStep 12 0 (by decide) true (physicalStep 12 0 (by decide) true (small (r,port r)) (cut r)) (join r)=
      small (⟨r.val+1,hr⟩,port ⟨r.val+1,hr⟩) := by decide

set_option maxRecDepth 100000 in
theorem row_inj : ∀ (x y : Fin 6),row x=row y → x=y := by decide
set_option maxRecDepth 100000 in
theorem row_onto : ∀ r, ∃ s,row s=r := by decide

theorem half_voltage_coprime (L : Nat) (odd : L%2=1) : Nat.Coprime L ((1+L)/2) := by
  have he : 2*((1+L)/2)=1+L := by omega
  have hh : Nat.Coprime L (2*((1+L)/2)) := by
    rw [he]
    change Nat.gcd L (1+L)=1
    simp only [Nat.gcd_add_self_right,Nat.gcd_one_right]
  exact (Nat.coprime_mul_iff_right.mp hh).2

theorem fibre_return (L j : Nat) (hL : 0<L) (odd : L%2=1) :
    fibre (physicalPrefix (2*(6*L)) j (by omega) true (by decide) (letter48 C)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (6*L) (6*((1+L)/2)) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(6*L)) j (by omega) true (by decide) (letter48 C)
    (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6= (6*((1+L)/2))%(6*L)
  have letters : List.ofFn (fun i => (letter48 C i).val)=digits C := by decide
  have hz : base 0=decode48 0 := CThreeComponent.base_zero
  rw [physicalPrefix_eq_word_fold,letters,hz]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (6*L))).val=origin := rfl
  rw [start,QuaternionSplitBase.C_return (6*L) j (by omega) (by omega)]
  change (6*(3+(6*L)/2))%(6*(6*L))/6= (6*((1+L)/2))%(6*L)
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3+(6*L)/2),Nat.mul_div_cancel _ (by decide : 0<6)]
  congr 1
  omega

def word (L : Nat) := PeriodicBlockWord.word (by decide : 0<6) label port join L

set_option maxRecDepth 100000 in
theorem quaternion_C6_seed (L j : Nat) (hL : 0<L) (odd : L%2=1) (hphase : j%12=0) :
    QuaternionPrimitive.SeedProfile (6*L) j (by omega) (word L) (132*L) (108*L) (48*L-1) := by
  have centralBase : (3*(2*(6*L))/2)%6=0 := by omega
  have centralSmall : (3*(2*(6*L))/2)%(3*(2*6))=
      (if true then 3*(2*6)/2 else 0)%(3*(2*6)) := by change (3*(2*(6*L))/2)%36=18; omega
  obtain ⟨proj,cycle,route⟩ := actual_even_phase_component_route (by decide : 0<6) hL
    (half_voltage_coprime L odd) 0 j (by omega) hphase C base CThreeComponent.base_injective CThreeComponent.base_surjective
    CThreeComponent.base_cycle true centralBase centralSmall row row_inj row_onto
    back port cut join cuts joins (fibre_return L j hL odd)
  have baseLabel : ∀ (r : Fin 6) (i : Fin 48),physicalStep 2 0 (by decide) false
      (base (orient (by decide) (back r) i)) (label r i)=
      base (orient (by decide) (back r) (fmod 48 (i.val+1) (by decide))) := by decide
  have seed := actual_even_phase_component_hamilton_word (by decide : 0<6) hL 0 j (by omega) hphase C base
    CThreeComponent.base_injective true row row_inj back port cut join centralBase centralSmall
    label baseLabel joins proj cycle route
  have baseCounts : ∀ (r : Fin 6) (a : Fin 48) (c : Fin 3),
      (PeriodicBlockWord.full (label r) a 1).count c=(if c.val=0 then 22 else if c.val=1 then 18 else 8) := by
    intro r a c
    cases h : back r
    · have hl : label r=letter48 C := by
        funext i
        simp only [label,h,Bool.false_eq_true,ite_false]
      rw [hl]
      exact forward_counts a c
    · have hl : label r=(fun i => letter48 C (fmod 48 (47-i.val) (by decide))) := by
        funext i
        simp only [label,h,ite_true]
      rw [hl]
      exact backward_counts a c
  have last : ∀ r,label r (fmod 48 (47+(port r).val) (by decide))=cut r := by decide
  have h0 := PeriodicBlockWord.word_count (by decide : 0<6) label port join cut L hL 0 22
    (fun r a => baseCounts r a 0) last
  have h1 := PeriodicBlockWord.word_count (by decide : 0<6) label port join cut L hL 1 18
    (fun r a => baseCounts r a 1) last
  have h2 := PeriodicBlockWord.word_count (by decide : 0<6) label port join cut L hL 2 8
    (fun r a => baseCounts r a 2) last
  change (word L).count 0+1=6*(L*22)+1 at h0
  change (word L).count 1+2=6*(L*18)+2 at h1
  change (word L).count 2+3=6*(L*8)+2 at h2
  exact ⟨seed,by omega,by omega,by omega⟩

#print axioms quaternion_C6_seed
end GillibertFairTraversal.QuaternionTwelveZeroC6
