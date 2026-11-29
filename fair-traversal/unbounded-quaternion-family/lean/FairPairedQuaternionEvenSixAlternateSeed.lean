import FairPairedQuaternionEvenSixAlternateData

namespace GillibertFairTraversal.QuaternionEvenSixAlternate
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPhaseZeroRoute
open QuaternionZeroSplice (orient small)

theorem fibre_return (L k : Nat) (hL : 0<L) :
    fibre (physicalPrefix (2*(3*L)) (6*k) (by omega) true (by decide) (letter48 w)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (3*L) (3*(1+20*k)) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(3*L)) (6*k) (by omega) true (by decide) (letter48 w)
    (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(3*(1+20*k))%(3*L)
  have letters : List.ofFn (fun i => (letter48 w i).val)=digits w := by decide
  have hz : base 0=decode48 0 := base_zero
  rw [physicalPrefix_eq_word_fold,letters,hz]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (3*L))).val=origin := rfl
  rw [start,physical_return (3*L) (6*k) (by omega)]
  change (6*(3+10*(6*k)))%(6*(3*L))/6=(3*(1+20*k))%(3*L)
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3+10*(6*k)),Nat.mul_div_cancel _ (by decide : 0<6)]
  congr 1
  omega

def word (L : Nat) := PeriodicBlockWord.word (by decide : 0<3) label port join L

set_option maxRecDepth 100000 in
theorem quaternion_alternate_seed (L k : Nat) (hL : 0<L) (even : L%2=0) (hc : Nat.Coprime L (1+20*k)) :
    QuaternionPrimitive.SeedProfile (3*L) (6*k) (by omega) (word L) (30*L+1) (54*L-3) (60*L+1) := by
  have centralBase : (3*(2*(3*L))/2)%6=0 := by omega
  have centralSmall : (3*(2*(3*L))/2)%(3*(2*3))=
      (if false then 3*(2*3)/2 else 0)%(3*(2*3)) := by change (3*(2*(3*L))/2)%18=0; omega
  obtain ⟨proj,cycle,route⟩ := actual_phase_zero_component_route (by decide : 0<3) hL
    hc (6*k) (by omega) (by omega) w base base_injective base_surjective
    base_cycle false centralBase centralSmall id (fun _ _ h => h) (fun r => ⟨r,rfl⟩)
    back port cut join cuts joins (fibre_return L k hL)
  have baseLabel : ∀ (r : Fin 3) (i : Fin 48),physicalStep 2 0 (by decide) false
      (base (orient (by decide) (back r) i)) (label r i)=
      base (orient (by decide) (back r) (fmod 48 (i.val+1) (by decide))) := by decide
  have seed := actual_phase_zero_component_hamilton_word (by decide : 0<3) hL (6*k) (by omega) (by omega) w base
    base_injective false id (fun _ _ h => h) back port cut join centralBase centralSmall
    label baseLabel joins proj cycle route
  have baseCounts : ∀ (r : Fin 3) (a : Fin 48) (c : Fin 3),
      (PeriodicBlockWord.full (label r) a 1).count c=(if c.val=0 then 10 else if c.val=1 then 18 else 20) := by decide
  have last : ∀ r,label r (fmod 48 (47+(port r).val) (by decide))=cut r := by decide
  have h0 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 0 10
    (fun r a => baseCounts r a 0) last
  have h1 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 1 18
    (fun r a => baseCounts r a 1) last
  have h2 := PeriodicBlockWord.word_count (by decide : 0<3) label port join cut L hL 2 20
    (fun r a => baseCounts r a 2) last
  change (word L).count 0+0=3*(L*10)+1 at h0
  change (word L).count 1+3=3*(L*18)+0 at h1
  change (word L).count 2+0=3*(L*20)+1 at h2
  exact ⟨seed,by omega,by omega,by omega⟩

#print axioms quaternion_alternate_seed
end GillibertFairTraversal.QuaternionEvenSixAlternate
