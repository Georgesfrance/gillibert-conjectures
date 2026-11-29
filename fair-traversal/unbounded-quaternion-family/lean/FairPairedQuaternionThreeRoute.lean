import FairPairedQuaternionThreeData
import FairPairedQuaternionConstantPaths
import FairPairedBackwardArc
import FairPairedQuaternionOpenPath

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
open PairedPrimeRouting CyclicLift PairedBackwardArc
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem previous_remainder {L b : Nat} (hL : 0<L) (hb : 0<b) (s : Fin (L*b)) :
    fmod b (intTranslate (L*b) (Nat.mul_pos hL hb) (-1) s).val hb=
      intTranslate b hb (-1) (fmod b s.val hb) := by
  let t := intTranslate (L*b) (Nat.mul_pos hL hb) (-1) s
  have hn : intTranslate (L*b) (Nat.mul_pos hL hb) 1 t=s := by
    simp only [t,intTranslate_comp,Int.reduceNeg,Int.add_left_neg,intTranslate_zero]
  have hv := congrArg Fin.val hn
  rw [show (1:Int)=((1:Nat):Int) from rfl,intTranslate_nat] at hv
  change (t.val+1)%(L*b)=s.val at hv
  have hm := congrArg (fun n => n%b) hv
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b L)] at hm
  have hnext : intTranslate b hb 1 (fmod b t.val hb)=fmod b s.val hb := by
    rw [show (1:Int)=((1:Nat):Int) from rfl,intTranslate_nat]
    apply Fin.ext
    change (t.val%b+1)%b=s.val%b
    simpa only [Nat.add_mod,Nat.mod_mod] using hm
  have hh := congrArg (intTranslate b hb (-1)) hnext
  simpa only [intTranslate_comp,Int.add_right_neg,intTranslate_zero] using hh

def phase (j : Nat) : Fin 3 := ⟨j/2%3,Nat.mod_lt _ (by decide)⟩
def unit (L : Nat) := (1+9*L)/2
theorem phase_eq (j : Nat) (hj : j%2=0) : j%6=2*(phase j).val := by simp only [phase]; omega

theorem central_base (L : Nat) (odd : L%2=1) :
    (if true then 3*(2*(3*L))/2 else 0)%6=(if true then 3 else 0)%6 := by
  simp only [if_true]
  have e : 3*(2*(3*L))/2=9*L := by omega
  rw [e]
  omega
theorem central_quot (L : Nat) (odd : L%2=1) :
    (if true then 3*(2*(3*L))/2 else 0)%18=(if true then 9 else 0)%18 := by
  simp only [if_true]
  have e : 3*(2*(3*L))/2=9*L := by omega
  rw [e]
  omega

theorem unit_coprime (L : Nat) (odd : L%2=1) : Nat.Coprime L (unit L) := by
  have double : 2*unit L=1+9*L := by dsimp [unit]; omega
  apply Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ 2)
  rw [double]
  change Nat.gcd L (1+9*L)=1
  simp

theorem canonical_return (L j : Nat) (odd : L%2=1) (hj : j%2=0) :
    fibre (physicalPrefix (2*(3*L)) j (by omega) true (by decide : 0<48) (letter48 tour)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (3*L) (3*unit L) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(3*L)) j (by omega) true (by decide : 0<48) (letter48 tour)
      (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(3*unit L)%(3*L)
  have letters : List.ofFn (fun i => (letter48 tour i).val)=digits tour := by decide
  rw [physicalPrefix_eq_word_fold,letters,base_facts.1]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (3*L))).val=origin := rfl
  rw [start]
  have ret := QuaternionConstantTours.physical_return (3*L) (j/2) (by omega) (by omega) (1:Fin 3)
  have ej : 2*(j/2)=j := by omega
  rw [ej] at ret
  rw [ret]
  have disp : QuaternionConstantTours.displacement (3*L) 1=3*unit L := by
    simp only [QuaternionConstantTours.displacement,show (1:Fin 3)≠0 by decide,if_false,if_true,unit]
    omega
  rw [disp]
  change (6*(3*unit L))%(6*(3*L))/6=(3*unit L)%(3*L)
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3*unit L),Nat.mul_div_cancel _ (by decide : 0<6)]

theorem orient_remainder (L : Nat) (_hL : 0<L) (b : Bool) (s : Fin (L*48)) :
    fmod 48 (orient b s).val (by decide)=orient b (fmod 48 s.val (by decide)) := by
  cases b
  · rfl
  · apply Fin.ext
    change (L*48-(s.val+1))%48=48-(s.val%48+1)
    have := s.isLt
    omega

def vertex (L j : Nat) (hL : 0<L) (x : Fin 3 × Fin (L*48)) :=
  canonicalPhysicalComponent (by decide : 0<3) hL (by decide : 0<48)
    (unit L) j true base (letter48 tour)
    (owner (phase j) x.1,orient (backward (phase j) x.1) x.2)

theorem physical_three_route (L j : Nat) (odd : L%2=1) (hj : j%2=0) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i r,p i=p r → i=r) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),
        PhysicalAdj (2*(3*L)) j (by omega) true (p i) (p ⟨i.val+1,hi⟩)) ∧
      (∀ r,physicalProject (by decide : 0<6) (p (flatten (r,⟨0,by omega⟩)))=entry (phase j) r) ∧
      (∀ r,physicalProject (by decide : 0<6) (p (flatten (r,⟨L*48-1,by omega⟩)))=exit (phase j) r) ∧
      (∃ a : Fin 3 → Fin (L*48),∀ x : Fin 3 × Fin (L*48),
        p (flatten x)=vertex L j (by omega) (splicePort (by omega) (fun r => (a r).val) x)) := by
  have hL : 0<L := by omega
  have hs : ∀ i,physicalStep 2 (j%2) (by decide) true (base i) (letter48 tour i)=
      base (fmod 48 (i.val+1) (by decide)) := by
    rw [hj]
    exact fun i => (base_facts.2.2.2 i).trans (congrArg base (Fin.ext rfl))
  obtain ⟨hinj,honto,hcycle,hproj,_⟩ := canonical_physical_component_partition
    (d:=3) (L:=L) (b:=48) (u:=unit L) (by decide) hL (by decide) (unit_coprime L odd)
    j true true true (central_base L odd) (central_quot L odd) base (letter48 tour)
    base_facts.2.1 base_facts.2.2.1 hs (canonical_return L j odd hj)
  let v := vertex L j hL
  have proj (r : Fin 3) (s : Fin (L*48)) :
      physicalProject (by decide : 0<6) (v (r,s))=qv (phase j) (r,fmod 48 s.val (by decide)) := by
    have h := hproj (owner (phase j) r) (orient (backward (phase j) r) s)
    unfold qv
    rw [quotient_eq]
    simpa only [v,vertex,quotientComponentChart,phase_eq j hj,
      show 2*(phase j).val%6=2*(phase j).val by have := (phase j).isLt; omega,
      orient_remainder L hL] using h
  have inj : ∀ x y,v x=v y → x=y := by
    intro x y he
    have hh := hinj _ _ he
    have hr := (owner_permutation (phase j)).1 _ _ (congrArg Prod.fst hh)
    obtain ⟨r,s⟩ := x
    obtain ⟨r',s'⟩ := y
    dsimp only at hr
    subst r'
    have hs := congrArg Prod.snd hh
    have eqs := (orient_involutive (backward (phase j) r) s).symm.trans
      ((congrArg (orient (backward (phase j) r)) hs).trans (orient_involutive (backward (phase j) r) s'))
    exact congrArg (fun t : Fin (L*48) => (r,t)) eqs
  have onto : ∀ z,∃ x,v x=z := by
    intro z
    obtain ⟨⟨r,s⟩,hz⟩ := honto z
    obtain ⟨a,ha⟩ := (owner_permutation (phase j)).2 r
    refine ⟨(a,orient (backward (phase j) a) s),?_⟩
    simpa only [v,vertex,ha,orient_involutive] using hz
  have cyc : ∀ r s,PhysicalAdj (2*(3*L)) j (by omega) true (v (r,s))
      (v (r,intTranslate (L*48) (by omega) 1 s)) := by
    intro r s
    cases hb : backward (phase j) r
    · simpa only [v,vertex,hb,orient,Bool.false_eq_true,if_false] using hcycle (owner (phase j) r) s
    · have h := hcycle (owner (phase j) r) (intTranslate (L*48) (by omega) 1 s).rev
      rw [rev_cyclic] at h
      obtain ⟨c,hc⟩ := h
      refine ⟨c,?_⟩
      have hh := congrArg (fun z => physicalStep (2*(3*L)) j (by omega) true z c) hc
      rw [physical_colours_involutive (by omega) j true (fun _ => ⟨3*L,rfl⟩)] at hh
      simpa only [v,vertex,hb,orient,if_true] using hh.symm
  let inRow := fun r z => ∃ s : Fin 48,qv (phase j) (r,s)=z
  have rows : ∀ r x,inRow r (physicalProject (by decide : 0<6) (v x)) ↔ x.1=r := by
    intro r x
    rw [proj]
    constructor
    · rintro ⟨s,h⟩
      exact (congrArg Prod.fst (qv_injective _ _ _ h)).symm
    · intro h; subst r; exact ⟨_,rfl⟩
  have cover := bounded_physical_cover (q:=2*(3*L)) (q₀:=6) ⟨L,by omega⟩
    (by omega) (by decide) j true true (central_quot L odd)
  apply lift_certified_component_route (by decide : 0<3) (by omega : 0<L*48)
    v inj onto (PhysicalAdj (2*(3*L)) j (by omega) true)
    (PhysicalAdj 6 (2*(phase j).val) (by decide) true) (physicalProject (by decide : 0<6)) inRow
    rows (entry (phase j)) (exit (phase j)) (fun r => ⟨entryIndex (phase j) r,rfl⟩) _ cyc _ _ _
  · refine ⟨⟨(entryIndex (phase j) 0).val,by have := (entryIndex (phase j) 0).isLt; omega⟩,?_⟩
    rw [proj]
    have e : fmod 48 (entryIndex (phase j) 0).val (by decide)=entryIndex (phase j) 0 :=
      Fin.ext (Nat.mod_eq_of_lt (entryIndex (phase j) 0).isLt)
    exact congrArg (fun s => qv (phase j) (0,s)) e
  · intro r s h
    rw [proj] at h ⊢
    rw [previous_remainder hL (by decide)]
    exact quotient_cuts (phase j) r _ h
  · intro r hr
    exact ⟨bridge (phase j) r,quotient_joins (phase j) r hr⟩
  · intro x z h
    have hz : PhysicalAdj 6 (j%6) (by decide) true (physicalProject (by decide) x) z := by
      simpa only [phase_eq j hj] using h
    exact cover.2.2 x z hz

#print axioms canonical_return
#print axioms orient_remainder
#print axioms physical_three_route
end GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
