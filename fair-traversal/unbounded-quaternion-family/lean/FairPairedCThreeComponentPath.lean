import FairPairedCThreeComponentData
import FairPairedUniformVoltage
import FairLongArcSplice

namespace GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
open PairedPrimeRouting CyclicLift

theorem previous_remainder {L b : Nat} (hL : 0<L) (hb : 0<b)
    (s : Fin (L*b)) :
    fmod b (intTranslate (L*b) (Nat.mul_pos hL hb) (-1) s).val hb=
      intTranslate b hb (-1) (fmod b s.val hb) := by
  let t := intTranslate (L*b) (Nat.mul_pos hL hb) (-1) s
  have hn : intTranslate (L*b) (Nat.mul_pos hL hb) 1 t=s := by
    simp only [t,intTranslate_comp,Int.reduceNeg,Int.add_left_neg,intTranslate_zero]
  have hv := congrArg Fin.val hn
  rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat] at hv
  change (t.val+1)%(L*b)=s.val at hv
  have hm := congrArg (fun n => n%b) hv
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b L)] at hm
  have hnext : intTranslate b hb 1 (fmod b t.val hb)=fmod b s.val hb := by
    rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
    apply Fin.ext
    change (t.val%b+1)%b=s.val%b
    simpa only [Nat.add_mod,Nat.mod_mod] using hm
  have hh := congrArg (intTranslate b hb (-1)) hnext
  simpa only [intTranslate_comp,Int.add_right_neg,intTranslate_zero] using hh

theorem canonical_C_return (L k : Nat) (hL : 0<L) :
    fibre (physicalPrefix (2*(3*L)) (6*k) (by omega) false (by decide)
      (letter48 C) (assemble (base 0) ⟨0,by omega⟩) 48)=
      fmod (3*L) 3 (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(3*L)) (6*k) (by omega) false (by decide)
    (letter48 C) (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=3%(3*L)
  have hletters : List.ofFn (fun i => (letter48 C i).val)=digits C := by decide
  rw [physicalPrefix_eq_word_fold,hletters,base_zero]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (3*L))).val=origin := rfl
  rw [start,UniformVoltage.physical_C_voltage]
  change ((18 : Int)%(6*(3*L) : Nat)).toNat/6=3%(3*L)
  have hm := congrArg Int.toNat (Int.natCast_emod 18 (6*(3*L))).symm
  change ((↑(18 : Nat) : Int)%↑(6*(3*L) : Nat)).toNat/6=_
  rw [hm]
  change (6*3)%(6*(3*L))/6=3%(3*L)
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 3,Nat.mul_div_cancel _ (by decide : 0<6)]
  omega

/-- The actual split C path when its voltage has three components.
No path, partition or cycle chart is supplied as a hypothesis. -/
theorem physical_C_three_component_path (L k : Nat) (hL : 0<L) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i j,p i=p j → i=j) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),
        PhysicalAdj (2*(3*L)) (6*k) (by omega) false (p i) (p ⟨i.val+1,hi⟩)) := by
  have heven : (6*k)%2=0 := by omega
  have hstep : ∀ i,physicalStep 2 ((6*k)%2) (by decide) false (base i) (letter48 C i)=
      base (fmod 48 (i.val+1) (by decide)) := by rw [heven]; exact base_cycle
  have hc : Nat.Coprime L 1 := by simp
  obtain ⟨hinj,honto,hcycle,hproj,hrow⟩ := canonical_physical_component_partition
    (d:=3) (L:=L) (b:=48) (u:=1) (by decide) hL (by decide) hc
    (6*k) false false false rfl rfl base (letter48 C) base_injective base_surjective
    hstep (canonical_C_return L k hL)
  let v := fun x : Fin 3 × Fin (L*48) =>
    canonicalPhysicalComponent (by decide : 0<3) hL (by decide : 0<48)
      1 (6*k) false base (letter48 C) (row x.1,x.2)
  have proj (i : Fin 3) (s : Fin (L*48)) :
      physicalProject (by decide : 0<6) (v (i,s))=quotient (row i,fmod 48 s.val (by decide)) := by
    simpa only [v,quotient,quotientComponentChart,show (6*k)%6=0 by omega] using hproj (row i) s
  have inj : ∀ x y,v x=v y → x=y := by
    intro x y h
    have hh := hinj _ _ h
    have hs := congrArg (fun z : Fin 3 × Fin (L*48) => z.2) hh
    have hr := congrArg (fun z : Fin 3 × Fin (L*48) => z.1) hh
    exact Prod.ext (row_injective _ _ hr) hs
  have onto : ∀ z,∃ x,v x=z := by
    intro z
    obtain ⟨⟨r,s⟩,hr⟩ := honto z
    obtain ⟨i,hi⟩ := row_surjective r
    exact ⟨(i,s),by simpa only [v,hi] using hr⟩
  let inRow := fun i z => ∃ s : Fin 48,quotient (row i,s)=z
  have rows : ∀ i x,inRow i (physicalProject (by decide : 0<6) (v x)) ↔ x.1=i := by
    intro i x
    rw [proj]
    constructor
    · rintro ⟨s,hs⟩
      have hh := quotientComponentChart_injective (by decide : 0<3) (by decide : 0<48)
        0 false base (letter48 C) base_injective _ _ hs
      exact (row_injective _ _ (congrArg Prod.fst hh)).symm
    · intro h; subst i; exact ⟨_,rfl⟩
  have cover := bounded_physical_cover (q:=2*(3*L)) (q₀:=6) ⟨L,by omega⟩
    (by omega) (by decide) (6*k) false false rfl
  have res := lift_certified_component_route (by decide : 0<3) (by omega : 0<L*48)
    v inj onto (PhysicalAdj (2*(3*L)) (6*k) (by omega) false)
    (PhysicalAdj 6 0 (by decide) false) (physicalProject (by decide : 0<6)) inRow
    rows entry exit (fun i => ⟨port i,rfl⟩) ?_
    (fun i s => hcycle (row i) s) ?_ ?_ ?_
  · obtain ⟨p,hi,hs,ha,_⟩ := res
    exact ⟨p,hi,hs,ha⟩
  · refine ⟨⟨0,by omega⟩,?_⟩
    rw [proj]
    rfl
  · intro i s hs
    rw [proj] at hs ⊢
    rw [previous_remainder hL (by decide)]
    exact quotient_cuts i _ hs
  · intro i hi
    exact ⟨1,quotient_joins i hi⟩
  · intro x z h
    have hz : PhysicalAdj 6 ((6*k)%6) (by decide) false (physicalProject (by decide) x) z := by
      simpa only [show (6*k)%6=0 by omega] using h
    exact cover.2.2 x z hz

theorem physical_C_three_component_path_of_mod (L j : Nat) (hL : 0<L)
    (hj : j%6=0) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),
        PhysicalAdj (2*(3*L)) j (by omega) false (p i) (p ⟨i.val+1,hi⟩)) := by
  have he : j=6*(j/6) := by omega
  simpa only [←he] using physical_C_three_component_path L (j/6) hL

#print axioms previous_remainder
#print axioms canonical_C_return
#print axioms physical_C_three_component_path
#print axioms physical_C_three_component_path_of_mod
end GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
