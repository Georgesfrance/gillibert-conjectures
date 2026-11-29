import FairPairedEThreeComponentData
import FairPairedCThreeComponentPath

namespace GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
open PairedPrimeRouting CyclicLift PairedBackwardArc

def routedVertex (L k : Nat) (hL : 0<L) (x : Fin 3 × Fin (L*48)) : Physical (2*(3*L)) :=
  canonicalPhysicalComponent (by decide : 0<3) hL (by decide : 0<48)
    (1+16*k) (6*k) false base (letter48 E) (x.1,orientation (by omega) x.1 x.2)

theorem canonical_E_return (L k : Nat) (hL : 0<L) :
    fibre (physicalPrefix (2*(3*L)) (6*k) (by omega) false (by decide)
      (letter48 E) (assemble (base 0) ⟨0,by omega⟩) 48)=
      fmod (3*L) (3*(1+16*k)) (by omega) := by
  apply Fin.ext
  change (physicalPrefix (2*(3*L)) (6*k) (by omega) false (by decide)
    (letter48 E) (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(3*(1+16*k))%(3*L)
  have hletters : List.ofFn (fun i => (letter48 E i).val)=digits E := by decide
  rw [physicalPrefix_eq_word_fold,hletters,base_zero]
  have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (3*L))).val=origin := rfl
  rw [start,UniformVoltage.physical_E_voltage]
  have hadd : (18+48*((6*k : Nat) : Int))=((6*(3*(1+16*k)) : Nat) : Int) := by
    simp only [Int.natCast_mul,Int.natCast_add]
    omega
  change ((18+48*((6*k : Nat) : Int))%(6*(3*L) : Nat)).toNat/6=_
  rw [hadd]
  have hm := congrArg Int.toNat (Int.natCast_emod (6*(3*(1+16*k))) (6*(3*L))).symm
  rw [hm]
  change (6*(3*(1+16*k)))%(6*(3*L))/6=(3*(1+16*k))%(3*L)
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 (3*(1+16*k)),Nat.mul_div_cancel _ (by decide : 0<6)]
  omega

theorem physical_E_three_component_route (L k : Nat) (hL : 0<L) (hc : Nat.Coprime L (1+16*k)) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i j,p i=p j → i=j) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),
        PhysicalAdj (2*(3*L)) (6*k) (by omega) false (p i) (p ⟨i.val+1,hi⟩)) ∧
      (∀ i,physicalProject (by decide : 0<6) (p (flatten (i,⟨0,by omega⟩)))=entry i) ∧
      (∀ i,physicalProject (by decide : 0<6) (p (flatten (i,⟨L*48-1,by omega⟩)))=exit i) ∧
      (∃ a : Fin 3 → Fin (L*48),∀ x : Fin 3 × Fin (L*48),
        p (flatten x)=routedVertex L k hL (splicePort (by omega) (fun i => (a i).val) x)) := by
  have hstep : ∀ i,physicalStep 2 ((6*k)%2) (by decide) false (base i) (letter48 E i)=
      base (fmod 48 (i.val+1) (by decide)) := by rw [show (6*k)%2=0 by omega]; exact base_cycle
  obtain ⟨hinj,honto,hcycle,hproj,_⟩ := canonical_physical_component_partition
    (d:=3) (L:=L) (b:=48) (u:=1+16*k) (by decide) hL (by decide) hc
    (6*k) false false false rfl rfl base (letter48 E) base_injective base_surjective
    hstep (canonical_E_return L k hL)
  let v := routedVertex L k hL
  have proj (r : Fin 3) (s : Fin (L*48)) :
      physicalProject (by decide : 0<6) (v (r,s))=quotient (r,fmod 48 s.val (by decide)) := by
    have hh := hproj r (orientation (by omega) r s)
    rw [orientation_remainder L hL r s] at hh
    simpa only [v,routedVertex,quotient,quotientComponentChart,
      show (6*k)%6=0 by omega] using hh
  have inj : ∀ x y,v x=v y → x=y := by
    intro x y he
    have hh := hinj _ _ he
    have hr := congrArg (fun z : Fin 3 × Fin (L*48) => z.1) hh
    have hs := congrArg (fun z : Fin 3 × Fin (L*48) => z.2) hh
    change x.1=y.1 at hr
    change orientation (by omega) x.1 x.2=orientation (by omega) y.1 y.2 at hs
    rw [hr] at hs
    exact Prod.ext hr (orientation_injective (by omega) _ _ _ hs)
  have onto : ∀ z,∃ x,v x=z := by
    intro z
    obtain ⟨⟨r,s⟩,hs⟩ := honto z
    obtain ⟨t,ht⟩ := orientation_surjective (by omega) r s
    exact ⟨(r,t),by simpa only [v,routedVertex,ht] using hs⟩
  have cycle : ∀ r s,PhysicalAdj (2*(3*L)) (6*k) (by omega) false (v (r,s))
      (v (r,intTranslate (L*48) (by omega) 1 s)) := by
    intro r s
    by_cases hr : r.val=0
    · obtain ⟨c,hh⟩ := hcycle r (backIndex (by omega) ⟨0,by omega⟩ (intTranslate (L*48) (by omega) 1 s))
      rw [backIndex_cyclic] at hh
      refine ⟨c,?_⟩
      have hi := congrArg (fun z => physicalStep (2*(3*L)) (6*k) (by omega) false z c) hh
      rw [physical_colours_involutive (by omega) (6*k) false (by intro h; cases h)] at hi
      simpa only [v,routedVertex,orientation,if_pos hr] using hi.symm
    · simpa only [v,routedVertex,orientation,if_neg hr] using hcycle r s
  let inRow := fun r z => ∃ s : Fin 48,quotient (r,s)=z
  have rows : ∀ r x,inRow r (physicalProject (by decide : 0<6) (v x)) ↔ x.1=r := by
    intro r x
    rw [proj]
    constructor
    · rintro ⟨s,hs⟩
      exact (congrArg Prod.fst (quotient_injective _ _ hs)).symm
    · intro h; subst r; exact ⟨_,rfl⟩
  have cover := bounded_physical_cover (q:=2*(3*L)) (q₀:=6) ⟨L,by omega⟩
    (by omega) (by decide) (6*k) false false rfl
  apply lift_certified_component_route (by decide : 0<3) (by omega : 0<L*48) v inj onto
    (PhysicalAdj (2*(3*L)) (6*k) (by omega) false) (PhysicalAdj 6 0 (by decide) false)
    (physicalProject (by decide : 0<6)) inRow rows entry exit (fun i => ⟨port i,rfl⟩) ?_
    cycle ?_ ?_ ?_
  · refine ⟨⟨0,by omega⟩,?_⟩
    rw [proj]; rfl
  · intro i s hs
    rw [proj] at hs ⊢
    rw [CThreeComponent.previous_remainder hL (by decide)]
    exact quotient_cuts i _ hs
  · intro i hi
    exact ⟨2,quotient_joins i hi⟩
  · intro x z h
    exact cover.2.2 x z (by simpa only [show (6*k)%6=0 by omega] using h)

#print axioms canonical_E_return
#print axioms physical_E_three_component_route
end GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
