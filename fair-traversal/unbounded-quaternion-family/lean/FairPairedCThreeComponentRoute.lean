import FairPairedCThreeComponentPath

namespace GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
open PairedPrimeRouting CyclicLift

def routedVertex (L k : Nat) (hL : 0<L) (x : Fin 3 × Fin (L*48)) : Physical (2*(3*L)) :=
  canonicalPhysicalComponent (by decide : 0<3) hL (by decide : 0<48)
    1 (6*k) false base (letter48 C) (row x.1,x.2)

theorem physical_C_three_component_route (L k : Nat) (hL : 0<L) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i j,p i=p j → i=j) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),
        PhysicalAdj (2*(3*L)) (6*k) (by omega) false (p i) (p ⟨i.val+1,hi⟩)) ∧
      (∀ i,physicalProject (by decide : 0<6) (p (flatten (i,⟨0,by omega⟩)))=entry i) ∧
      (∀ i,physicalProject (by decide : 0<6) (p (flatten (i,⟨L*48-1,by omega⟩)))=exit i) ∧
      (∃ a : Fin 3 → Fin (L*48),∀ x : Fin 3 × Fin (L*48),
        p (flatten x)=routedVertex L k hL (splicePort (by omega) (fun i => (a i).val) x)) := by
  have heven : (6*k)%2=0 := by omega
  have hstep : ∀ i,physicalStep 2 ((6*k)%2) (by decide) false (base i) (letter48 C i)=
      base (fmod 48 (i.val+1) (by decide)) := by rw [heven]; exact base_cycle
  have hc : Nat.Coprime L 1 := by simp
  obtain ⟨hinj,honto,hcycle,hproj,hrow⟩ := canonical_physical_component_partition
    (d:=3) (L:=L) (b:=48) (u:=1) (by decide) hL (by decide) hc
    (6*k) false false false rfl rfl base (letter48 C) base_injective base_surjective
    hstep (canonical_C_return L k hL)
  let v := routedVertex L k hL
  have proj (i : Fin 3) (s : Fin (L*48)) :
      physicalProject (by decide : 0<6) (v (i,s))=quotient (row i,fmod 48 s.val (by decide)) := by
    simpa only [v,routedVertex,quotient,quotientComponentChart,show (6*k)%6=0 by omega] using hproj (row i) s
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
    exact ⟨(i,s),by simpa only [v,routedVertex,hi] using hr⟩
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
  · exact res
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

#print axioms physical_C_three_component_route
end GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
