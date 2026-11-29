import FairPairedEThreeComponentRoute
import FairPairedCThreeComponentLabels

namespace GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
open PairedPrimeRouting CyclicLift PairedBackwardArc

theorem routed_project_six (L k : Nat) (hL : 0<L) (r : Fin 3) (s : Fin (L*48)) :
    physicalProject (by decide : 0<6) (routedVertex L k hL (r,s))=
      quotient (r,fmod 48 s.val (by decide)) := by
  have hs : ∀ i,physicalStep 2 ((6*k)%2) (by decide) false (base i) (letter48 E i)=
      base (fmod 48 (i.val+1) (by decide)) := by rw [show (6*k)%2=0 by omega]; exact base_cycle
  have hh := canonical_component_projects (d:=3) (L:=L) (b:=48) (u:=1+16*k)
    (by decide) hL (by decide) (6*k) false false false rfl rfl base (letter48 E) hs
    r (orientation (by omega) r s)
  rw [orientation_remainder L hL r s] at hh
  simpa only [routedVertex,quotient,quotientComponentChart,show (6*k)%6=0 by omega] using hh

theorem routed_project_two (L k : Nat) (hL : 0<L) (r : Fin 3) (s : Fin (L*48)) :
    physicalProject (by decide : 0<2) (routedVertex L k hL (r,s))=
      base (orientation (by decide) r (fmod 48 s.val (by decide))) := by
  rw [←CThreeComponent.projection_two_via_six,routed_project_six,quotient_projects_to_base]

theorem routed_cycle_adj (L k : Nat) (hL : 0<L) (r : Fin 3) (s : Fin (L*48)) :
    PhysicalAdj (2*(3*L)) (6*k) (by omega) false (routedVertex L k hL (r,s))
      (routedVertex L k hL (r,intTranslate (L*48) (by omega) 1 s)) := by
  have hs : ∀ i,physicalStep 2 ((6*k)%2) (by decide) false (base i) (letter48 E i)=
      base (fmod 48 (i.val+1) (by decide)) := by rw [show (6*k)%2=0 by omega]; exact base_cycle
  have cycle := canonicalPhysicalComponent_cycle (d:=3) (L:=L) (b:=48) (u:=1+16*k)
    (by decide) hL (by decide) (6*k) false false rfl base (letter48 E) hs (canonical_E_return L k hL)
  by_cases hr : r.val=0
  · obtain ⟨c,hh⟩ := cycle r (backIndex (by omega) ⟨0,by omega⟩ (intTranslate (L*48) (by omega) 1 s))
    rw [backIndex_cyclic] at hh
    refine ⟨c,?_⟩
    have hi := congrArg (fun z => physicalStep (2*(3*L)) (6*k) (by omega) false z c) hh
    rw [physical_colours_involutive (by omega) (6*k) false (by intro h; cases h)] at hi
    simpa only [routedVertex,orientation,if_pos hr] using hi.symm
  · simpa only [routedVertex,orientation,if_neg hr] using cycle r s

theorem routed_cycle_label (L k : Nat) (hL : 0<L) (r : Fin 3) (s : Fin (L*48)) :
    physicalStep (2*(3*L)) (6*k) (by omega) false (routedVertex L k hL (r,s))
      (rowLetter r (fmod 48 s.val (by decide)))=
      routedVertex L k hL (r,intTranslate (L*48) (by omega) 1 s) := by
  apply recover_physical_label (m:=3*L) (by omega) (6*k) false rfl _ _ _ (routed_cycle_adj L k hL r s)
  rw [show (6*k)%2=0 by omega,routed_project_two,routed_project_two]
  rw [show (1 : Int)=((1 : Nat) : Int) from rfl,CThreeComponent.translated_remainder L hL 1 s]
  have hn : fmod 48 ((fmod 48 s.val (by decide)).val+1) (by decide)=
      fmod 48 (s.val+1) (by decide) := by
    apply Fin.ext
    exact Nat.mod_add_mod _ _ _
  rw [←hn]
  exact oriented_base_cycle r (fmod 48 s.val (by decide))

theorem routed_arc_label (L k : Nat) (hL : 0<L) (r : Fin 3) (a : Fin (L*48))
    (ha : a.val%48=(port r).val) (t : Fin (L*48)) (ht : t.val+1<L*48) :
    physicalStep (2*(3*L)) (6*k) (by omega) false
      (routedVertex L k hL (r,intTranslate (L*48) (by omega) (a.val : Int) t))
      (rowLetter r (fmod 48 (t.val+(port r).val) (by decide)))=
      routedVertex L k hL (r,intTranslate (L*48) (by omega) (a.val : Int) ⟨t.val+1,ht⟩) := by
  have hc : fmod 48 (intTranslate (L*48) (by omega) (a.val : Int) t).val (by decide)=
      fmod 48 (t.val+(port r).val) (by decide) := by
    rw [CThreeComponent.translated_remainder L hL]
    apply Fin.ext
    change (t.val+a.val)%48=(t.val+(port r).val)%48
    omega
  have hn : (⟨t.val+1,ht⟩ : Fin (L*48))=intTranslate (L*48) (by omega) 1 t := by
    rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
    exact Fin.ext (Nat.mod_eq_of_lt ht).symm
  have hh := routed_cycle_label L k hL r (intTranslate (L*48) (by omega) (a.val : Int) t)
  rw [hc] at hh
  rw [hn,intTranslate_comp]
  simpa only [intTranslate_comp,Int.add_comm] using hh

theorem selected_port_remainder (L k : Nat) (hL : 0<L) (r : Fin 3) (a : Fin (L*48))
    (ha : physicalProject (by decide : 0<6) (routedVertex L k hL (r,a))=entry r) :
    a.val%48=(port r).val := by
  rw [routed_project_six] at ha
  exact congrArg (fun z : Fin 3 × Fin 48 => z.2.val) (quotient_injective _ _ ha)

set_option maxRecDepth 100000 in
theorem bridge_label (L k : Nat) (hL : 0<L) (r : Fin 3) (hr : r.val+1<3)
    (x y : Physical (2*(3*L)))
    (hx : physicalProject (by decide : 0<6) x=exit r)
    (hy : physicalProject (by decide : 0<6) y=entry ⟨r.val+1,hr⟩)
    (hxy : PhysicalAdj (2*(3*L)) (6*k) (by omega) false x y) :
    physicalStep (2*(3*L)) (6*k) (by omega) false x 2=y := by
  apply recover_physical_label (m:=3*L) (by omega) (6*k) false rfl x y 2 hxy
  rw [show (6*k)%2=0 by omega,←CThreeComponent.projection_two_via_six x,
    ←CThreeComponent.projection_two_via_six y,hx,hy]
  have finite : ∀ (r : Fin 3) (hr : r.val+1<3),
      physicalStep 2 0 (by decide) false (physicalProject (by decide : 0<2) (exit r)) 2=
        physicalProject (by decide : 0<2) (entry ⟨r.val+1,hr⟩) := by decide
  exact finite r hr

#print axioms routed_cycle_label
#print axioms routed_arc_label
#print axioms bridge_label
end GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
