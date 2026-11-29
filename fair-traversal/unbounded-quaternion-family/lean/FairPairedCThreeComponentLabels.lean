import FairPairedCThreeComponentRoute
import FairPairedEdgeLabels

namespace GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
open PairedPrimeRouting CyclicLift

theorem projection_two_via_six {q : Nat} (x : Physical q) :
    physicalProject (by decide : 0<2) (physicalProject (by decide : 0<6) x)=
      physicalProject (by decide : 0<2) x := by
  apply Subtype.ext
  change (x.val.1,(x.val.2.1%18)%6,x.val.2.2)=(x.val.1,x.val.2.1%6,x.val.2.2)
  rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 18)]

set_option maxRecDepth 100000 in
theorem quotient_projects_to_base : ∀ (r : Fin 3) (s : Fin 48),
    physicalProject (by decide : 0<2) (quotient (r,s))=base s := by decide

theorem routed_project_six (L k : Nat) (hL : 0<L) (i : Fin 3) (s : Fin (L*48)) :
    physicalProject (by decide : 0<6) (routedVertex L k hL (i,s))=
      quotient (row i,fmod 48 s.val (by decide)) := by
  have hs : ∀ i,physicalStep 2 ((6*k)%2) (by decide) false (base i) (letter48 C i)=
      base (fmod 48 (i.val+1) (by decide)) := by
    rw [show (6*k)%2=0 by omega]
    exact base_cycle
  have h := canonical_component_projects (d:=3) (L:=L) (b:=48) (u:=1)
    (by decide) hL (by decide) (6*k) false false false rfl rfl
    base (letter48 C) hs (row i) s
  simpa only [routedVertex,quotient,quotientComponentChart,show (6*k)%6=0 by omega] using h

theorem routed_project_two (L k : Nat) (hL : 0<L) (i : Fin 3) (s : Fin (L*48)) :
    physicalProject (by decide : 0<2) (routedVertex L k hL (i,s))=
      base (fmod 48 s.val (by decide)) := by
  rw [←projection_two_via_six,routed_project_six,quotient_projects_to_base]

theorem routed_cycle_label (L k : Nat) (hL : 0<L) (i : Fin 3) (s : Fin (L*48)) :
    physicalStep (2*(3*L)) (6*k) (by omega) false (routedVertex L k hL (i,s))
      (letter48 C (fmod 48 s.val (by decide)))=
      routedVertex L k hL (i,intTranslate (L*48) (by omega) 1 s) := by
  apply label_at_cycle_index (m:=3*L) (L:=L) (by omega) hL (6*k) false rfl C base
    (fun t => by
      rw [show (6*k)%2=0 by omega]
      exact (base_cycle t).trans (congrArg base (Fin.ext rfl)))
    (fun t => routedVertex L k hL (i,t))
    (fun t => canonicalPhysicalComponent_cycle (u:=1) (by decide : 0<3) hL (by decide : 0<48)
      (6*k) false false rfl base (letter48 C)
      (by simpa only [show (6*k)%2=0 by omega] using base_cycle)
      (canonical_C_return L k hL) (row i) t)
    (routed_project_two L k hL i) s

theorem translated_remainder (L : Nat) (hL : 0<L) (a : Nat) (t : Fin (L*48)) :
    fmod 48 (intTranslate (L*48) (by omega) (a : Int) t).val (by decide)=
      fmod 48 (t.val+a) (by decide) := by
  rw [intTranslate_nat]
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 48 L)

theorem routed_arc_label (L k : Nat) (hL : 0<L) (i : Fin 3) (a : Fin (L*48))
    (ha : a.val%48=(port i).val) (t : Fin (L*48)) (ht : t.val+1<L*48) :
    physicalStep (2*(3*L)) (6*k) (by omega) false
      (routedVertex L k hL (i,intTranslate (L*48) (by omega) (a.val : Int) t))
      (letter48 C (fmod 48 (t.val+(port i).val) (by decide)))=
      routedVertex L k hL
        (i,intTranslate (L*48) (by omega) (a.val : Int) ⟨t.val+1,ht⟩) := by
  have hc : fmod 48 (intTranslate (L*48) (by omega) (a.val : Int) t).val (by decide)=
      fmod 48 (t.val+(port i).val) (by decide) := by
    rw [translated_remainder L hL]
    apply Fin.ext
    change (t.val+a.val)%48=(t.val+(port i).val)%48
    omega
  have hn : (⟨t.val+1,ht⟩ : Fin (L*48))=intTranslate (L*48) (by omega) 1 t := by
    rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
    exact Fin.ext (Nat.mod_eq_of_lt ht).symm
  have hh := routed_cycle_label L k hL i (intTranslate (L*48) (by omega) (a.val : Int) t)
  rw [hc] at hh
  rw [hn,intTranslate_comp]
  simpa only [intTranslate_comp,Int.add_comm] using hh

theorem selected_port_remainder (L k : Nat) (hL : 0<L) (i : Fin 3) (a : Fin (L*48))
    (ha : physicalProject (by decide : 0<6) (routedVertex L k hL (i,a))=entry i) :
    a.val%48=(port i).val := by
  rw [routed_project_six] at ha
  have hh := quotientComponentChart_injective (by decide : 0<3) (by decide : 0<48)
    0 false base (letter48 C) base_injective _ _ ha
  exact congrArg (fun z : Fin 3 × Fin 48 => z.2.val) hh

set_option maxRecDepth 100000 in
theorem bridge_label (L k : Nat) (hL : 0<L) (i : Fin 3) (hi : i.val+1<3)
    (x y : Physical (2*(3*L)))
    (hx : physicalProject (by decide : 0<6) x=exit i)
    (hy : physicalProject (by decide : 0<6) y=entry ⟨i.val+1,hi⟩)
    (hxy : PhysicalAdj (2*(3*L)) (6*k) (by omega) false x y) :
    physicalStep (2*(3*L)) (6*k) (by omega) false x 1=y := by
  apply recover_physical_label (m:=3*L) (by omega) (6*k) false rfl x y 1 hxy
  rw [show (6*k)%2=0 by omega,←projection_two_via_six x,←projection_two_via_six y,hx,hy]
  have finite : ∀ (i : Fin 3) (hi : i.val+1<3),
      physicalStep 2 0 (by decide) false (physicalProject (by decide : 0<2) (exit i)) 1=
        physicalProject (by decide : 0<2) (entry ⟨i.val+1,hi⟩) := by decide
  exact finite i hi

#print axioms routed_cycle_label
#print axioms routed_arc_label
#print axioms selected_port_remainder
#print axioms bridge_label
end GillibertFairTraversal.PairedPhysicalLift.CThreeComponent
