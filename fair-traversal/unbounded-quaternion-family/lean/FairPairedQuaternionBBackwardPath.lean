import FairPairedQuaternionBOwnerChart
import FairPairedBackwardArc

namespace GillibertFairTraversal.QuaternionBBackwardPath
open PairedPrimeRouting PairedPhysicalLift PairedBRowChart PairedBackwardArc CyclicLift

theorem reverse_label_true {b : Nat} (m : Nat) (hm : 0<m) (hb : 0<b) (j : Nat)
    (v : Fin b → Physical (2*m)) (label : Fin b → Fin 3)
    (cycle : ∀ s,physicalStep (2*m) j (by omega) true (v s) (label s)=v (intTranslate b hb 1 s))
    (a t : Fin b) :
    physicalStep (2*m) j (by omega) true (v (backIndex hb a t))
      (label (backIndex hb a (intTranslate b hb 1 t)))=
      v (backIndex hb a (intTranslate b hb 1 t)) := by
  have hh := cycle (backIndex hb a (intTranslate b hb 1 t))
  rw [backIndex_cyclic] at hh
  have hi := congrArg (fun z => physicalStep (2*m) j (by omega) true z
    (label (backIndex hb a (intTranslate b hb 1 t)))) hh
  rw [physical_colours_involutive (by omega) j true (fun _ => ⟨m,rfl⟩)] at hi
  exact hi.symm

def port24 (n : Nat) : Fin 24 := ⟨Bport n,by unfold Bport; omega⟩

theorem raw_prefix_successor (q j : Nat) (mirror : Bool) (i : Fin 24) (x : Vertex) :
    step q j true (((chosenWord mirror).take i.val).foldl (step q j true) x)
      (letter24 mirror i).val=
      ((chosenWord mirror).take (i.val+1)).foldl (step q j true) x := by
  have letter : ∀ (mirror : Bool) (i : Fin 24),
      (chosenWord mirror)[i.val]?=some (letter24 mirror i).val := by decide
  rw [List.take_add_one,letter,List.foldl_append]
  rfl

theorem actual_owner_chord (m j : Nat) (hm : 0<m) (mirror : Bool) (n : Nat) :
    step (2*m) j true
      (step (2*m) j true
        (((chosenWord mirror).take (Bport n)).foldl (step (2*m) j true)
          (Bstart m (QuaternionB.owner m mirror j n))) (letter24 mirror (port24 n)).val) 1=
      ((chosenWord mirror).take (Bport (n+1))).foldl (step (2*m) j true)
        (Bstart m (QuaternionB.owner m mirror j (n+1))) := by
  have hs := raw_prefix_successor (2*m) j mirror (port24 n) (Bstart m (QuaternionB.owner m mirror j n))
  dsimp only [port24] at hs
  dsimp only [port24]
  rw [hs]
  have hh := QuaternionB.actual_chords m j hm mirror (Bport n) (B_ports_follow n).1 (QuaternionB.owner m mirror j n)
  have hp := (B_ports_follow n).2
  simpa only [chosenWord,port24,QuaternionB.owner,←hp] using hh

theorem quaternion_B_backward_path {d L u : Nat} (m j : Nat) (hm : 0<m) (heven : m%2=0)
    (hd : 0<d) (hL : 0<L) (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u)
    (hc : Nat.Coprime L u) (mirror : Bool) :
    ∃ a : Fin d → Fin (L*24),∃ p : Fin (d*(L*24)) → Physical (2*m),
      (∀ r,(QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (r,a r)).val=
        ((chosenWord mirror).take (Bport r.val)).foldl (step (2*m) j true)
          (Bstart m (QuaternionB.owner m mirror j r.val))) ∧
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (d*(L*24))) (hi : i.val+1<d*(L*24)),
        PhysicalAdj (2*m) j (by omega) true (p i) (p ⟨i.val+1,hi⟩)) ∧
      (∀ (r : Fin d) (hr : r.val+1<d),
        physicalStep (2*m) j (by omega) true (p (flatten (r,⟨L*24-1,by omega⟩))) 1=
          p (flatten (⟨r.val+1,hr⟩,⟨0,by omega⟩))) ∧
      (∀ x : Fin d × Fin (L*24),p (flatten x)=
        QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (x.1,backIndex (by omega) (a x.1) x.2)) := by
  classical
  obtain ⟨hinj,honto,hcycle,hports,_⟩ := QuaternionBRowChart.quaternion_B_owner_partition m j hm hd hL hsize hvoltage hc heven mirror
  let a (r : Fin d) := (hports r (port24 r.val)).choose
  have ha (r : Fin d) := (hports r (port24 r.val)).choose_spec
  let v := fun x : Fin d × Fin (L*24) =>
    QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (x.1,backIndex (by omega) (a x.1) x.2)
  have vi : ∀ x y,v x=v y → x=y := by
    intro x y he
    have hh := hinj _ _ he
    have hr := congrArg (fun z : Fin d × Fin (L*24) => z.1) hh
    have hs := congrArg (fun z : Fin d × Fin (L*24) => z.2) hh
    change x.1=y.1 at hr
    change backIndex (by omega) (a x.1) x.2=backIndex (by omega) (a y.1) y.2 at hs
    rw [hr] at hs
    have hss := backIndex_injective (by omega) _ _ _ hs
    exact Prod.ext hr hss
  have vs : ∀ z,∃ x,v x=z := by
    intro z
    obtain ⟨⟨r,s⟩,hs⟩ := honto z
    obtain ⟨t,ht⟩ := backIndex_surjective (by omega) (a r) s
    exact ⟨(r,t),by simpa only [v,ht] using hs⟩
  have cycle : ∀ r t,PhysicalAdj (2*m) j (by omega) true (v (r,t))
      (v (r,intTranslate (L*24) (by omega) 1 t)) := by
    intro r t
    exact ⟨_,reverse_label_true m (by omega) (by omega) j
      (fun s => QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (r,s))
      (fun s => letter24 mirror (fmod 24 s.val (by decide))) (hcycle r) (a r) t⟩
  have joins : ∀ (r : Fin d) (hr : r.val+1<d),
      physicalStep (2*m) j (by omega) true (v (r,⟨L*24-1,by omega⟩)) 1=
        v (⟨r.val+1,hr⟩,⟨0,by omega⟩) := by
    intro r hr
    dsimp only [v]
    rw [backIndex_last,backIndex_first,←hcycle r (a r)]
    apply Subtype.ext
    change step (2*m) j true
      (step (2*m) j true (QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (r,a r)).val
        (letter24 mirror (fmod 24 (a r).val (by decide))).val) 1=_
    have hpos : fmod 24 (a r).val (by decide)=port24 r.val := by
      have hpre := QuaternionBRowChart.Brow_matches_Bowner m j hm mirror r.val (port24 r.val)
      have he : QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (r,a r)=
          QuaternionBRowChart.Brow m j hm mirror
            (intTranslate (2*m) (by omega) (QuaternionB.owner m mirror j r.val) ⟨0,by omega⟩,port24 r.val) :=
        Subtype.ext ((ha r).trans hpre.symm)
      have hh := congrArg (physicalProject (by decide : 0<1)) he
      rw [QuaternionBRowChart.ownerComponent_projects,QuaternionBRowChart.Brow_projects] at hh
      exact base24_injective mirror _ _ hh
    rw [hpos,ha,ha]
    exact actual_owner_chord m j hm mirror r.val
  obtain ⟨p,pi,ps,pa,pe⟩ := long_arc_splice hd (by omega : 0<L*24) v
    (PhysicalAdj (2*m) j (by omega) true) vi vs cycle (fun _ => 0) (by
      intro r hr
      exact ⟨1,by simpa only [splicePort,intTranslate_zero] using joins r hr⟩)
  refine ⟨a,p,ha,pi,ps,pa,?_,?_⟩
  · intro r hr
    rw [pe,pe]
    simpa only [splicePort,intTranslate_zero] using joins r hr
  · intro x
    simpa only [splicePort,intTranslate_zero] using pe x

#print axioms actual_owner_chord
#print axioms quaternion_B_backward_path
end GillibertFairTraversal.QuaternionBBackwardPath
