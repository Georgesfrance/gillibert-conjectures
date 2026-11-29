import FairPairedQuaternionBBackwardPath
import FairPairedBChainIndex

namespace GillibertFairTraversal.QuaternionBBackwardPath
open PairedPrimeRouting PairedPhysicalLift PairedBRowChart PairedBackwardArc CyclicLift PairedBBackwardPath

theorem B_selected_port_remainder {d L u : Nat} (m j : Nat) (hm : 0<m)
    (hd : 0<d) (hL : 0<L) (hsize : 2*m=d*L) (mirror : Bool) (n : Fin d) (a : Fin (L*24))
    (ha : (QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (n,a)).val=
      ((chosenWord mirror).take (Bport n.val)).foldl (step (2*m) j true)
        (Bstart m (QuaternionB.owner m mirror j n.val))) :
    a.val%24=Bport n.val := by
  have hpre := QuaternionBRowChart.Brow_matches_Bowner m j hm mirror n.val (port24 n.val)
  have he : QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (n,a)=
      QuaternionBRowChart.Brow m j hm mirror
        (intTranslate (2*m) (by omega) (QuaternionB.owner m mirror j n.val) ⟨0,by omega⟩,port24 n.val) :=
    Subtype.ext (ha.trans hpre.symm)
  have hh := congrArg (physicalProject (by decide : 0<1)) he
  rw [QuaternionBRowChart.ownerComponent_projects,QuaternionBRowChart.Brow_projects] at hh
  have hs := base24_injective mirror _ _ hh
  exact congrArg Fin.val hs

theorem backIndex_letter_remainder (L : Nat) (hL : 0<L) (n : Nat) (a t : Fin (L*24))
    (ha : a.val%24=Bport n) (ht : t.val+1<L*24) :
    fmod 24 (backIndex (by omega) a ⟨t.val+1,ht⟩).val (by decide)=
      fmod 24 (Bport n+23-t.val%24) (by decide) := by
  rw [backIndex,intTranslate_nat]
  apply Fin.ext
  change ((L*24-(t.val+1+1)+(a.val+1))%(L*24))%24=(Bport n+23-t.val%24)%24
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 24 L)]
  have hport : 7≤Bport n ∧ Bport n≤23 := by unfold Bport; omega
  have hh := a.isLt
  omega

theorem B_arc_label {d L u : Nat} (m j : Nat) (hm : 0<m)
    (hd : 0<d) (hL : 0<L) (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u)
    (mirror : Bool) (r : Fin d) (a t : Fin (L*24))
    (ha : a.val%24=Bport r.val) (ht : t.val+1<L*24) :
    physicalStep (2*m) j (by omega) true
      (QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (r,backIndex (by omega) a t))
      (backLetter mirror r.val t.val)=
      QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (r,backIndex (by omega) a ⟨t.val+1,ht⟩) := by
  have hh := reverse_label_true m hm (by omega : 0<L*24) j
    (fun s => QuaternionBRowChart.ownerComponent m j hm hd hL hsize u mirror (r,s))
    (fun s => letter24 mirror (fmod 24 s.val (by decide)))
    (QuaternionBRowChart.ownerComponent_labelled_cycle m j hm hd hL hsize hvoltage mirror r) a t
  have hn : intTranslate (L*24) (by omega) 1 t=(⟨t.val+1,ht⟩ : Fin (L*24)) := by
    rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
    exact Fin.ext (Nat.mod_eq_of_lt ht)
  rw [hn,backIndex_letter_remainder L hL r.val a t ha ht] at hh
  exact hh

#print axioms B_selected_port_remainder
#print axioms backIndex_letter_remainder
#print axioms B_arc_label
end GillibertFairTraversal.QuaternionBBackwardPath
