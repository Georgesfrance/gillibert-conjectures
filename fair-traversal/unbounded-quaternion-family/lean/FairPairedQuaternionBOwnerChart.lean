import FairPairedQuaternionBComponents

namespace GillibertFairTraversal.QuaternionBRowChart
open PairedPrimeRouting PairedPhysicalLift CyclicLift PairedBRowChart

def ownerResidue (d : Nat) (hd : 0<d) (m : Nat) (mirror : Bool) (j n : Nat) : Fin d :=
  intTranslate d hd (QuaternionB.owner m mirror j n) ⟨0,hd⟩

theorem ownerResidue_injective {d L u : Nat} (m j : Nat) (hd : 0<d)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (heven : m%2=0) (mirror : Bool) :
    ∀ a b : Fin d,ownerResidue d hd m mirror j a.val=ownerResidue d hd m mirror j b.val → a=b := by
  have hdq : (d : Int) ∣ 2*(m : Int) := ⟨(L : Int),by exact_mod_cast hsize⟩
  have hdu : (d : Int) ∣ 2+3*(j : Int) := ⟨(u : Int),by exact_mod_cast hvoltage⟩
  intro a b he
  have hh := congrArg (fun z : Fin d => (z.val : Int)) he
  change ((intTranslate d hd (QuaternionB.owner m mirror j a.val) ⟨0,hd⟩).val : Int)=
    ((intTranslate d hd (QuaternionB.owner m mirror j b.val) ⟨0,hd⟩).val : Int) at hh
  rw [intTranslate_val,intTranslate_val] at hh
  simp only [Int.natCast_zero,Int.zero_add] at hh
  exact QuaternionB.owners_distinct m j heven hdq hdu mirror a b
    (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh))

theorem ownerResidue_surjective {d L u : Nat} (m j : Nat) (hd : 0<d)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (heven : m%2=0) (mirror : Bool) :
    ∀ r,∃ n : Fin d,ownerResidue d hd m mirror j n.val=r :=
  fin_surjective_of_injective _ (ownerResidue_injective m j hd hsize hvoltage heven mirror)

def ownerComponent {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) (x : Fin d × Fin (L*24)) : Physical (2*m) :=
  Bcomponent m j hm hd hL hsize u mirror (ownerResidue d hd m mirror j x.1.val,x.2)

theorem ownerComponent_injective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (hc : Nat.Coprime L u) (heven : m%2=0)
    (mirror : Bool) : ∀ x y,
    ownerComponent m j hm hd hL hsize u mirror x=ownerComponent m j hm hd hL hsize u mirror y → x=y := by
  intro x y he
  have hh := Bcomponent_injective m j hm hd hL hsize hc mirror _ _ he
  have hr := congrArg (fun z : Fin d × Fin (L*24) => z.1) hh
  have hs := congrArg (fun z : Fin d × Fin (L*24) => z.2) hh
  exact Prod.ext (ownerResidue_injective m j hd hsize hvoltage heven mirror x.1 y.1 hr) hs

theorem ownerComponent_surjective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (hc : Nat.Coprime L u) (heven : m%2=0)
    (mirror : Bool) : ∀ z,∃ x,ownerComponent m j hm hd hL hsize u mirror x=z := by
  intro z
  obtain ⟨⟨r,s⟩,hs⟩ := Bcomponent_surjective m j hm hd hL hsize hc mirror z
  obtain ⟨n,hn⟩ := ownerResidue_surjective m j hd hsize hvoltage heven mirror r
  exact ⟨(n,s),by simpa only [ownerComponent,hn] using hs⟩

theorem ownerComponent_labelled_cycle {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (mirror : Bool) (r : Fin d) (s : Fin (L*24)) :
    physicalStep (2*m) j (by omega) true (ownerComponent m j hm hd hL hsize u mirror (r,s))
      (letter24 mirror (fmod 24 s.val (by decide)))=
      ownerComponent m j hm hd hL hsize u mirror (r,intTranslate (L*24) (by omega) 1 s) :=
  Bcomponent_labelled_cycle m j hm hd hL hsize hvoltage mirror _ s

theorem Brow_matches_Bowner (m j : Nat) (hm : 0<m) (mirror : Bool) (n : Nat) (i : Fin 24) :
    (Brow m j hm mirror (intTranslate (2*m) (by omega) (QuaternionB.owner m mirror j n) ⟨0,by omega⟩,i)).val=
      ((chosenWord mirror).take i.val).foldl (step (2*m) j true) (Bstart m (QuaternionB.owner m mirror j n)) :=
  Brow_matches_Bstart m j hm mirror (QuaternionB.owner m mirror j n) i

theorem ownerComponent_contains_Bowner_port {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) (n : Fin d) (i : Fin 24) :
    ∃ s,(ownerComponent m j hm hd hL hsize u mirror (n,s)).val=
      ((chosenWord mirror).take i.val).foldl (step (2*m) j true) (Bstart m (QuaternionB.owner m mirror j n.val)) := by
  let a := intTranslate (2*m) (by omega) (QuaternionB.owner m mirror j n.val) ⟨0,by omega⟩
  have hr : a.val%d=(ownerResidue d hd m mirror j n.val).val :=
    PairedBRowChart.normalized_owner_residue m hm hd hsize (QuaternionB.owner m mirror j n.val)
  obtain ⟨s,hs⟩ := (Bcomponent_contains_iff m j hm hd hL hsize hc mirror
    (ownerResidue d hd m mirror j n.val) a i).mpr hr
  exact ⟨s,(congrArg Subtype.val hs).trans (Brow_matches_Bowner m j hm mirror n.val i)⟩

theorem ownerComponent_projects {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) (x : Fin d × Fin (L*24)) :
    physicalProject (by decide : 0<1) (ownerComponent m j hm hd hL hsize u mirror x)=
      base24 mirror (fmod 24 x.2.val (by decide)) :=
  Brow_projects m j hm mirror _

def OwnerPartitionCertificate {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) : Prop :=
  (∀ x y,ownerComponent m j hm hd hL hsize u mirror x=ownerComponent m j hm hd hL hsize u mirror y → x=y) ∧
  (∀ z,∃ x,ownerComponent m j hm hd hL hsize u mirror x=z) ∧
  (∀ r s,physicalStep (2*m) j (by omega) true (ownerComponent m j hm hd hL hsize u mirror (r,s))
    (letter24 mirror (fmod 24 s.val (by decide)))=
    ownerComponent m j hm hd hL hsize u mirror (r,intTranslate (L*24) (by omega) 1 s)) ∧
  (∀ (n : Fin d) (i : Fin 24),∃ s,(ownerComponent m j hm hd hL hsize u mirror (n,s)).val=
    ((chosenWord mirror).take i.val).foldl (step (2*m) j true) (Bstart m (QuaternionB.owner m mirror j n.val))) ∧
  (∀ x,physicalProject (by decide : 0<1) (ownerComponent m j hm hd hL hsize u mirror x)=
    base24 mirror (fmod 24 x.2.val (by decide)))

theorem quaternion_B_owner_partition {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (hc : Nat.Coprime L u) (heven : m%2=0) (mirror : Bool) :
    OwnerPartitionCertificate m j hm hd hL hsize u mirror :=
  ⟨ownerComponent_injective m j hm hd hL hsize hvoltage hc heven mirror,
    ownerComponent_surjective m j hm hd hL hsize hvoltage hc heven mirror,
    ownerComponent_labelled_cycle m j hm hd hL hsize hvoltage mirror,
    ownerComponent_contains_Bowner_port m j hm hd hL hsize hc mirror,
    ownerComponent_projects m j hm hd hL hsize u mirror⟩

#print axioms quaternion_B_owner_partition
#print axioms ownerResidue_injective
end GillibertFairTraversal.QuaternionBRowChart
