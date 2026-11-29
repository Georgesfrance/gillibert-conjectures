import FairPairedQuaternionBReturn

namespace GillibertFairTraversal.QuaternionBRowChart
open PairedPrimeRouting PairedPhysicalLift CyclicLift PairedBRowChart

def Bcomponent {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) (x : Prod (Fin d) (Fin (L*24))) : Physical (2*m) :=
  Brow m j hm mirror
    (Fin.cast hsize.symm (componentOrbit hd hL u (x.1,(decode (by decide : 0<24) x.2).1)),
      (decode (by decide : 0<24) x.2).2)

theorem Bcomponent_injective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) : forall x y,
    Bcomponent m j hm hd hL hsize u mirror x=Bcomponent m j hm hd hL hsize u mirror y -> x=y := by
  intro x y he
  have hh := Brow_injective m j hm mirror _ _ he
  have hf := congrArg (fun z : Prod (Fin (2*m)) (Fin 24) => z.1.val) hh
  have ho : componentOrbit hd hL u (x.1,(decode (by decide : 0<24) x.2).1)=
      componentOrbit hd hL u (y.1,(decode (by decide : 0<24) y.2).1) := Fin.ext hf
  have hp := componentOrbit_injective hd hL hc _ _ ho
  have hr : x.1=y.1 := congrArg (fun z : Prod (Fin d) (Fin L) => z.1) hp
  have ht : (decode (by decide : 0<24) x.2).1=(decode (by decide : 0<24) y.2).1 :=
    congrArg (fun z : Prod (Fin d) (Fin L) => z.2) hp
  have hi : (decode (by decide : 0<24) x.2).2=(decode (by decide : 0<24) y.2).2 :=
    congrArg (fun z : Prod (Fin (2*m)) (Fin 24) => z.2) hh
  have hdec := Prod.ext ht hi
  have hs := congrArg flatten hdec
  exact Prod.ext hr (by simpa only [flatten_decode] using hs)

theorem Bcomponent_surjective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) : forall z,
    exists x,Bcomponent m j hm hd hL hsize u mirror x=z := by
  intro z
  obtain ⟨⟨owner,i⟩,hi⟩ := Brow_surjective m j hm mirror z
  obtain ⟨⟨r,t⟩,ht⟩ := componentOrbit_surjective hd hL hc (Fin.cast hsize owner)
  refine ⟨(r,flatten (t,i)),?_⟩
  unfold Bcomponent
  rw [decode_flatten]
  have he : Fin.cast hsize.symm (componentOrbit hd hL u (r,t))=owner := by
    apply Fin.ext
    exact congrArg (fun x : Fin (d*L) => x.val) ht
  rw [he]
  exact hi

theorem Bcomponent_labelled_cycle {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (mirror : Bool) (r : Fin d) (s : Fin (L*24)) :
    physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) true
      (Bcomponent m j hm hd hL hsize u mirror (r,s))
      (letter24 mirror (fmod 24 s.val (by decide)))=
      Bcomponent m j hm hd hL hsize u mirror
        (r,intTranslate (L*24) (Nat.mul_pos hL (by decide)) 1 s) := by
  have hnext : intTranslate (L*24) (Nat.mul_pos hL (by decide)) 1 s=
      fmod (L*24) (s.val+1) (Nat.mul_pos hL (by decide)) := by
    rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
    rfl
  rw [hnext]
  unfold Bcomponent
  rw [decode_successor hL (by decide : 0<24) s]
  change physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) true
    (Brow m j hm mirror
      (Fin.cast hsize.symm (componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)),
        (decode (by decide : 0<24) s).2))
    (letter24 mirror (decode (by decide : 0<24) s).2)=
    Brow m j hm mirror
      (Fin.cast hsize.symm (componentOrbit hd hL u
        (r,(gridNext hL (by decide : 0<24) (decode (by decide : 0<24) s)).1)),
        (gridNext hL (by decide : 0<24) (decode (by decide : 0<24) s)).2)
  have hh := Brow_successor m j hm mirror
    (Fin.cast hsize.symm (componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)))
    (decode (by decide : 0<24) s).2
  rw [hh]
  unfold gridNext
  split
  next hi =>
    apply congrArg (Brow m j hm mirror)
    apply Prod.ext
    . rfl
    . apply Fin.ext
      exact Nat.mod_eq_of_lt hi
  next hi =>
    have hh : (decode (by decide : 0<24) s).2.val+1=24 := by
      have := (decode (by decide : 0<24) s).2.isLt
      omega
    apply congrArg (Brow m j hm mirror)
    apply Prod.ext
    . apply Fin.ext
      change ((componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)).val+(2+3*j))%(2*m)=_
      change ((componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)).val+(2+3*j))%(2*m)=
        (componentOrbit hd hL u (r,fmod L ((decode (by decide : 0<24) s).1.val+1) hL)).val
      rw [hvoltage,hsize]
      exact (congrArg Fin.val (componentOrbit_successor hd hL u r (decode (by decide : 0<24) s).1)).symm
    . apply Fin.ext
      change ((decode (by decide : 0<24) s).2.val+1)%24=0
      rw [hh]


theorem Bcomponent_contains_iff {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) (r : Fin d)
    (owner : Fin (2*m)) (i : Fin 24) :
    (exists s,Bcomponent m j hm hd hL hsize u mirror (r,s)=
      Brow m j hm mirror (owner,i)) <-> owner.val%d=r.val := by
  constructor
  . rintro ⟨s,hs⟩
    have hh := Brow_injective m j hm mirror _ _ hs
    have hv := congrArg (fun z : Prod (Fin (2*m)) (Fin 24) => z.1.val%d) hh
    change (componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)).val%d=owner.val%d at hv
    rw [componentOrbit_residue] at hv
    exact hv.symm
  . intro hres
    obtain ⟨t,ht⟩ := (componentOrbit_component_iff hd hL hc r (Fin.cast hsize owner)).mpr hres
    refine ⟨flatten (t,i),?_⟩
    unfold Bcomponent
    rw [decode_flatten]
    have he : Fin.cast hsize.symm (componentOrbit hd hL u (r,t))=owner := by
      apply Fin.ext
      exact congrArg (fun z : Fin (d*L) => z.val) ht
    rw [he]

#print axioms Bcomponent_injective
#print axioms Bcomponent_surjective
#print axioms Bcomponent_labelled_cycle
#print axioms Bcomponent_contains_iff
end GillibertFairTraversal.QuaternionBRowChart
