import FairPairedMixedRouteTransfer
import FairPairedCanonicalRouteTransfer

namespace GillibertFairTraversal.QuaternionMixedRoute
open QuaternionRoute PairedPrimeRouting PairedPhysicalLift CyclicLift PairedBackwardArc
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def mixedQuotient {d : Nat} (hd : 0<d) (mid : Bool) (j : Nat) (base : Fin 48 → Physical 2) (w : String)
    (owner : Fin d → Fin d) (back : Fin d → Bool) (x : Fin d × Fin 48) : Physical (2*d) :=
  quotientComponentChart hd (by decide) j mid base (letter48 w) (owner x.1,orient (back x.1) x.2)

theorem seed_of_split_base_canonical_route {d L : Nat} [NeZero d]
    (hd : 0<d) (hL : 0<L) (mid : Bool)
    (centralB : (3*(2*(d*L))/2)%6=0)
    (centralQ : (3*(2*(d*L))/2)%(3*(2*d))=(if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (u j : Nat) (hc : Nat.Coprime L u)
    (w : String) (base : Fin 48 → Physical 2)
    (hzero : base 0=decode48 0) (hbaseInj : ∀ i k,base i=base k → i=k)
    (hbaseSurj : ∀ z,∃ i,base i=z)
    (hbaseStep : ∀ i,physicalStep 2 (j%2) (by decide) false (base i) (letter48 w i)=base (next48 i))
    (hletters : List.ofFn (fun i => (letter48 w i).val)=digits w)
    (hreturn : (digits w).foldl (step (2*(d*L)) j true) origin=
      (0,(6*(d*u))%(6*(d*L)),false))
    (owner : Fin d → Fin d) (ownerInj : ∀ r s,owner r=owner s → r=s)
    (ownerSurj : ∀ s,∃ r,owner r=s) (back : Fin d → Bool) (port : Fin d → Fin 48)
    (join : Fin d → Fin 3)
    (chords : ∀ (r : Fin d) (hr : r.val+1<d),
      physicalStep (2*d) (j%(2*d)) (by omega) mid
        (mixedQuotient (by omega) mid j base w owner back
          (r,intTranslate 48 (by decide) (-1) (startIndex back port r))) (join r)=
        mixedQuotient (by omega) mid j base w owner back (⟨r.val+1,hr⟩,startIndex back port ⟨r.val+1,hr⟩))
    (baseCount : Fin 3 → Nat)
    (counts : ∀ b a c,(rotatedLabels w b a).count c=baseCount c)
    (A B C : Nat)
    (count0 : A+cutSum (by omega) (orientedLabel w back) (startIndex back port) d 0=
      (d*L)*baseCount 0+joinSum join (d-1) 0)
    (count1 : B+cutSum (by omega) (orientedLabel w back) (startIndex back port) d 1=
      (d*L)*baseCount 1+joinSum join (d-1) 1)
    (count2 : C+cutSum (by omega) (orientedLabel w back) (startIndex back port) d 2=
      (d*L)*baseCount 2+joinSum join (d-1) 2) :
    ∃ word : List (Fin 3),QuaternionPrimitive.SeedProfile (d*L) j
      (Nat.mul_pos (by omega) (by omega)) word A B C := by
  have hm : 0<d*L := Nat.mul_pos hd hL
  have hn : 0<L*48 := by omega
  have hstep : ∀ i,physicalStep 2 (j%2) (by decide) false (base i) (letter48 w i)=
      base (fmod 48 (i.val+1) (by decide)) := fun i => (hbaseStep i).trans (congrArg base (Fin.ext rfl))
  have ret : fibre (physicalPrefix (2*(d*L)) j (by omega) true (by decide : 0<48) (letter48 w)
      (assemble (base 0) ⟨0,hm⟩) 48)=fmod (d*L) (d*u) hm := by
    apply Fin.ext
    change (physicalPrefix (2*(d*L)) j (by omega) true (by decide : 0<48) (letter48 w)
      (assemble (base 0) ⟨0,hm⟩) 48).val.2.1/6=(d*u)%(d*L)
    rw [physicalPrefix_eq_word_fold,hletters,hzero]
    have start : (assemble (decode48 0) (⟨0,hm⟩ : Fin (d*L))).val=origin := rfl
    rw [start,hreturn]
    change (6*(d*u))%(6*(d*L))/6=(d*u)%(d*L)
    rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 (d*u),Nat.mul_div_cancel _ (by decide : 0<6)]
  have forward (r : Fin d) (s : Fin (L*48)) :
      physicalStep (2*(d*L)) j (by omega) true
        (canonicalPhysicalComponent hd hL (by decide) u j true base (letter48 w) (r,s))
        (letter48 w (fmod 48 s.val (by decide)))=
          canonicalPhysicalComponent hd hL (by decide) u j true base (letter48 w)
            (r,intTranslate (L*48) hn 1 s) := by
    apply label_at_cycle_index hm hL j true centralB w base hbaseStep
      (fun t => canonicalPhysicalComponent hd hL (by decide) u j true base (letter48 w) (r,t))
      (fun t => canonicalPhysicalComponent_cycle hd hL (by decide) j true false centralB
        base (letter48 w) hstep ret r t)
      (canonical_projects_two hd hL u j base w r) s
  let v := routeVertex hd hL u j base w owner back
  let q := mixedQuotient hd mid j base w owner back
  have vinj : ∀ x y,v x=v y → x=y := by
    intro x y h
    have hh := canonicalPhysicalComponent_injective hd hL (by decide) hc j true base (letter48 w) hbaseInj _ _ h
    have hr := ownerInj _ _ (congrArg Prod.fst hh)
    obtain ⟨r,s⟩ := x
    obtain ⟨r',s'⟩ := y
    dsimp only at hr
    subst r'
    have eqs := (orient_involutive (back r) s).symm.trans
      ((congrArg (orient (back r)) (congrArg Prod.snd hh)).trans (orient_involutive (back r) s'))
    exact congrArg (fun t : Fin (L*48) => (r,t)) eqs
  have vonto : ∀ z,∃ x,v x=z := by
    intro z
    obtain ⟨⟨r,s⟩,hz⟩ := canonicalPhysicalComponent_surjective hd hL (by decide) hc j true base (letter48 w) hbaseSurj z
    obtain ⟨a,ha⟩ := ownerSurj r
    refine ⟨(a,orient (back a) s),?_⟩
    simpa only [v,routeVertex,ha,orient_involutive] using hz
  have qinj : ∀ x y,q x=q y → x=y := by
    intro x y h
    have hh := quotientComponentChart_injective hd (by decide) j mid base (letter48 w) hbaseInj _ _ h
    have hr := ownerInj _ _ (congrArg Prod.fst hh)
    obtain ⟨r,s⟩ := x
    obtain ⟨r',s'⟩ := y
    dsimp only at hr
    subst r'
    have eqs := (orient_involutive (back r) s).symm.trans
      ((congrArg (orient (back r)) (congrArg Prod.snd hh)).trans (orient_involutive (back r) s'))
    exact congrArg (fun t : Fin 48 => (r,t)) eqs
  have proj (r : Fin d) (s : Fin (L*48)) :
      physicalProject (by omega : 0<2*d) (v (r,s))=q (r,fmod 48 s.val (by decide)) := by
    have h := canonical_component_projects hd hL (by decide) u j true mid false centralB centralQ
      base (letter48 w) hstep (owner r) (orient (back r) s)
    simpa only [v,q,routeVertex,mixedQuotient,orient_remainder L hL] using h
  have labelled (r : Fin d) (s : Fin (L*48)) : physicalStep (2*(d*L)) j (by omega) true
      (v (r,s)) (orientedLabel w back r (fmod 48 s.val (by decide)))=
        v (r,intTranslate (L*48) hn 1 s) := by
    cases b : back r
    · simpa only [v,routeVertex,orientedLabel,b,orient,Bool.false_eq_true,if_false] using forward (owner r) s
    · have h := forward (owner r) (intTranslate (L*48) hn 1 s).rev
      rw [rev_cyclic] at h
      have rem : fmod 48 (intTranslate (L*48) hn 1 s).rev.val (by decide)=
          (next48 (fmod 48 s.val (by decide))).rev := by
        rw [show fmod 48 (intTranslate (L*48) hn 1 s).rev.val (by decide)=
          orient true (fmod 48 (intTranslate (L*48) hn 1 s).val (by decide)) from
          orient_remainder L hL true (intTranslate (L*48) hn 1 s)]
        apply congrArg Fin.rev
        rw [show (1:Int)=((1:Nat):Int) from rfl,intTranslate_nat]
        apply Fin.ext
        change ((s.val+1)%(L*48))%48=(s.val%48+1)%48
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 48 L),Nat.mod_add_mod]
      rw [rem] at h
      have hh := congrArg (fun z => physicalStep (2*(d*L)) j (by omega) true z
        (letter48 w (next48 (fmod 48 s.val (by decide))).rev)) h
      rw [physical_colours_involutive (by omega) j true (fun _ => ⟨d*L,rfl⟩)] at hh
      simpa only [v,routeVertex,orientedLabel,b,orient,if_true] using hh.symm
  apply seed_of_labelled_mixed_component_route hd hL j mid centralQ v vinj vonto q qinj proj
    (orientedLabel w back) labelled (startIndex back port) join chords baseCount _ A B C count0 count1 count2
  intro r a c
  exact counts (back r) a c

#print axioms seed_of_split_base_canonical_route
end GillibertFairTraversal.QuaternionMixedRoute
