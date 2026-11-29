import FairPairedGenericRouteWord
import FairLongArcSplice
import FairPairedCanonicalComponentProjection

namespace GillibertFairTraversal.QuaternionMixedRoute
open QuaternionRoute
open PairedPrimeRouting PairedPhysicalLift CyclicLift MatchingWord
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

private theorem previous_remainder {L b : Nat} (hL : 0<L) (hb : 0<b) (s : Fin (L*b)) :
    fmod b (intTranslate (L*b) (Nat.mul_pos hL hb) (-1) s).val hb=
      intTranslate b hb (-1) (fmod b s.val hb) := by
  let t := intTranslate (L*b) (Nat.mul_pos hL hb) (-1) s
  have hn : intTranslate (L*b) (Nat.mul_pos hL hb) 1 t=s := by
    simp only [t,intTranslate_comp,Int.reduceNeg,Int.add_left_neg,intTranslate_zero]
  have hv := congrArg Fin.val hn
  rw [show (1:Int)=((1:Nat):Int) from rfl,intTranslate_nat] at hv
  change (t.val+1)%(L*b)=s.val at hv
  have hm := congrArg (fun n => n%b) hv
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b L)] at hm
  have hnext : intTranslate b hb 1 (fmod b t.val hb)=fmod b s.val hb := by
    rw [show (1:Int)=((1:Nat):Int) from rfl,intTranslate_nat]
    apply Fin.ext
    change (t.val%b+1)%b=s.val%b
    simpa only [Nat.add_mod,Nat.mod_mod] using hm
  have hh := congrArg (intTranslate b hb (-1)) hnext
  simpa only [intTranslate_comp,Int.add_right_neg,intTranslate_zero] using hh

private theorem shifted_zero (n : Nat) (hn : 0<n) (a : Fin n) :
    intTranslate n hn (a.val:Int) ⟨0,hn⟩=a := by
  rw [intTranslate_nat]
  exact Fin.ext (by change (0+a.val)%n=a.val; simp only [Nat.zero_add,Nat.mod_eq_of_lt a.isLt])

private theorem shifted_remainder (L : Nat) (_hL : 0<L) (a : Nat) (s : Fin (L*48)) :
    fmod 48 (intTranslate (L*48) (by omega) (a:Int) s).val (by decide)=
      fmod 48 (s.val+a) (by decide) := by
  rw [intTranslate_nat]
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 48 L)

/-- The inner transfer theorem. A partition into actual labelled cycles is
converted to one actual Hamilton seed using only a finite quotient route.
There is no path or seed premise. The physical partition is constructed by
the companion canonical-component wrapper. -/
theorem seed_of_labelled_mixed_component_route {d L : Nat} [NeZero d]
    (hd : 0<d) (hL : 0<L) (j : Nat) (mid : Bool)
    (central : (3*(2*(d*L))/2)%(3*(2*d))=(if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (v : Fin d × Fin (L*48) → Physical (2*(d*L)))
    (hinj : ∀ x y,v x=v y → x=y) (honto : ∀ z,∃ x,v x=z)
    (q : Fin d × Fin 48 → Physical (2*d)) (qinj : ∀ x y,q x=q y → x=y)
    (proj : ∀ r s,physicalProject (by omega : 0<2*d) (v (r,s))=q (r,fmod 48 s.val (by decide)))
    (label : Fin d → Fin 48 → Fin 3)
    (cycle : ∀ r s,physicalStep (2*(d*L)) j (Nat.mul_pos (by decide) (Nat.mul_pos hd hL)) true (v (r,s))
      (label r (fmod 48 s.val (by decide)))=v (r,intTranslate (L*48) (by omega) 1 s))
    (start : Fin d → Fin 48) (join : Fin d → Fin 3)
    (chords : ∀ (r : Fin d) (hr : r.val+1<d),
      physicalStep (2*d) (j%(2*d)) (by omega) mid
        (q (r,intTranslate 48 (by decide) (-1) (start r))) (join r)=q (⟨r.val+1,hr⟩,start ⟨r.val+1,hr⟩))
    (baseCount : Fin 3 → Nat)
    (counts : ∀ r a c,(periodic 1 label r a).count c=baseCount c)
    (A B C : Nat)
    (count0 : A+cutSum hd label start d 0=(d*L)*baseCount 0+joinSum join (d-1) 0)
    (count1 : B+cutSum hd label start d 1=(d*L)*baseCount 1+joinSum join (d-1) 1)
    (count2 : C+cutSum hd label start d 2=(d*L)*baseCount 2+joinSum join (d-1) 2) :
    ∃ w : List (Fin 3),QuaternionPrimitive.SeedProfile (d*L) j (Nat.mul_pos hd hL) w A B C := by
  have hm : 0<d*L := Nat.mul_pos hd hL
  have hn : 0<L*48 := Nat.mul_pos hL (by decide)
  have htotal : 0<d*(L*48) := Nat.mul_pos hd hn
  let entry := fun r => q (r,start r)
  let exit := fun r => q (r,intTranslate 48 (by decide) (-1) (start r))
  let inRow := fun r z => ∃ i : Fin 48,q (r,i)=z
  have rows : ∀ r x,inRow r (physicalProject (by omega : 0<2*d) (v x)) ↔ x.1=r := by
    intro r x
    rw [proj]
    constructor
    · rintro ⟨s,h⟩; exact (congrArg Prod.fst (qinj _ _ h)).symm
    · intro h; subst r; exact ⟨_,rfl⟩
  have cover := bounded_physical_cover (q:=2*(d*L)) (q₀:=2*d) ⟨L,by simp only [Nat.mul_assoc]⟩
    (by omega) (by omega) j true mid central
  have route := lift_certified_component_route hd (by omega : 0<L*48) v hinj honto
    (PhysicalAdj (2*(d*L)) j (by omega) true)
    (PhysicalAdj (2*d) (j%(2*d)) (by omega) mid) (physicalProject (by omega : 0<2*d)) inRow rows
    entry exit (fun r => ⟨start r,rfl⟩) ?_
    (fun r s => ⟨_,cycle r s⟩) ?_ (fun r hr => ⟨join r,chords r hr⟩)
    (fun x z h => cover.2.2 x z h)
  · obtain ⟨p,hi,hs,hadj,hfirst,hlast,a,hrep⟩ := route
    have hport (r : Fin d) : (a r).val%48=(start r).val := by
      have h := hfirst r
      rw [hrep] at h
      simp only [splicePort,shifted_zero] at h
      rw [proj] at h
      exact congrArg (fun x : Fin d × Fin 48 => x.2.val) (qinj _ _ h)
    let w := pathWord L label start join
    have hw : w.length=d*(L*48)-1 := by simp [w,pathWord]
    have len : w.length+1=d*(L*48) := by omega
    refine ⟨w,⟨p ⟨0,by omega⟩,indexed_seed_replay (by omega) _ w len p hi hs ?_⟩,?_⟩
    · intro i h
      have hb : i+1<d*(L*48) := by omega
      let I : Fin (d*(L*48)) := ⟨i,by omega⟩
      let x := decode (by omega : 0<L*48) I
      have hf : flatten x=I := flatten_decode (by omega) I
      have hv : x.1.val*(L*48)+x.2.val=i := congrArg Fin.val hf
      have hr : (Fin.ofNat d (i/(L*48)) : Fin d)=x.1 := by
        apply Fin.ext
        change (i/(L*48))%d=x.1.val
        have eqn : i/(L*48)=x.1.val := rfl
        rw [eqn,Nat.mod_eq_of_lt x.1.isLt]
      have ht : i%(L*48)=x.2.val := rfl
      have value : w[i]=atLetter L label start join x.1.val x.2.val := by
        have hbound : i<d*(L*48)-1 := by omega
        change ((List.range (d*(L*48)-1)).map fun k =>
          atLetter L label start join (k/(L*48)) (k%(L*48)))[i]'(by simpa only [List.length_map,List.length_range] using hbound)=_
        rw [List.getElem_map,List.getElem_range,ht]
        unfold atLetter
        rw [hr]
        have rx : (Fin.ofNat d x.1.val : Fin d)=x.1 := Fin.ext (Nat.mod_eq_of_lt x.1.isLt)
        rw [rx]
      by_cases inner : x.2.val+1<L*48
      · have hn : flatten (x.1,(⟨x.2.val+1,inner⟩ : Fin (L*48)))=
            (⟨i+1,hb⟩ : Fin (d*(L*48))) := Fin.ext (by change x.1.val*(L*48)+(x.2.val+1)=i+1; omega)
        rw [value]
        have rx : (Fin.ofNat d x.1.val : Fin d)=x.1 := Fin.ext (Nat.mod_eq_of_lt x.1.isLt)
        simp only [atLetter,if_pos inner,rx]
        have ix : fmod 48 (intTranslate (L*48) (by omega) ((a x.1).val:Int) x.2).val (by decide)=
            fmod 48 (x.2.val+(start x.1).val) (by decide) := by
          rw [shifted_remainder L hL]
          apply Fin.ext
          change (x.2.val+(a x.1).val)%48=(x.2.val+(start x.1).val)%48
          have ha := hport x.1
          omega
        have step := cycle x.1 (intTranslate (L*48) (by omega) ((a x.1).val:Int) x.2)
        rw [ix] at step
        have nx : intTranslate (L*48) (by omega) 1 x.2=⟨x.2.val+1,inner⟩ := by
          rw [show (1:Int)=((1:Nat):Int) from rfl,intTranslate_nat]
          exact Fin.ext (Nat.mod_eq_of_lt inner)
        have rowstep : physicalStep (2*(d*L)) j (by omega) true (p (flatten x))
            (label x.1 (fmod 48 (x.2.val+(start x.1).val) (by decide)))=
              p (flatten (x.1,(⟨x.2.val+1,inner⟩ : Fin (L*48)))) := by
          rw [hrep,hrep]
          change physicalStep (2*(d*L)) j (by omega) true
            (v (x.1,intTranslate (L*48) (by omega) ((a x.1).val:Int) x.2))
            (label x.1 (fmod 48 (x.2.val+(start x.1).val) (by decide)))=
              v (x.1,intTranslate (L*48) (by omega) ((a x.1).val:Int) ⟨x.2.val+1,inner⟩)
          rw [←nx]
          simpa only [intTranslate_comp,Int.add_comm] using step
        simpa only [hf,hn,I] using rowstep
      · have htlast : x.2.val=L*48-1 := by have := x.2.isLt; omega
        have nextrow : x.1.val+1<d := by
          apply Classical.byContradiction
          intro no
          have e : x.1.val+1=d := by have := x.1.isLt; omega
          have ep : d*(L*48)=x.1.val*(L*48)+L*48 :=
            (congrArg (fun n => n*(L*48)) e.symm).trans (Nat.succ_mul _ _)
          omega
        have hn : flatten ((⟨x.1.val+1,nextrow⟩ : Fin d),(⟨0,by omega⟩ : Fin (L*48)))=
            (⟨i+1,hb⟩ : Fin (d*(L*48))) := by
          apply Fin.ext
          change (x.1.val+1)*(L*48)+0=i+1
          rw [Nat.add_mul,Nat.one_mul]
          omega
        have hx : x.2=(⟨L*48-1,by omega⟩ : Fin (L*48)) := Fin.ext htlast
        have first := hfirst (⟨x.1.val+1,nextrow⟩ : Fin d)
        have last := hlast x.1
        rw [hn] at first
        rw [←hx,hf] at last
        obtain ⟨c,hc⟩ := hadj I hb
        have commute := cover.2.1 (p I) c
        rw [hc] at commute
        have ch : physicalStep (2*d) (j%(2*d)) (by omega) mid
            (physicalProject (by omega) (p I)) (join x.1)=
              physicalProject (by omega) (p ⟨i+1,hb⟩) := by
          rw [last,first]
          exact chords x.1 nextrow
        have same := physical_step_colour_injective d (j%(2*d)) hd mid
          (physicalProject (by omega) (p I)) (join x.1) c
          (ch.trans commute)
        have rx : (Fin.ofNat d x.1.val : Fin d)=x.1 := Fin.ext (Nat.mod_eq_of_lt x.1.isLt)
        rw [value]
        simp only [atLetter,if_neg inner,rx]
        simpa only [I,same] using hc
    · have h0 := path_count hd L hL label start join baseCount counts 0
      have h1 := path_count hd L hL label start join baseCount counts 1
      have h2 := path_count hd L hL label start join baseCount counts 2
      change (pathWord L label start join).count 0=A ∧ (pathWord L label start join).count 1=B ∧
        (pathWord L label start join).count 2=C
      exact ⟨by omega,by omega,by omega⟩
  · refine ⟨⟨(start ⟨0,hd⟩).val,by have := (start ⟨0,hd⟩).isLt; omega⟩,?_⟩
    rw [proj]
    exact congrArg (fun s => q (⟨0,hd⟩,s)) (Fin.ext (Nat.mod_eq_of_lt (start ⟨0,hd⟩).isLt))
  · intro r s h
    rw [proj] at h ⊢
    rw [previous_remainder hL (by decide)]
    have e : fmod 48 s.val (by decide)=start r := congrArg Prod.snd (qinj _ _ h)
    rw [e]

#print axioms seed_of_labelled_mixed_component_route
end GillibertFairTraversal.QuaternionMixedRoute
