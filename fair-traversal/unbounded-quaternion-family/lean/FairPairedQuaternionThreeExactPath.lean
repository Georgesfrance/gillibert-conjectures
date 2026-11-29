import FairPairedQuaternionThreeLabels
import FairPairedQuaternionThreeWordIndex
import FairPairedQuaternionFamilyCore

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
open PairedPrimeRouting CyclicLift MatchingWord

theorem shifted_zero (n : Nat) (hn : 0<n) (a : Fin n) :
    intTranslate n hn (a.val:Int) ⟨0,hn⟩=a := by
  rw [intTranslate_nat]
  exact Fin.ext (by change (0+a.val)%n=a.val; simp only [Nat.zero_add,Nat.mod_eq_of_lt a.isLt])

theorem physical_three_exact_path (L j : Nat) (odd : L%2=1) (hj : j%2=0) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i r,p i=p r → i=r) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),∃ c : Fin 3,
        (pathWord L (phase j))[i.val]?=some c.val ∧
        physicalStep (2*(3*L)) j (by omega) true (p i) c=p ⟨i.val+1,hi⟩) ∧
      profile (pathWord L (phase j))=[45*L,45*L-1,54*L] ∧
      (pathWord L (phase j)).length=3*(L*48)-1 := by
  have hL : 0<L := by omega
  obtain ⟨p,hinj,honto,hadj,hfirst,hlast,a,hrep⟩ := physical_three_route L j odd hj
  have hport (r : Fin 3) : (a r).val%48=(entryIndex (phase j) r).val := by
    apply selected_port L j odd hj r (a r)
    have h := hfirst r
    rw [hrep] at h
    simpa only [splicePort,shifted_zero] using h
  refine ⟨p,hinj,honto,?_,path_profile L hL (phase j),path_length L hL (phase j)⟩
  intro i hi
  let x := decode (by omega : 0<L*48) i
  have hf : flatten x=i := flatten_decode (by omega) i
  have hv : x.1.val*(L*48)+x.2.val=i.val := congrArg Fin.val hf
  by_cases ht : x.2.val+1<L*48
  · let c := cycleLetter (phase j) x.1 (fmod 48 (x.2.val+(entryIndex (phase j) x.1).val) (by decide))
    refine ⟨c,?_,?_⟩
    · rw [←hv]
      exact path_word_get_row L (phase j) hL x.1 x.2.val ht
    · have hn : flatten (x.1,(⟨x.2.val+1,ht⟩ : Fin (L*48)))=(⟨i.val+1,hi⟩ : Fin (3*(L*48))) :=
        Fin.ext (by change x.1.val*(L*48)+(x.2.val+1)=i.val+1; omega)
      have ha : PhysicalAdj (2*(3*L)) j (by omega) true (p (flatten x))
          (p (flatten (x.1,(⟨x.2.val+1,ht⟩ : Fin (L*48))))) := by
        simpa only [hf,hn] using hadj i hi
      rw [hrep,hrep] at ha
      have hh := row_label L j odd hj x.1 (a x.1) (hport x.1) x.2 ht ha
      have hrow : physicalStep (2*(3*L)) j (by omega) true (p (flatten x)) c=
          p (flatten (x.1,(⟨x.2.val+1,ht⟩ : Fin (L*48)))) := by
        rw [hrep,hrep]
        exact hh
      rw [hf,hn] at hrow
      exact hrow
  · have hl : x.2.val=L*48-1 := by have := x.2.isLt; omega
    have hr : x.1.val+1<3 := by
      apply Classical.byContradiction
      intro hn
      have hh : x.1.val+1=3 := by have := x.1.isLt; omega
      have hp : 3*(L*48)=x.1.val*(L*48)+L*48 :=
        (congrArg (fun n => n*(L*48)) hh.symm).trans (Nat.succ_mul _ _)
      omega
    refine ⟨bridge (phase j) x.1,?_,?_⟩
    · rw [←hv,hl]
      exact path_word_get_bridge L (phase j) hL x.1 hr
    · have he : x.2=(⟨L*48-1,by omega⟩ : Fin (L*48)) := Fin.ext hl
      have hn : flatten ((⟨x.1.val+1,hr⟩ : Fin 3),(⟨0,by omega⟩ : Fin (L*48)))=
          (⟨i.val+1,hi⟩ : Fin (3*(L*48))) := by
        apply Fin.ext
        change (x.1.val+1)*(L*48)+0=i.val+1
        rw [Nat.add_mul,Nat.one_mul]
        omega
      apply recover_six_label L j odd hj _ _ _ (hadj i hi)
      have hx := hlast x.1
      have hy := hfirst (⟨x.1.val+1,hr⟩ : Fin 3)
      rw [←he,hf] at hx
      rw [hn] at hy
      rw [hx,hy]
      exact quotient_joins (phase j) x.1 hr

theorem middle_seed_multiple (L j : Nat) (odd : L%2=1) (hj : j%2=0) :
    ∃ w : List (Fin 3),QuaternionPrimitive.SeedProfile (3*L) j (by omega) w
      (15*(3*L)) (15*(3*L)-1) (18*(3*L)) := by
  obtain ⟨p,hi,hs,step,hp,hl⟩ := physical_three_exact_path L j odd hj
  let raw := pathWord L (phase j)
  let w := raw.map (Fin.ofNat 3)
  change raw.length=3*(L*48)-1 at hl
  have length_eq : w.length=raw.length := List.length_map _
  have len : w.length+1=3*(L*48) := by omega
  have colour (i : Nat) (h : i<w.length) : ∃ c : Fin 3,raw[i]?=some c.val ∧
      physicalStep (2*(3*L)) j (by omega) true (p ⟨i,by omega⟩) c=p ⟨i+1,by omega⟩ := by
    have bound : i+1<3*(L*48) := by omega
    exact step (⟨i,by omega⟩ : Fin (3*(L*48))) bound
  have valAt (i : Nat) (h : i<w.length) : (w[i]).val=raw[i]'(by simpa only [w,List.length_map] using h) := by
    obtain ⟨c,hc,_⟩ := colour i h
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at hc
    simp only [w,List.getElem_map]
    change (Fin.ofNat 3 (raw[i]'(by omega))).val=_
    rw [hc]
    exact Nat.mod_eq_of_lt c.isLt
  have vals : w.map Fin.val=raw := by
    apply List.ext_getElem
    · simp [w]
    · intro i h₁ _
      rw [List.getElem_map]
      exact valAt i (by simpa only [List.length_map] using h₁)
  refine ⟨w,⟨p ⟨0,by omega⟩,indexed_seed_replay (by omega) _ w len p hi hs ?_⟩,?_⟩
  · intro i h
    obtain ⟨c,hc,he⟩ := colour i h
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at hc
    have eqn : w[i]=c := Fin.ext ((valAt i h).trans hc)
    rw [eqn]
    exact he
  · change profile raw=_ at hp
    rw [←vals] at hp
    simp only [profile,List.cons.injEq,and_true] at hp
    have c0 := (PairedPrimitive.value_count w 0).symm.trans hp.1
    have c1 := (PairedPrimitive.value_count w 1).symm.trans hp.2.1
    have c2 := (PairedPrimitive.value_count w 2).symm.trans hp.2.2
    exact ⟨by omega,by omega,by omega⟩

theorem quaternion_constant_middle_seed (m j : Nat) (odd : m%2=1) (hj : j%2=0) (h3 : 3∣m) :
    ∃ w : List (Fin 3),QuaternionPrimitive.SeedProfile m j (by omega) w (15*m) (15*m-1) (18*m) := by
  obtain ⟨L,rfl⟩ := h3
  exact middle_seed_multiple L j (by omega) hj

#print axioms physical_three_exact_path
#print axioms middle_seed_multiple
#print axioms quaternion_constant_middle_seed
end GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
