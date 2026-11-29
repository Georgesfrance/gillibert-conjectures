import FairPairedCanonicalComponentProjection
import FairPairedBackwardArc
import FairPairedCThreeComponentPath

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionZeroSplice
open PairedPrimeRouting CyclicLift PairedBackwardArc

def orient {b : Nat} (hb : 0<b) (back : Bool) (s : Fin b) : Fin b :=
  if back then backIndex hb ⟨0,hb⟩ s else s

theorem orient_injective {b : Nat} (hb : 0<b) (back : Bool) :
    ∀ s t,orient hb back s=orient hb back t → s=t := by
  cases back
  · exact fun _ _ h => h
  · exact backIndex_injective hb _

theorem orient_surjective {b : Nat} (hb : 0<b) (back : Bool) :
    ∀ t,∃ s,orient hb back s=t := by
  cases back
  · exact fun t => ⟨t,rfl⟩
  · exact backIndex_surjective hb _

theorem orient_remainder (L : Nat) (hL : 0<L) (back : Bool) (s : Fin (L*48)) :
    fmod 48 (orient (by omega) back s).val (by decide)=
      orient (by decide) back (fmod 48 s.val (by decide)) := by
  cases back
  · rfl
  · rw [orient,if_pos rfl,backIndex,intTranslate_nat,orient,if_pos rfl,backIndex,intTranslate_nat]
    apply Fin.ext
    change ((L*48-(s.val+1)+1)%(L*48))%48=(48-(s.val%48+1)+1)%48
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 48 L)]
    have := s.isLt
    omega

def small {d : Nat} (hd : 0<d) (mid : Bool) (w : String) (base : Fin 48 → Physical 2)
    (row : Fin d → Fin d) (back : Fin d → Bool) (x : Fin d × Fin 48) : Physical (2*d) :=
  quotientComponentChart hd (by decide) 0 mid base (letter48 w) (row x.1,orient (by decide) (back x.1) x.2)

def vertex {d L : Nat} (hd : 0<d) (hL : 0<L) (u : Nat) (w : String) (base : Fin 48 → Physical 2)
    (row : Fin d → Fin d) (back : Fin d → Bool) (x : Fin d × Fin (L*48)) : Physical (2*(d*L)) :=
  canonicalPhysicalComponent hd hL (by decide) u 0 true base (letter48 w)
    (row x.1,orient (by omega) (back x.1) x.2)

theorem actual_zero_component_route {d L u : Nat} (hd : 0<d) (hL : 0<L) (hc : Nat.Coprime L u)
    (w : String) (base : Fin 48 → Physical 2)
    (baseInj : ∀ i k,base i=base k → i=k) (baseOnto : ∀ z,∃ i,base i=z)
    (baseStep : ∀ i,physicalStep 2 0 (by decide) false (base i) (letter48 w i)=
      base (fmod 48 (i.val+1) (by decide)))
    (mid : Bool) (centralBase : (3*(2*(d*L))/2)%6=0)
    (centralSmall : (3*(2*(d*L))/2)%(3*(2*d))=(if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (row : Fin d → Fin d) (rowInj : ∀ i k,row i=row k → i=k) (rowOnto : ∀ r,∃ i,row i=r)
    (back : Fin d → Bool) (port : Fin d → Fin 48) (cut join : Fin d → Fin 3)
    (cutRule : ∀ (r : Fin d) (s : Fin 48),small hd mid w base row back (r,s)=small hd mid w base row back (r,port r) →
      small hd mid w base row back (r,intTranslate 48 (by decide) (-1) s)=
        physicalStep (2*d) 0 (by have := Nat.mul_pos hd hL; omega) mid (small hd mid w base row back (r,port r)) (cut r))
    (joinRule : ∀ (r : Fin d) (hr : r.val+1<d),physicalStep (2*d) 0 (by have := Nat.mul_pos hd hL; omega) mid
      (physicalStep (2*d) 0 (by have := Nat.mul_pos hd hL; omega) mid (small hd mid w base row back (r,port r)) (cut r)) (join r)=
      small hd mid w base row back (⟨r.val+1,hr⟩,port ⟨r.val+1,hr⟩))
    (returnZero : fibre (physicalPrefix (2*(d*L)) 0 (by have := Nat.mul_pos hd hL; omega) true (by decide) (letter48 w)
      (assemble (base 0) ⟨0,Nat.mul_pos hd hL⟩) 48)=fmod (d*L) (d*u) (by have := Nat.mul_pos hd hL; omega)) :
    (∀ r s,physicalProject (by omega : 0<2*d) (vertex hd hL u w base row back (r,s))=
      small hd mid w base row back (r,fmod 48 s.val (by decide))) ∧
    (∀ r s,PhysicalAdj (2*(d*L)) 0 (by have := Nat.mul_pos hd hL; omega) true
      (vertex hd hL u w base row back (r,s))
      (vertex hd hL u w base row back (r,intTranslate (L*48) (by omega) 1 s))) ∧
    ∃ p : Fin (d*(L*48)) → Physical (2*(d*L)),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (d*(L*48))) (hi : i.val+1<d*(L*48)),
        PhysicalAdj (2*(d*L)) 0 (by have := Nat.mul_pos hd hL; omega) true (p i) (p ⟨i.val+1,hi⟩)) ∧
      (∀ r,physicalProject (by have := Nat.mul_pos hd hL; omega : 0<2*d) (p (flatten (r,⟨0,by omega⟩)))=
        small hd mid w base row back (r,port r)) ∧
      (∀ r,physicalProject (by have := Nat.mul_pos hd hL; omega : 0<2*d) (p (flatten (r,⟨L*48-1,by omega⟩)))=
        physicalStep (2*d) 0 (by have := Nat.mul_pos hd hL; omega) mid (small hd mid w base row back (r,port r)) (cut r)) ∧
      (∃ a : Fin d → Fin (L*48),∀ x,p (flatten x)=
        vertex hd hL u w base row back (splicePort (by have := Nat.mul_pos hd hL; omega) (fun r => (a r).val) x)) := by
  have cBase : (if true then 3*(2*(d*L))/2 else 0)%6=(if false then 3 else 0)%6 := centralBase
  have cSmall : (if true then 3*(2*(d*L))/2 else 0)%(3*(2*d))=
      (if mid then 3*(2*d)/2 else 0)%(3*(2*d)) := centralSmall
  obtain ⟨ci,cs,cc,cp,_⟩ := canonical_physical_component_partition hd hL (by decide) hc
    0 true mid false cBase cSmall base (letter48 w) baseInj baseOnto baseStep returnZero
  let v := vertex hd hL u w base row back
  let q := small hd mid w base row back
  have qi : ∀ x y,q x=q y → x=y := by
    intro x y h
    have hh := quotientComponentChart_injective hd (by decide : 0<48) 0 mid base (letter48 w) baseInj _ _ h
    have hr := congrArg (fun z : Fin d × Fin 48 => z.1) hh
    have hs := congrArg (fun z : Fin d × Fin 48 => z.2) hh
    have hrow : x.1=y.1 := rowInj _ _ hr
    change orient (by decide) (back x.1) x.2=orient (by decide) (back y.1) y.2 at hs
    rw [hrow] at hs
    exact Prod.ext hrow (orient_injective (by decide) _ _ _ hs)
  have proj (r : Fin d) (s : Fin (L*48)) : physicalProject (by have := Nat.mul_pos hd hL; omega : 0<2*d) (v (r,s))=
      q (r,fmod 48 s.val (by decide)) := by
    have hh := cp (row r) (orient (by have := Nat.mul_pos hd hL; omega) (back r) s)
    rw [orient_remainder L hL (back r) s] at hh
    exact hh
  have vi : ∀ x y,v x=v y → x=y := by
    intro x y h
    have hh := ci _ _ h
    have hr := congrArg (fun z : Fin d × Fin (L*48) => z.1) hh
    have hs := congrArg (fun z : Fin d × Fin (L*48) => z.2) hh
    have hrow : x.1=y.1 := rowInj _ _ hr
    change orient (by have := Nat.mul_pos hd hL; omega) (back x.1) x.2=orient (by have := Nat.mul_pos hd hL; omega) (back y.1) y.2 at hs
    rw [hrow] at hs
    exact Prod.ext hrow (orient_injective (by have := Nat.mul_pos hd hL; omega) _ _ _ hs)
  have vs : ∀ z,∃ x,v x=z := by
    intro z
    obtain ⟨⟨r,s⟩,hs⟩ := cs z
    obtain ⟨i,hi⟩ := rowOnto r
    obtain ⟨t,ht⟩ := orient_surjective (by have := Nat.mul_pos hd hL; omega : 0<L*48) (back i) s
    exact ⟨(i,t),by simpa only [v,vertex,hi,ht] using hs⟩
  have vc : ∀ r s,PhysicalAdj (2*(d*L)) 0 (by have := Nat.mul_pos hd hL; omega) true (v (r,s))
      (v (r,intTranslate (L*48) (by have := Nat.mul_pos hd hL; omega) 1 s)) := by
    intro r s
    cases hb : back r
    · simpa only [v,vertex,orient,hb,if_false,Bool.false_eq_true] using cc (row r) s
    · obtain ⟨c,hh⟩ := cc (row r) (backIndex (by have := Nat.mul_pos hd hL; omega) ⟨0,by omega⟩ (intTranslate (L*48) (by have := Nat.mul_pos hd hL; omega) 1 s))
      rw [backIndex_cyclic] at hh
      have hi := congrArg (fun z => physicalStep (2*(d*L)) 0 (by have := Nat.mul_pos hd hL; omega) true z c) hh
      rw [physical_colours_involutive (by have := Nat.mul_pos hd hL; omega) 0 true (fun _ => ⟨d*L,rfl⟩)] at hi
      exact ⟨c,by simpa only [v,vertex,orient,hb,if_true] using hi.symm⟩
  let inRow := fun r z => ∃ s : Fin 48,q (r,s)=z
  have rows : ∀ r x,inRow r (physicalProject (by have := Nat.mul_pos hd hL; omega : 0<2*d) (v x)) ↔ x.1=r := by
    intro r x
    rw [proj]
    constructor
    · rintro ⟨s,hs⟩; exact (congrArg Prod.fst (qi _ _ hs)).symm
    · intro h; subst r; exact ⟨_,rfl⟩
  let entry := fun r => q (r,port r)
  let exit := fun r => physicalStep (2*d) 0 (by have := Nat.mul_pos hd hL; omega) mid (entry r) (cut r)
  have cover := bounded_physical_cover (q:=2*(d*L)) (q₀:=2*d) ⟨L,(Nat.mul_assoc 2 d L).symm⟩
    (by have := Nat.mul_pos hd hL; omega) (by have := Nat.mul_pos hd hL; omega) 0 true mid centralSmall
  refine ⟨proj,vc,?_⟩
  apply lift_certified_component_route hd (by have := Nat.mul_pos hd hL; omega : 0<L*48) v vi vs
    (PhysicalAdj (2*(d*L)) 0 (by have := Nat.mul_pos hd hL; omega) true) (PhysicalAdj (2*d) 0 (by have := Nat.mul_pos hd hL; omega) mid)
    (physicalProject (by have := Nat.mul_pos hd hL; omega : 0<2*d)) inRow rows entry exit (fun r => ⟨port r,rfl⟩) ?_ vc ?_ ?_ ?_
  · obtain ⟨x,hx⟩ := cover.1 (entry ⟨0,hd⟩)
    obtain ⟨⟨r,s⟩,hs⟩ := vs x
    have he : inRow ⟨0,hd⟩ (physicalProject (by have := Nat.mul_pos hd hL; omega : 0<2*d) (v (r,s))) :=
      ⟨port ⟨0,hd⟩,by rw [hs,hx]⟩
    have hr := (rows ⟨0,hd⟩ (r,s)).mp he
    change r=⟨0,hd⟩ at hr
    subst r
    exact ⟨s,by rw [hs,hx]⟩
  · intro r s hs
    rw [proj] at hs ⊢
    rw [CThreeComponent.previous_remainder hL (by decide)]
    exact cutRule r _ hs
  · intro r hr
    exact ⟨join r,joinRule r hr⟩
  · intro x z h
    exact cover.2.2 x z h

#print axioms actual_zero_component_route
end GillibertFairTraversal.PairedPhysicalLift.QuaternionZeroSplice
