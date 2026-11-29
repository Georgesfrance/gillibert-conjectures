import FairPairedQuaternionEvenPhaseRoute
import FairPeriodicBlockWord
import FairPairedQuaternionFamilyCore

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionEvenPhaseRoute
open PairedPrimeRouting CyclicLift PairedBackwardArc MatchingWord
open QuaternionZeroSplice (orient orient_injective orient_surjective orient_remainder)

theorem translated_remainder (L : Nat) (hL : 0<L) (a : Nat) (t : Fin (L*48)) :
    fmod 48 (intTranslate (L*48) (by omega) (a : Int) t).val (by decide)=
      fmod 48 (t.val+a) (by decide) := by
  rw [intTranslate_nat]
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 48 L)

theorem small_injective {d : Nat} (hd : 0<d) (phase : Nat) (mid : Bool) (w : String)
    (base : Fin 48 → Physical 2) (baseInj : ∀ i k,base i=base k → i=k)
    (row : Fin d → Fin d) (rowInj : ∀ i k,row i=row k → i=k) (back : Fin d → Bool) :
    ∀ x y,small hd phase mid w base row back x=small hd phase mid w base row back y → x=y := by
  intro x y h
  have hh := quotientComponentChart_injective hd (by decide : 0<48) phase mid base (letter48 w) baseInj _ _ h
  have hr := congrArg (fun z : Fin d × Fin 48 => z.1) hh
  have hs := congrArg (fun z : Fin d × Fin 48 => z.2) hh
  have he : x.1=y.1 := rowInj _ _ hr
  change orient (by decide) (back x.1) x.2=orient (by decide) (back y.1) y.2 at hs
  rw [he] at hs
  exact Prod.ext he (orient_injective (by decide) _ _ _ hs)

theorem vertex_project_two {d L : Nat} (hd : 0<d) (hL : 0<L) (u j : Nat) (w : String)
    (base : Fin 48 → Physical 2) (row : Fin d → Fin d) (back : Fin d → Bool)
    (r : Fin d) (s : Fin (L*48)) :
    physicalProject (by decide : 0<2) (vertex hd hL u j w base row back (r,s))=
      base (orient (by decide) (back r) (fmod 48 s.val (by decide))) := by
  dsimp only [vertex,canonicalPhysicalComponent,realize,componentVertex,componentChart]
  rw [((physical_fibre_coordinates (d*L)).2 _ _).1]
  change base (fmod 48 (orient (by omega) (back r) s).val (by decide))=_
  rw [orient_remainder L hL (back r) s]

theorem phase_cyclic_label {d L : Nat} (hd : 0<d) (hL : 0<L) (u j : Nat) (w : String)
    (base : Fin 48 → Physical 2) (row : Fin d → Fin d) (back : Fin d → Bool)
    (heven : j%2=0) (central : (3*(2*(d*L))/2)%6=0) (label : Fin d → Fin 48 → Fin 3)
    (baseLabel : ∀ r i,physicalStep 2 0 (by decide) false
      (base (orient (by decide) (back r) i)) (label r i)=
      base (orient (by decide) (back r) (fmod 48 (i.val+1) (by decide))))
    (cycle : ∀ r s,PhysicalAdj (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true
      (vertex hd hL u j w base row back (r,s))
      (vertex hd hL u j w base row back (r,intTranslate (L*48) (by omega) 1 s)))
    (r : Fin d) (s : Fin (L*48)) :
    physicalStep (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true
      (vertex hd hL u j w base row back (r,s)) (label r (fmod 48 s.val (by decide)))=
      vertex hd hL u j w base row back (r,intTranslate (L*48) (by omega) 1 s) := by
  apply recover_physical_label (m:=d*L) (Nat.mul_pos hd hL) j true central _ _ _ (cycle r s)
  rw [vertex_project_two,vertex_project_two,heven]
  rw [show (1 : Int)=((1 : Nat) : Int) from rfl,translated_remainder L hL 1 s]
  have hn : fmod 48 ((fmod 48 s.val (by decide)).val+1) (by decide)=fmod 48 (s.val+1) (by decide) := by
    apply Fin.ext
    exact Nat.mod_add_mod _ _ _
  rw [←hn]
  exact baseLabel r (fmod 48 s.val (by decide))

theorem shifted_zero {b : Nat} (hb : 0<b) (a : Fin b) :
    intTranslate b hb (a.val : Int) ⟨0,hb⟩=a := by
  rw [intTranslate_nat]
  apply Fin.ext
  change (0+a.val)%b=a.val
  simp only [Nat.zero_add,Nat.mod_eq_of_lt a.isLt]

theorem actual_even_phase_component_hamilton_word {d L u : Nat} (hd : 0<d) (hL : 0<L)
    (phase j : Nat) (heven : j%2=0) (hphase : j%(2*d)=phase)
    (w : String) (base : Fin 48 → Physical 2) (baseInj : ∀ i k,base i=base k → i=k)
    (mid : Bool) (row : Fin d → Fin d) (rowInj : ∀ i k,row i=row k → i=k)
    (back : Fin d → Bool) (port : Fin d → Fin 48) (cut join : Fin d → Fin 3)
    (centralBase : (3*(2*(d*L))/2)%6=0)
    (centralSmall : (3*(2*(d*L))/2)%(3*(2*d))=(if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (label : Fin d → Fin 48 → Fin 3)
    (baseLabel : ∀ r i,physicalStep 2 0 (by decide) false (base (orient (by decide) (back r) i)) (label r i)=
      base (orient (by decide) (back r) (fmod 48 (i.val+1) (by decide))))
    (joinRule : ∀ (r : Fin d) (hr : r.val+1<d),physicalStep (2*d) phase (by omega) mid
      (physicalStep (2*d) phase (by omega) mid (small hd phase mid w base row back (r,port r)) (cut r)) (join r)=
      small hd phase mid w base row back (⟨r.val+1,hr⟩,port ⟨r.val+1,hr⟩))
    (proj : ∀ r s,physicalProject (by omega : 0<2*d) (vertex hd hL u j w base row back (r,s))=
      small hd phase mid w base row back (r,fmod 48 s.val (by decide)))
    (cycle : ∀ r s,PhysicalAdj (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true
      (vertex hd hL u j w base row back (r,s))
      (vertex hd hL u j w base row back (r,intTranslate (L*48) (by omega) 1 s)))
    (route : ∃ p : Fin (d*(L*48)) → Physical (2*(d*L)),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (d*(L*48))) (hi : i.val+1<d*(L*48)),
        PhysicalAdj (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true (p i) (p ⟨i.val+1,hi⟩)) ∧
      (∀ r,physicalProject (by omega : 0<2*d) (p (flatten (r,⟨0,by omega⟩)))=small hd phase mid w base row back (r,port r)) ∧
      (∀ r,physicalProject (by omega : 0<2*d) (p (flatten (r,⟨L*48-1,by omega⟩)))=
        physicalStep (2*d) phase (by omega) mid (small hd phase mid w base row back (r,port r)) (cut r)) ∧
      (∃ a : Fin d → Fin (L*48),∀ x,p (flatten x)=
        vertex hd hL u j w base row back (splicePort (by omega) (fun r => (a r).val) x))) :
    ∃ s : Physical (2*(d*L)),
      ((PeriodicBlockWord.word hd label port join L).scanl
        (physicalStep (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true) s).Nodup ∧
      ∀ x,x ∈ (PeriodicBlockWord.word hd label port join L).scanl
        (physicalStep (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true) s := by
  obtain ⟨p,pi,ps,pa,first,last,a,rep⟩ := route
  let v := vertex hd hL u j w base row back
  have portMod (r : Fin d) : (a r).val%48=(port r).val := by
    have hh := first r
    rw [rep] at hh
    simp only [splicePort,shifted_zero] at hh
    rw [proj] at hh
    exact congrArg (fun z : Fin d × Fin 48 => z.2.val)
      (small_injective hd phase mid w base baseInj row rowInj back _ _ hh)
  have rowStep (r : Fin d) (t : Fin (L*48)) (ht : t.val+1<L*48) :
      physicalStep (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true (p (flatten (r,t)))
        (label r (fmod 48 (t.val+(port r).val) (by decide)))=p (flatten (r,⟨t.val+1,ht⟩)) := by
    rw [rep,rep]
    have hh := phase_cyclic_label hd hL u j w base row back heven centralBase label baseLabel cycle r
      (intTranslate (L*48) (by omega) ((a r).val : Int) t)
    have hc : fmod 48 (intTranslate (L*48) (by omega) ((a r).val : Int) t).val (by decide)=
        fmod 48 (t.val+(port r).val) (by decide) := by
      rw [translated_remainder L hL]
      apply Fin.ext
      have hp := portMod r
      change (t.val+(a r).val)%48=(t.val+(port r).val)%48
      omega
    have hn : (⟨t.val+1,ht⟩ : Fin (L*48))=intTranslate (L*48) (by omega) 1 t := by
      rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
      exact Fin.ext (Nat.mod_eq_of_lt ht).symm
    rw [hc] at hh
    change physicalStep (2*(d*L)) j _ true (v (r,intTranslate (L*48) _ ((a r).val : Int) t))
      (label r (fmod 48 (t.val+(port r).val) (by decide)))=
      v (r,intTranslate (L*48) _ ((a r).val : Int) ⟨t.val+1,ht⟩)
    rw [hn,intTranslate_comp]
    simpa only [intTranslate_comp,Int.add_comm] using hh
  have cover := bounded_physical_cover (q:=2*(d*L)) (q₀:=2*d) ⟨L,(Nat.mul_assoc 2 d L).symm⟩
    (by have := Nat.mul_pos hd hL; omega) (by omega) j true mid centralSmall
  rw [hphase] at cover
  have bridge (r : Fin d) (hr : r.val+1<d) :
      physicalStep (2*(d*L)) j (by have := Nat.mul_pos hd hL; omega) true
        (p (flatten (r,⟨L*48-1,by omega⟩))) (join r)=p (flatten (⟨r.val+1,hr⟩,⟨0,by omega⟩)) := by
    have hi : (flatten (r,(⟨L*48-1,by omega⟩ : Fin (L*48)))).val+1<d*(L*48) := by
      have hh := Nat.mul_lt_mul_of_pos_right hr (show 0<L*48 by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      change r.val*(L*48)+(L*48-1)+1<d*(L*48)
      omega
    have hn : (⟨(flatten (r,(⟨L*48-1,by omega⟩ : Fin (L*48)))).val+1,hi⟩ : Fin (d*(L*48)))=
        flatten ((⟨r.val+1,hr⟩ : Fin d),(⟨0,by omega⟩ : Fin (L*48))) := by
      apply Fin.ext
      change r.val*(L*48)+(L*48-1)+1=(r.val+1)*(L*48)+0
      rw [Nat.add_mul,Nat.one_mul]
      omega
    obtain ⟨c,hc⟩ := hn ▸ pa _ hi
    have commute := (cover.2.1 (p (flatten (r,⟨L*48-1,by omega⟩))) c).symm
    rw [hc,last,first] at commute
    have eqc := physical_step_colour_injective d phase hd mid _ c (join r) (commute.trans (joinRule r hr).symm)
    exact eqc ▸ hc
  let letters := PeriodicBlockWord.word hd label port join L
  have len : letters.length+1=d*(L*48) := by
    rw [PeriodicBlockWord.word_length hd label port join L hL]
    have := Nat.mul_pos hd (show 0<L*48 by omega)
    omega
  refine ⟨p ⟨0,Nat.mul_pos hd (by omega)⟩,indexed_seed_replay (Nat.mul_pos hd (by omega)) _ letters len p pi ps ?_⟩
  intro i hi
  let x := decode (by omega : 0<L*48) (⟨i,by omega⟩ : Fin (d*(L*48)))
  have hf : flatten x=(⟨i,by omega⟩ : Fin (d*(L*48))) := flatten_decode (by omega) _
  have hv : x.1.val*(L*48)+x.2.val=i := congrArg Fin.val hf
  by_cases ht : x.2.val+1<L*48
  · have hw := PeriodicBlockWord.word_get_row hd label port join L hL x.1 x.2.val ht
    rw [hv,List.getElem?_eq_getElem (show i<letters.length from hi),Option.some.injEq] at hw
    rw [hw]
    have hn : flatten (x.1,(⟨x.2.val+1,ht⟩ : Fin (L*48)))=(⟨i+1,by omega⟩ : Fin (d*(L*48))) := by
      apply Fin.ext
      change x.1.val*(L*48)+(x.2.val+1)=i+1
      omega
    have hh := rowStep x.1 x.2 ht
    rw [hf,hn] at hh
    exact hh
  · have hl : x.2.val=L*48-1 := by have := x.2.isLt; omega
    have hr : x.1.val+1<d := by
      apply Classical.byContradiction
      intro hn
      have hh : x.1.val+1=d := by have := x.1.isLt; omega
      have hp : d*(L*48)=x.1.val*(L*48)+L*48 :=
        (congrArg (fun n => n*(L*48)) hh.symm).trans (Nat.succ_mul _ _)
      omega
    have hw := PeriodicBlockWord.word_get_bridge hd label port join L hL x.1 hr
    rw [←hl,hv,List.getElem?_eq_getElem hi,Option.some.injEq] at hw
    rw [hw]
    have hs : x.2=(⟨L*48-1,by omega⟩ : Fin (L*48)) := Fin.ext hl
    have hn : flatten ((⟨x.1.val+1,hr⟩ : Fin d),(⟨0,by omega⟩ : Fin (L*48)))=
        (⟨i+1,by omega⟩ : Fin (d*(L*48))) := by
      apply Fin.ext
      change (x.1.val+1)*(L*48)+0=i+1
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have hh := bridge x.1 hr
    rw [←hs,hf,hn] at hh
    exact hh

#print axioms actual_even_phase_component_hamilton_word
end GillibertFairTraversal.PairedPhysicalLift.QuaternionEvenPhaseRoute
