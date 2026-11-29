import FairPairedEThreeComponentProfiles
import FairPairedEThreeComponentWordIndex

namespace GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
open PairedPrimeRouting CyclicLift

/-- Every letter counted in `pathWord` is the colour of the corresponding
actual consecutive edge of this Hamilton path. -/
theorem physical_E_three_component_exact_path (L k : Nat) (hL : 0<L) (hc : Nat.Coprime L (1+16*k)) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i j,p i=p j → i=j) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),∃ c : Fin 3,
        (pathWord L)[i.val]?=some c.val ∧
        physicalStep (2*(3*L)) (6*k) (by omega) false (p i) c=p ⟨i.val+1,hi⟩) ∧
      profile (pathWord L)=[42*L-1,54*L-2,48*L+2] ∧
      (pathWord L).length=3*(L*48)-1 := by
  obtain ⟨p,hinj,honto,_,hrow,hbridge,hprof,hlen⟩ := physical_E_three_coloured_blocks L k hL hc
  refine ⟨p,hinj,honto,?_,hprof,hlen⟩
  intro i hi
  let x := decode (by omega : 0<L*48) i
  have hf : flatten x=i := flatten_decode (by omega) i
  have hv : x.1.val*(L*48)+x.2.val=i.val := congrArg Fin.val hf
  by_cases ht : x.2.val+1<L*48
  · let c := rowLetter x.1 (fmod 48 (x.2.val+(port x.1).val) (by decide))
    refine ⟨c,?_,?_⟩
    · rw [←hv]
      exact path_word_get_row L hL x.1 x.2.val ht
    · have hn : flatten (x.1,(⟨x.2.val+1,ht⟩ : Fin (L*48)))=
          (⟨i.val+1,hi⟩ : Fin (3*(L*48))) := by
        apply Fin.ext
        change x.1.val*(L*48)+(x.2.val+1)=i.val+1
        omega
      have hh := hrow x.1 x.2 ht
      rw [hf,hn] at hh
      exact hh
  · have hl : x.2.val=L*48-1 := by have := x.2.isLt; omega
    have hr : x.1.val+1<3 := by
      apply Classical.byContradiction
      intro hn
      have hh : x.1.val+1=3 := by have := x.1.isLt; omega
      have hp : 3*(L*48)=x.1.val*(L*48)+L*48 :=
        (congrArg (fun n => n*(L*48)) hh.symm).trans (Nat.succ_mul _ _)
      omega
    refine ⟨2,?_,?_⟩
    · rw [←hv,hl]
      exact path_word_get_bridge L hL x.1 hr
    · have hs : x.2=(⟨L*48-1,by omega⟩ : Fin (L*48)) := Fin.ext hl
      have hn : flatten ((⟨x.1.val+1,hr⟩ : Fin 3),(⟨0,by omega⟩ : Fin (L*48)))=
          (⟨i.val+1,hi⟩ : Fin (3*(L*48))) := by
        apply Fin.ext
        change (x.1.val+1)*(L*48)+0=i.val+1
        rw [Nat.add_mul,Nat.one_mul]
        omega
      have hh := hbridge x.1 hr
      rw [←hs,hf,hn] at hh
      exact hh

theorem physical_E_three_component_exact_path_of_mod (L j : Nat) (hL : 0<L)
    (hj : j%6=0) (hc : Nat.Coprime L (1+8*(j/3))) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),∃ c : Fin 3,
        (pathWord L)[i.val]?=some c.val ∧
        physicalStep (2*(3*L)) j (by omega) false (p i) c=p ⟨i.val+1,hi⟩) ∧
      profile (pathWord L)=[42*L-1,54*L-2,48*L+2] ∧
      (pathWord L).length=3*(L*48)-1 := by
  have he : j=6*(j/6) := by omega
  have hv : 1+8*(j/3)=1+16*(j/6) := by omega
  rw [hv] at hc
  simpa only [←he] using physical_E_three_component_exact_path L (j/6) hL hc

#print axioms physical_E_three_component_exact_path
#print axioms physical_E_three_component_exact_path_of_mod
end GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
