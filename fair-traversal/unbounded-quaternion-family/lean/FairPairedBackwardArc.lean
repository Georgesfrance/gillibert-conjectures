import FairLongArcSplice
import FairPairedPhysicalProjection

namespace GillibertFairTraversal.PairedBackwardArc
open CyclicLift PairedPrimeRouting

def backIndex {b : Nat} (hb : 0<b) (a t : Fin b) : Fin b :=
  intTranslate b hb ((a.val+1 : Nat) : Int) t.rev

theorem backIndex_injective {b : Nat} (hb : 0<b) (a : Fin b) :
    ∀ t s,backIndex hb a t=backIndex hb a s → t=s := by
  intro t s h
  exact Fin.rev_inj.mp (intTranslate_injective b hb _ _ _ h)

theorem backIndex_surjective {b : Nat} (hb : 0<b) (a : Fin b) :
    ∀ s,∃ t,backIndex hb a t=s := by
  intro s
  obtain ⟨t,ht⟩ := intTranslate_surjective b hb ((a.val+1 : Nat) : Int) s
  exact ⟨t.rev,by simpa only [backIndex,Fin.rev_rev] using ht⟩

theorem backIndex_first {b : Nat} (hb : 0<b) (a : Fin b) :
    backIndex hb a ⟨0,hb⟩=a := by
  rw [backIndex,intTranslate_nat]
  apply Fin.ext
  change (b-(0+1)+(a.val+1))%b=a.val
  rw [show b-(0+1)+(a.val+1)=b+a.val by omega]
  simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt a.isLt]

theorem backIndex_last {b : Nat} (hb : 0<b) (a : Fin b) :
    backIndex hb a ⟨b-1,by omega⟩=intTranslate b hb 1 a := by
  rw [backIndex,intTranslate_nat,show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
  apply Fin.ext
  change (b-(b-1+1)+(a.val+1))%b=(a.val+1)%b
  rw [show b-1+1=b by omega,Nat.sub_self,Nat.zero_add]

theorem rev_cyclic {b : Nat} (hb : 0<b) (t : Fin b) :
    intTranslate b hb 1 (intTranslate b hb 1 t).rev=t.rev := by
  rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat,intTranslate_nat]
  apply Fin.ext
  change (b-((t.val+1)%b+1)+1)%b=b-(t.val+1)
  by_cases h : t.val+1<b
  · rw [Nat.mod_eq_of_lt h]
    have ht := t.isLt
    rw [show b-(t.val+1+1)+1=b-(t.val+1) by omega,Nat.mod_eq_of_lt (by omega)]
  · have ht : t.val+1=b := by have := t.isLt; omega
    rw [ht,Nat.mod_self,Nat.zero_add,Nat.sub_self]
    rw [show b-1+1=b by omega,Nat.mod_self]

theorem backIndex_cyclic {b : Nat} (hb : 0<b) (a t : Fin b) :
    intTranslate b hb 1 (backIndex hb a (intTranslate b hb 1 t))=backIndex hb a t := by
  unfold backIndex
  have commute (s : Fin b) :
      intTranslate b hb 1 (intTranslate b hb ((a.val+1 : Nat) : Int) s)=
      intTranslate b hb ((a.val+1 : Nat) : Int) (intTranslate b hb 1 s) := by
    simp only [intTranslate_comp,Int.add_comm]
  rw [commute,rev_cyclic]

theorem reverse_label {q b : Nat} (hq : 0<q) (hb : 0<b) (j : Nat)
    (v : Fin b → Physical q) (label : Fin b → Fin 3)
    (cycle : ∀ s,physicalStep q j hq false (v s) (label s)=v (intTranslate b hb 1 s))
    (a t : Fin b) :
    physicalStep q j hq false (v (backIndex hb a t))
      (label (backIndex hb a (intTranslate b hb 1 t)))=
      v (backIndex hb a (intTranslate b hb 1 t)) := by
  have hh := cycle (backIndex hb a (intTranslate b hb 1 t))
  rw [backIndex_cyclic] at hh
  have hi := congrArg (fun z => physicalStep q j hq false z
    (label (backIndex hb a (intTranslate b hb 1 t)))) hh
  rw [physical_colours_involutive hq j false (by intro h; cases h)] at hi
  exact hi.symm

#print axioms backIndex_cyclic
#print axioms reverse_label
end GillibertFairTraversal.PairedBackwardArc
