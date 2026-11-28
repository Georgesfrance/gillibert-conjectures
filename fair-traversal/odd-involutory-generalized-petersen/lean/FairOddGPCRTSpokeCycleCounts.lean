import FairOddGPCRTLinearEdges
import FairCutCyclePredicateCount
import FairCyclicVoltageEnumerationCounts

/-! Source under development: actual spoke predicates and finite cycle
counts, then the proved cut-index bijection and actual band walks. These
are auxiliary counts, not assumed profiles for a final Fair theorem. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph
open CyclicVoltage

abbrev spokePredicate {W : Type*} (layer : W → Bool) (e : Sym2 W) : Prop :=
  e.map layer=s(false,true)

theorem spokePredicate_mk_iff {W : Type*} (layer : W → Bool) (x y : W) :
    spokePredicate layer s(x,y) ↔ layer x≠layer y := by
  simp only [spokePredicate,Sym2.map_mk]
  cases hx : layer x <;> cases hy : layer y <;> simp

theorem pairCycle_layer (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (a : ZMod r) (c t : ZMod s) (j : Fin 4) :
    (pairCycleEquiv r s hr hs a c (t,j)).val.1=(pairCode j).1 := by
  rw [pairCycleEquiv_apply]
  fin_cases j <;> rfl

theorem tripleCycle_layer (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (c t : ZMod s) (j : Fin 6) :
    (tripleCycleEquiv r s hr hs c (t,j)).val.1=(tripleCode j).1 := by
  rw [tripleCycleEquiv_apply]
  fin_cases j <;> rfl

theorem pairCycle_layer_change (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (a : ZMod r) (c t : ZMod s) (j : Fin 4) :
    (pairCycleEquiv r s hr hs a c (t,j)).val.1≠
      (pairCycleEquiv r s hr hs a c (cycleNext (by decide) (t,j))).val.1 ↔
        j.val=1 ∨ j.val=3 := by
  fin_cases j <;> simp [cycleNext,pairCycle_layer,pairCode]

theorem tripleCycle_layer_change (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (c t : ZMod s) (j : Fin 6) :
    (tripleCycleEquiv r s hr hs c (t,j)).val.1≠
      (tripleCycleEquiv r s hr hs c (cycleNext (by decide) (t,j))).val.1 ↔
        j.val=1 ∨ j.val=4 := by
  fin_cases j <;> simp [cycleNext,tripleCycle_layer,tripleCode]

theorem phaseIndex_cyclicNext (s d : ℕ) (hs0 : 0 < s) (hd : 2 ≤ d)
    (i : Fin (s*d)) :
    phaseIndex s d hs0 (cyclicNextIndex (Nat.mul_pos hs0 (by omega)) i)=
      cycleNext (by omega) (phaseIndex s d hs0 i) := by
  by_cases hi : i.val+1 < s*d
  · simp only [cyclicNextIndex,dif_pos hi]
    exact phaseIndex_consecutive s d hs0 hd i.val hi
  · have hilast : i=(⟨s*d-1,by have := i.isLt; omega⟩ : Fin (s*d)) := by
      apply Fin.ext
      change i.val=s*d-1
      have := i.isLt
      omega
    simp only [cyclicNextIndex,dif_neg hi]
    rw [hilast]
    exact (phaseIndex_wrap s d hs0 hd).symm

theorem pairFlat_spoke_iff (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) (i : Fin s) (j : Fin 4) :
    spokePredicate (fun v : Band r s (fun x => x=a ∨ x=a+1) => v.val.1)
      (cyclicEnumerationEdge (by omega) (pairCycleOrder r s hr hs0 hs a c)
        (finProdFinEquiv (i,j))) ↔ j.val=1 ∨ j.val=3 := by
  rw [cyclicEnumerationEdge,spokePredicate_mk_iff]
  change (pairCycleEquiv r s hr hs a c (phaseIndex s 4 hs0 (finProdFinEquiv (i,j)))).val.1≠
    (pairCycleEquiv r s hr hs a c (phaseIndex s 4 hs0
      (cyclicNextIndex (by omega) (finProdFinEquiv (i,j))))).val.1 ↔ _
  rw [phaseIndex_cyclicNext s 4 hs0 (by decide),phaseIndex_apply]
  exact pairCycle_layer_change r s hr hs a c (i.val : ZMod s) j

theorem tripleFlat_spoke_iff (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) (i : Fin s) (j : Fin 6) :
    spokePredicate (fun v : Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) => v.val.1)
      (cyclicEnumerationEdge (by omega) (tripleCycleOrder r s hr hs0 hs c)
        (finProdFinEquiv (i,j))) ↔ j.val=1 ∨ j.val=4 := by
  rw [cyclicEnumerationEdge,spokePredicate_mk_iff]
  change (tripleCycleEquiv r s hr hs c (phaseIndex s 6 hs0 (finProdFinEquiv (i,j)))).val.1≠
    (tripleCycleEquiv r s hr hs c (phaseIndex s 6 hs0
      (cyclicNextIndex (by omega) (finProdFinEquiv (i,j))))).val.1 ↔ _
  rw [phaseIndex_cyclicNext s 6 hs0 (by decide),phaseIndex_apply]
  exact tripleCycle_layer_change r s hr hs c (i.val : ZMod s) j

theorem pairCycle_spoke_count (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    (Finset.univ.filter fun i : Fin (s*4) =>
      spokePredicate (fun v : Band r s (fun x => x=a ∨ x=a+1) => v.val.1)
        (cyclicEnumerationEdge (by omega) (pairCycleOrder r s hr hs0 hs a c) i)).card=2*s := by
  classical
  let F : Finset (Fin 4) := Finset.univ.filter fun j => j.val=1 ∨ j.val=3
  have hF : F.card=2 := by
    change (Finset.univ.filter fun j : Fin 4 => j.val=1 ∨ j.val=3).card=2
    decide
  have he : ((Finset.univ : Finset (Fin s)) ×ˢ F).card=
      (Finset.univ.filter fun i : Fin (s*4) =>
        spokePredicate (fun v : Band r s (fun x => x=a ∨ x=a+1) => v.val.1)
          (cyclicEnumerationEdge (by omega) (pairCycleOrder r s hr hs0 hs a c) i)).card := by
    apply Finset.card_equiv finProdFinEquiv
    intro x
    simp only [Finset.mem_product,Finset.mem_univ,true_and,F,Finset.mem_filter]
    exact (pairFlat_spoke_iff r s hr hs0 hs a c x.1 x.2).symm
  rw [← he,Finset.card_product,Finset.card_univ,Fintype.card_fin,hF]
  omega

theorem tripleCycle_spoke_count (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    (Finset.univ.filter fun i : Fin (s*6) =>
      spokePredicate (fun v : Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) => v.val.1)
        (cyclicEnumerationEdge (by omega) (tripleCycleOrder r s hr hs0 hs c) i)).card=2*s := by
  classical
  let F : Finset (Fin 6) := Finset.univ.filter fun j => j.val=1 ∨ j.val=4
  have hF : F.card=2 := by
    change (Finset.univ.filter fun j : Fin 6 => j.val=1 ∨ j.val=4).card=2
    decide
  have he : ((Finset.univ : Finset (Fin s)) ×ˢ F).card=
      (Finset.univ.filter fun i : Fin (s*6) =>
        spokePredicate (fun v : Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) => v.val.1)
          (cyclicEnumerationEdge (by omega) (tripleCycleOrder r s hr hs0 hs c) i)).card := by
    apply Finset.card_equiv finProdFinEquiv
    intro x
    simp only [Finset.mem_product,Finset.mem_univ,true_and,F,Finset.mem_filter]
    exact (tripleFlat_spoke_iff r s hr hs0 hs c x.1 x.2).symm
  rw [← he,Finset.card_product,Finset.card_univ,Fintype.card_fin,hF]
  omega

theorem pairCut_spoke_step_count (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    (Finset.univ.filter fun i : Fin (s*4-1) =>
      spokePredicate (fun v : Band r s (fun x => x=a ∨ x=a+1) => v.val.1)
        (consecutiveEdge (pairCutOrder r s hr hs0 hs a c) i)).card=2*s := by
  classical
  let e := pairCycleOrder r s hr hs0 hs a c
  have h0 : (e ⟨0,by omega⟩).val=(false,(a,c)) := by
    have h := pairCutOrder_first r s hr hs0 hs a c
    have he := cutCycleOrder_first (show 0 < s*4 by omega) e
    change pairCutOrder r s hr hs0 hs a c ⟨0,by omega⟩=e ⟨0,by omega⟩ at he
    rw [he] at h
    exact h
  have h1 : (e ⟨1,by omega⟩).val=(false,(a+1,c+1)) := by
    have h := pairCutOrder_last r s hr hs0 hs a c
    have he := cutCycleOrder_last (show 2 ≤ s*4 by omega) e
    change pairCutOrder r s hr hs0 hs a c ⟨s*4-1,by omega⟩=e ⟨1,by omega⟩ at he
    rw [he] at h
    exact h
  have hc := cutCycleOrder_predicate_count (show 2 ≤ s*4 by omega) e
    (spokePredicate (fun v : Band r s (fun x => x=a ∨ x=a+1) => v.val.1)) (by
      rw [spokePredicate_mk_iff]
      simp [h0,h1])
  exact hc.trans (pairCycle_spoke_count r s hr hs0 hs a c)

theorem tripleCut_spoke_step_count (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    (Finset.univ.filter fun i : Fin (s*6-1) =>
      spokePredicate (fun v : Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) => v.val.1)
        (consecutiveEdge (tripleCutOrder r s hr hs0 hs c) i)).card=2*s := by
  classical
  let e := tripleCycleOrder r s hr hs0 hs c
  have h0 : (e ⟨0,by omega⟩).val=(false,(0,c)) := by
    have h := tripleCutOrder_first r s hr hs0 hs c
    have he := cutCycleOrder_first (show 0 < s*6 by omega) e
    change tripleCutOrder r s hr hs0 hs c ⟨0,by omega⟩=e ⟨0,by omega⟩ at he
    rw [he] at h
    exact h
  have h1 : (e ⟨1,by omega⟩).val=(false,(1,c+1)) := by
    have h := tripleCutOrder_last r s hr hs0 hs c
    have he := cutCycleOrder_last (show 2 ≤ s*6 by omega) e
    change tripleCutOrder r s hr hs0 hs c ⟨s*6-1,by omega⟩=e ⟨1,by omega⟩ at he
    rw [he] at h
    exact h
  have hc := cutCycleOrder_predicate_count (show 2 ≤ s*6 by omega) e
    (spokePredicate (fun v : Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) => v.val.1)) (by
      rw [spokePredicate_mk_iff]
      simp [h0,h1])
  exact hc.trans (tripleCycle_spoke_count r s hr hs0 hs c)

#print axioms pairCycle_spoke_count
#print axioms tripleCycle_spoke_count
#print axioms pairCut_spoke_step_count
#print axioms tripleCut_spoke_step_count
end GillibertFairTraversal.OddGPCRT
