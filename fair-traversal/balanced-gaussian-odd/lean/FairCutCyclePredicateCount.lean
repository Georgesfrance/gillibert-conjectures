import FairOddGPCRTCutOrder
import FairCyclicVoltageEnumerationCounts

namespace GillibertFairTraversal.OddGPCRT
open CyclicVoltage

def cyclicNextIndex {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  if hi : i.val+1<N then ⟨i.val+1,hi⟩ else ⟨0,hN⟩

def cyclicEnumerationEdge {W : Type*} {N : ℕ} (hN : 0 < N)
    (e : Fin N ≃ W) (i : Fin N) : Sym2 W :=
  s(e i,e (cyclicNextIndex hN i))

def cutStepToCycle {N : ℕ} (hN : 2 ≤ N) (j : Fin (N-1)) : Fin N :=
  ⟨N-(j.val+1),by have := j.isLt; omega⟩

theorem cutStepToCycle_pos {N : ℕ} (hN : 2 ≤ N) (j : Fin (N-1)) :
    0<(cutStepToCycle hN j).val := by
  have := j.isLt
  dsimp [cutStepToCycle]
  omega

theorem cutStepToCycle_injective {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (cutStepToCycle hN) := by
  intro i j he
  have hh := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  change N-(i.val+1)=N-(j.val+1) at hh
  omega

theorem cut_consecutiveEdge_eq_cyclic {W : Type*} {N : ℕ}
    (hN : 2 ≤ N) (e : Fin N ≃ W) (j : Fin (N-1)) :
    consecutiveEdge (cutCycleOrder (by omega) e) j=
      cyclicEnumerationEdge (by omega) e (cutStepToCycle hN j) := by
  have hj := j.isLt
  have hleft : cutIndex N (by omega) ⟨j.val,by omega⟩=
      cyclicNextIndex (by omega) (cutStepToCycle hN j) := by
    apply Fin.ext
    change (cutIndexFun N (by omega) ⟨j.val,by omega⟩).val=
      (cyclicNextIndex (by omega) (cutStepToCycle hN j)).val
    dsimp only [cutIndexFun,cutStepToCycle,cyclicNextIndex]
    split_ifs <;> (try dsimp) <;> omega
  have hright : cutIndex N (by omega) ⟨j.val+1,by omega⟩=
      cutStepToCycle hN j := by
    apply Fin.ext
    change (cutIndexFun N (by omega) ⟨j.val+1,by omega⟩).val=N-(j.val+1)
    simp [cutIndexFun]
  change s(e (cutIndex N (by omega) ⟨j.val,by omega⟩),
      e (cutIndex N (by omega) ⟨j.val+1,by omega⟩))=
    s(e (cutStepToCycle hN j),e (cyclicNextIndex (by omega) (cutStepToCycle hN j)))
  rw [hleft,hright]
  exact Sym2.eq_swap

theorem cyclicEnumerationEdge_zero {W : Type*} {N : ℕ}
    (hN : 2 ≤ N) (e : Fin N ≃ W) :
    cyclicEnumerationEdge (by omega) e ⟨0,by omega⟩=
      s(e ⟨0,by omega⟩,e ⟨1,by omega⟩) := by
  simp [cyclicEnumerationEdge,cyclicNextIndex,show 1<N by omega]

/-- Reversing a cycle after deleting its first edge preserves the number
of predicate edges whenever that deleted edge does not satisfy P. -/
theorem cutCycleOrder_predicate_count {W : Type*} {N : ℕ}
    (hN : 2 ≤ N) (e : Fin N ≃ W) (P : Sym2 W → Prop) [DecidablePred P]
    (hcut : ¬P (s(e ⟨0,by omega⟩,e ⟨1,by omega⟩))) :
    (Finset.univ.filter fun j : Fin (N-1) =>
      P (consecutiveEdge (cutCycleOrder (by omega) e) j)).card=
    (Finset.univ.filter fun i : Fin N =>
      P (cyclicEnumerationEdge (by omega) e i)).card := by
  classical
  refine Finset.card_bij (fun j _ => cutStepToCycle hN j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    rw [← cut_consecutiveEdge_eq_cyclic hN e j]
    exact hj
  · intro i _ j _ he
    exact cutStepToCycle_injective hN he
  · intro i hi
    have hP : P (cyclicEnumerationEdge (by omega) e i) := (Finset.mem_filter.mp hi).2
    have hpos : (0 : ℕ) < i.val := by
      by_contra hn
      have hz : i=(⟨0,by omega⟩ : Fin N) := by
        apply Fin.ext
        change i.val=0
        omega
      rw [hz,cyclicEnumerationEdge_zero hN e] at hP
      exact hcut hP
    let j : Fin (N-1) := ⟨N-(i.val+1),by have := i.isLt; omega⟩
    have he : cutStepToCycle hN j=i := by
      apply Fin.ext
      have := i.isLt
      dsimp [cutStepToCycle,j]
      omega
    refine ⟨j,?_,he⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [cut_consecutiveEdge_eq_cyclic hN e j,he]
    exact hP

#print axioms cutStepToCycle_injective
#print axioms cut_consecutiveEdge_eq_cyclic
#print axioms cutCycleOrder_predicate_count
end GillibertFairTraversal.OddGPCRT
