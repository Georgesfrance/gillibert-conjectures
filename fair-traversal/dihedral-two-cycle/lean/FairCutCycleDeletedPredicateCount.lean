import FairCutCyclePredicateCount

namespace GillibertFairTraversal.OddGPCRT
open CyclicVoltage

theorem finite_predicate_count_add_neg {I : Type*} [Fintype I]
    (Q : I → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card+(Finset.univ.filter fun i => ¬Q i).card=Fintype.card I := by
  classical
  have hdis : Disjoint (Finset.univ.filter Q) (Finset.univ.filter fun i => ¬Q i) := by
    simp only [Finset.disjoint_left,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hunion : (Finset.univ.filter Q) ∪ (Finset.univ.filter fun i => ¬Q i)=Finset.univ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [← Finset.card_union_of_disjoint hdis,hunion,Finset.card_univ]

/-- Exact loss of the removed cycle edge, including when P holds on it. -/
theorem cutCycleOrder_predicate_count_with_deleted {W : Type*} {N : ℕ}
    (hN : 2 ≤ N) (e : Fin N ≃ W) (P : Sym2 W → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (N-1) =>
      P (consecutiveEdge (cutCycleOrder (by omega) e) j)).card+
      (if P (s(e ⟨0,by omega⟩,e ⟨1,by omega⟩)) then 1 else 0)=
    (Finset.univ.filter fun i : Fin N =>
      P (cyclicEnumerationEdge (by omega) e i)).card := by
  classical
  by_cases h : P (s(e ⟨0,by omega⟩,e ⟨1,by omega⟩))
  · have hn := cutCycleOrder_predicate_count hN e (fun z => ¬P z) (fun hh => hh h)
    have hcut := finite_predicate_count_add_neg
      (fun j : Fin (N-1) => P (consecutiveEdge (cutCycleOrder (by omega) e) j))
    have hcycle := finite_predicate_count_add_neg
      (fun i : Fin N => P (cyclicEnumerationEdge (by omega) e i))
    simp only [Fintype.card_fin] at hcut hcycle
    rw [if_pos h]
    omega
  · rw [if_neg h,Nat.add_zero]
    exact cutCycleOrder_predicate_count hN e P h

#print axioms finite_predicate_count_add_neg
#print axioms cutCycleOrder_predicate_count_with_deleted
end GillibertFairTraversal.OddGPCRT
