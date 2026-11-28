import FairOddGPCRTGlobalPath
import FairOddGPCRTSpokeCycleCounts
import FairFiniteBlockPredicateCount

/-! Source: exact spoke count of the actual constructed global HP.
All local counts and bridge exclusions are proved from real orders. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph
open CyclicVoltage

abbrev globalSpokeStep (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (i : Fin (s*6+q*(s*4)-1)) : Prop :=
  spokePredicate Prod.fst (consecutiveEdge (globalHighOrder q s hs0 hs) i)

theorem globalSpokeStep_triple_iff (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (i : Fin (s*6-1)) :
    globalSpokeStep q s hs0 hs (stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inl i)) ↔
      spokePredicate (fun v : GlobalTripleBand q s => v.val.1)
        (consecutiveEdge (tripleCutOrder (2*q+3) s (by omega) hs0 hs 0) i) := by
  let z := stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inl i)
  have hz : z.val=i.val := stepBlockEquiv_inl_val _ _ _ _ _
  have h0 : (⟨z.val,by have := z.isLt; omega⟩ : Fin (s*6+q*(s*4)))=
      tripleIndex q s ⟨i.val,by have := i.isLt; omega⟩ := by
    apply Fin.ext
    exact hz
  have h1 : (⟨z.val+1,by have := z.isLt; omega⟩ : Fin (s*6+q*(s*4)))=
      tripleIndex q s ⟨i.val+1,by have := i.isLt; omega⟩ := by
    apply Fin.ext
    change z.val+1=i.val+1
    omega
  change spokePredicate Prod.fst (consecutiveEdge (globalHighOrder q s hs0 hs) z) ↔ _
  dsimp only [consecutiveEdge]
  rw [spokePredicate_mk_iff,spokePredicate_mk_iff,h0,h1,
    globalHighOrder_tripleIndex,globalHighOrder_tripleIndex]

theorem globalSpokeStep_pair_iff (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (j : Fin q) (i : Fin (s*4-1)) :
    globalSpokeStep q s hs0 hs
      (stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inr (j,shiftStep (s*4) i))) ↔
      spokePredicate (fun v : GlobalPairBand q s j => v.val.1)
        (consecutiveEdge (pairBlockOrder q s hs0 hs j) i) := by
  let z := stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inr (j,shiftStep (s*4) i))
  have hz : z.val=s*6-1+(i.val+1+(s*4)*j.val) :=
    stepBlockEquiv_inr_val _ _ _ _ _ _
  have hA : 0 < s*6 := by omega
  have h0 : (⟨z.val,by have := z.isLt; omega⟩ : Fin (s*6+q*(s*4)))=
      pairIndex q s j ⟨i.val,by have := i.isLt; omega⟩ := by
    apply Fin.ext
    change z.val=s*6+(i.val+(s*4)*j.val)
    omega
  have h1 : (⟨z.val+1,by have := z.isLt; omega⟩ : Fin (s*6+q*(s*4)))=
      pairIndex q s j ⟨i.val+1,by have := i.isLt; omega⟩ := by
    apply Fin.ext
    change z.val+1=s*6+(i.val+1+(s*4)*j.val)
    omega
  change spokePredicate Prod.fst (consecutiveEdge (globalHighOrder q s hs0 hs) z) ↔ _
  dsimp only [consecutiveEdge]
  rw [spokePredicate_mk_iff,spokePredicate_mk_iff,h0,h1,
    globalHighOrder_pairIndex,globalHighOrder_pairIndex]

theorem globalSpokeStep_bridge_false (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) (j : Fin q) :
    ¬globalSpokeStep q s hs0 hs
      (stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inr (j,⟨0,by omega⟩))) := by
  let z := stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inr (j,⟨0,by omega⟩))
  have hz : z.val=s*6-1+(0+(s*4)*j.val) := stepBlockEquiv_inr_val _ _ _ _ _ _
  have hA : 0 < s*6 := by omega
  have hD : 0 < s*4 := by omega
  have hn : (⟨z.val+1,by have := z.isLt; omega⟩ : Fin (s*6+q*(s*4)))=
      pairIndex q s j ⟨0,by omega⟩ := by
    apply Fin.ext
    change z.val+1=s*6+(0+(s*4)*j.val)
    omega
  change ¬spokePredicate Prod.fst (consecutiveEdge (globalHighOrder q s hs0 hs) z)
  dsimp only [consecutiveEdge]
  rw [spokePredicate_mk_iff,hn,globalHighOrder_pairIndex,pairBlockOrder_first]
  by_cases hj0 : j.val=0
  · have h0 : (⟨z.val,by have := z.isLt; omega⟩ : Fin (s*6+q*(s*4)))=
        tripleIndex q s ⟨s*6-1,by omega⟩ := by
      apply Fin.ext
      change z.val=s*6-1
      rw [hj0,Nat.mul_zero,Nat.add_zero] at hz
      exact hz
    rw [h0,globalHighOrder_tripleIndex,tripleCutOrder_last]
    simp
  · let j' : Fin q := ⟨j.val-1,by have := j.isLt; omega⟩
    have hjE : j.val-1+1=j.val := by omega
    have hm := congrArg (fun n : ℕ => (s*4)*n) hjE
    rw [Nat.mul_add,Nat.mul_one] at hm
    have h0 : (⟨z.val,by have := z.isLt; omega⟩ : Fin (s*6+q*(s*4)))=
        pairIndex q s j' ⟨s*4-1,by omega⟩ := by
      apply Fin.ext
      change z.val=s*6+(s*4-1+(s*4)*(j.val-1))
      omega
    rw [h0,globalHighOrder_pairIndex,pairBlockOrder_last]
    simp

theorem globalHigh_spoke_step_count (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) :
    (Finset.univ.filter (globalSpokeStep q s hs0 hs)).card=2*s*(q+1) := by
  classical
  rw [card_filter_step_blocks (s*6) (s*4) q (by omega) (globalSpokeStep q s hs0 hs)]
  have ht : (Finset.univ.filter fun i : Fin (s*6-1) =>
      globalSpokeStep q s hs0 hs
        (stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inl i))).card=2*s := by
    have he : (Finset.univ.filter fun i : Fin (s*6-1) =>
        globalSpokeStep q s hs0 hs
          (stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inl i)))=
      (Finset.univ.filter fun i : Fin (s*6-1) =>
        spokePredicate (fun v : GlobalTripleBand q s => v.val.1)
          (consecutiveEdge (tripleCutOrder (2*q+3) s (by omega) hs0 hs 0) i)) := by
      apply Finset.filter_congr
      intro i _
      exact globalSpokeStep_triple_iff q s hs0 hs i
    rw [he]
    exact tripleCut_spoke_step_count (2*q+3) s (by omega) hs0 hs 0
  have hp (j : Fin q) : (Finset.univ.filter fun i : Fin (s*4) =>
      globalSpokeStep q s hs0 hs
        (stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inr (j,i)))).card=2*s := by
    rw [card_filter_skip_zero (s*4) (by omega) _ (globalSpokeStep_bridge_false q s hs0 hs j)]
    have he : (Finset.univ.filter fun i : Fin (s*4-1) =>
        globalSpokeStep q s hs0 hs
          (stepBlockEquiv (s*6) (s*4) q (by omega) (Sum.inr (j,shiftStep (s*4) i))))=
      (Finset.univ.filter fun i : Fin (s*4-1) =>
        spokePredicate (fun v : GlobalPairBand q s j => v.val.1)
          (consecutiveEdge (pairBlockOrder q s hs0 hs j) i)) := by
      apply Finset.filter_congr
      intro i _
      exact globalSpokeStep_pair_iff q s hs0 hs j i
    rw [he]
    exact pairCut_spoke_step_count (2*q+3) s (by omega) hs0 hs _ _
  rw [ht]
  simp only [hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

theorem globalHighWalk_spoke_count (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) :
    (((globalHighWalk q s hs0 hs).2.2.edges.toFinset).filter
      (spokePredicate Prod.fst)).card=2*s*(q+1) := by
  classical
  have h := enumerationWalk_filtered_edge_count (graph (2*q+3) s)
    (show 0 < s*6+q*(s*4) by omega) (globalHighOrder q s hs0 hs)
    (globalHighOrder_consecutive q s hs0 hs) (spokePredicate Prod.fst)
  exact h.trans (globalHigh_spoke_step_count q s hs0 hs)

theorem exists_actual_odd_crt_high (r s : ℕ)
    (hr : 3 ≤ r) (hro : Odd r) (hs0 : 0 < s) (hs : Odd s) :
    ∃ (a b : Vertex r s) (p : (graph r s).Walk a b),p.IsHamiltonian ∧
      (p.edges.toFinset.filter (spokePredicate Prod.fst)).card=(r-1)*s := by
  obtain ⟨v,hv⟩ := hro
  have hrq : r=2*(v-1)+3 := by omega
  rw [hrq]
  let p := globalHighWalk (v-1) s hs0 hs
  refine ⟨p.1,p.2.1,p.2.2,globalHighWalk_isHamiltonian _ _ _ _,?_⟩
  have h := globalHighWalk_spoke_count (v-1) s hs0 hs
  change (p.2.2.edges.toFinset.filter (spokePredicate Prod.fst)).card=
    (2*(v-1)+3-1)*s
  rw [h]
  have he : 2*(v-1)+3-1=2*(v-1)+2 := by omega
  rw [he]
  ring

#print axioms globalSpokeStep_triple_iff
#print axioms globalSpokeStep_pair_iff
#print axioms globalSpokeStep_bridge_false
#print axioms globalHigh_spoke_step_count
#print axioms globalHighWalk_spoke_count
#print axioms exists_actual_odd_crt_high
end GillibertFairTraversal.OddGPCRT
