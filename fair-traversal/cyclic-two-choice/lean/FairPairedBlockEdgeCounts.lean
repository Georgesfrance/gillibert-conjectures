import FairPairedBlockEdgePartition
import FairCyclicVoltageEnumerationCounts

/-! SOURCE ONLY. Reindex actual walk-edge counts by the proved three-part
index equivalence. No numeric profile is supplied to this helper. -/
namespace GillibertFairTraversal
open SimpleGraph CyclicVoltage

theorem pairedEdgeEquiv_filtered_count (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (P : Fin (A*(B*2)-1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card=
      (Finset.univ.filter fun z : PairedEdgeIndex A B =>
        P (pairedEdgeMap A B hA hB z)).card := by
  symm
  apply Finset.card_bij (fun z _ => pairedEdgeEquiv A B hA hB z)
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  · intro x hx y hy he
    exact (pairedEdgeEquiv A B hA hB).injective he
  · intro y hy
    let z := (pairedEdgeEquiv A B hA hB).symm y
    refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · change P (pairedEdgeEquiv A B hA hB z)
      simpa only [z,Equiv.apply_symm_apply] using (Finset.mem_filter.mp hy).2
    · exact (pairedEdgeEquiv A B hA hB).apply_symm_apply y

theorem pairedBlock_walk_filtered_edge_count {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (e : Fin (A*(B*2)) ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < A*(B*2)),
      G.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩))
    (P : Sym2 W → Prop) [DecidablePred P] :
    ((enumerationWalk G (Nat.mul_pos hA (Nat.mul_pos hB (by decide))) e hadj).2.2.edges.toFinset.filter P).card=
      (Finset.univ.filter fun z : PairedEdgeIndex A B =>
        P (consecutiveEdge e (pairedEdgeMap A B hA hB z))).card := by
  rw [enumerationWalk_filtered_edge_count]
  exact pairedEdgeEquiv_filtered_count A B hA hB _

#print axioms pairedEdgeEquiv_filtered_count
#print axioms pairedBlock_walk_filtered_edge_count
end GillibertFairTraversal
