import CyclicSurvivorGapBounds
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The actual cyclic-order construction on surviving natural residues.
Short internal gaps and the wrap gap become graph edges; the resulting
bijective image of a cycleGraph is a genuine Hamiltonian cycle.
Locally verified: see cyclic-survivor-spanning-cycle-check.log. -/
theorem survivor_graph_isHamiltonian_of_three_window_coverage
    (n : ℕ) (hn : 7≤n) (T : Finset ℕ) (hT : 3≤T.card)
    (hbound : ∀ z∈T,z<n)
    (hcover : ∀ z,z<n → z∈T ∨ (z+1)%n∈T ∨ (z+2)%n∈T)
    (G : SimpleGraph ↥T)
    (hshort : ∀ a b : ↥T,a.val<b.val → b.val≤a.val+3 → G.Adj a b)
    (hwrap : ∀ a b : ↥T,b.val<a.val → n+b.val-a.val≤3 → G.Adj a b) :
    G.IsHamiltonian := by
  classical
  let e : Fin T.card ≃o ↥T := T.orderIsoOfFin rfl
  have hedge : ∀ i j : Fin T.card,(cycleGraph T.card).Adj i j → G.Adj (e i) (e j) := by
    intro i j hadj
    have hne : i≠j := hadj.ne
    wlog hij : i<j generalizing i j
    · have hji : j < i := by
        have hle : j ≤ i := le_of_not_gt hij
        exact lt_of_le_of_ne hle hne.symm
      exact (this j i hadj.symm hne.symm hji).symm
    have heij : (e i).val<(e j).val := e.strictMono hij
    rcases cycleGraph_adj'.mp hadj with h | h
    · rw [Fin.coe_sub_iff_lt.mpr hij] at h
      have hi : i.val=0 := by omega
      have hj : j.val=T.card-1 := by
        have hboundj := j.isLt
        omega
      have hi0 : i=⟨0,by omega⟩ := Fin.ext hi
      have hjlast : j=⟨T.card-1,by omega⟩ := Fin.ext hj
      have hinterval : ∀ z∈T,(e i).val≤z ∧ z≤(e j).val := by
        intro z hz
        simpa only [hi0,hjlast,e,Finset.coe_orderIsoOfFin_apply] using
          ordered_finset_member_bounds T (by omega) z hz
      have hgap := wrap_survivor_residue_gap_le_three n hn T hcover
        (e i).val (e j).val (hbound _ (e j).property) hinterval
      exact (hwrap (e j) (e i) heij hgap).symm
    · rw [Fin.sub_val_of_le (le_of_lt hij)] at h
      have hconsecutive : j.val=i.val+1 := by omega
      have hgap : ∀ z,(e i).val<z → z<(e j).val → z∉T := by
        intro z hl hr
        exact ordered_finset_consecutive_no_between T i j hconsecutive z hl hr
      exact hshort (e i) (e j) heij
        (consecutive_survivor_residue_gap_le_three n T hbound hcover
          (e i).val (e j).val (e j).property hgap)
  have hemb : cycleGraph T.card ⊑ G := by
    exact ⟨⟨⟨e,fun {i j} h => hedge i j h⟩,e.injective⟩⟩
  obtain ⟨v,p,hp,hlen⟩ := (cycleGraph_isContained_iff (by omega : 2<T.card)).mp hemb
  have hham : p.IsHamiltonianCycle :=
    (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hp,by
      simpa only [Fintype.card_coe] using hlen⟩
  intro _
  exact ⟨v,p,hham⟩

#print axioms survivor_graph_isHamiltonian_of_three_window_coverage
end GillibertGeodesicDeletion
