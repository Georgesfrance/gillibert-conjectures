import FairCyclicVoltageHighSeedEdges
import FairCyclicVoltageHighProjection
import FairCyclicVoltageEdgeClasses

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- SOURCE ONLY. All actual matching edges above a selected base step
are contained in HIGH. Conversely HighProjection excludes every
external edge over an unselected base edge. -/
theorem highLift_contains_actual_external_edge_at_step
    {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (j : Fin (q.support.length-1)) (s : ZMod p) :
    s((q.getVert j.val,s),
      (q.getVert (j.val+1),s+α (q.getVert j.val) (q.getVert (j.val+1)))) ∈
        (highLift H p hp α hα q hq hn).2.2.edges := by
  let r := (ZMod.finEquiv p).symm (s-pathPhase α q j.val)
  have hr : ZMod.finEquiv p r=s-pathPhase α q j.val :=
    (ZMod.finEquiv p).apply_symm_apply _
  have hm := highLift_contains_every_matching_edge_over_path_step H p hp α hα q hq hn j r
  have hleft : pathPhase α q j.val+ZMod.finEquiv p r=s := by rw [hr]; abel
  have hright : pathPhase α q (j.val+1)+ZMod.finEquiv p r=
      s+α (q.getVert j.val) (q.getVert (j.val+1)) := by
    rw [pathPhase_succ,hr]
    abel
  rw [hleft,hright] at hm
  exact hm

theorem highLift_contains_external_class_of_selected_base_edge
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (b : H.edgeSet) (hb : b.val∈q.edges)
    (e : (bundle H p α hα).edgeSet) (he : e∈externalEdgeClass H p α hα b) :
    e.val∈(highLift H p hp α hα q hq hn).2.2.edges := by
  let x := b.val.out.1
  let y := b.val.out.2
  have hrepr : s(x,y)=b.val := b.val.out_eq
  have hb' : s(x,y)∈q.edges := by rw [hrepr]; exact hb
  obtain ⟨j,hj,hstep⟩ := (Walk.mk_mem_edges_iff_exists q).mp hb'
  have hlen := Walk.length_support q
  let j' : Fin (q.support.length-1) := ⟨j,by omega⟩
  let hAdj := q.adj_getVert_succ hj
  have heqb : (⟨s(q.getVert j,q.getVert (j+1)),hAdj⟩ : H.edgeSet)=b :=
    Subtype.ext (hstep.trans hrepr)
  have he' : e∈externalEdgeClass H p α hα
      ⟨s(q.getVert j,q.getVert (j+1)),hAdj⟩ := by rw [heqb]; exact he
  obtain ⟨s,rfl⟩ := (mem_externalEdgeClass_iff H p α hα _ _ hAdj _).mp he'
  exact highLift_contains_actual_external_edge_at_step H p hp α hα q hq hn j' s

#print axioms highLift_contains_actual_external_edge_at_step
#print axioms highLift_contains_external_class_of_selected_base_edge
end GillibertFairTraversal.CyclicVoltage
