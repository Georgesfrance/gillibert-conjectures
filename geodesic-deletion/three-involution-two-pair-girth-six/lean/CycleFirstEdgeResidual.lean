import Mathlib.Combinatorics.SimpleGraph.Paths

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem cycleResidual_one_step_shift
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) (q : G.Walk v u)
    (hc : (Walk.cons h q).IsCycle) : (q.concat h).IsCycle := by
  classical
  have hr := hc.rotate (show v ∈ (Walk.cons h q).support by simp)
  simpa [Walk.rotate,Walk.dropUntil,Walk.takeUntil,h.ne,Walk.concat_eq_append] using hr

/-- Reverse a specified cycle and move its first edge to the other end.
This supplies the actual residual arc at the far endpoint of that edge. -/
theorem cycle_first_edge_reversed_residual
    {V : Type*} {G : SimpleGraph V} {u v z y : V}
    (huv : G.Adj u v) (hvz : G.Adj v z) (huy : G.Adj u y)
    (R : G.Walk z y)
    (hc : (((R.cons hvz).cons huv).concat huy.symm).IsCycle) :
    (((R.reverse.cons huy).cons huv.symm).concat hvz.symm).IsCycle ∧
      (((R.reverse.cons huy).cons huv.symm).concat hvz.symm).length =
        (((R.cons hvz).cons huv).concat huy.symm).length := by
  let q : G.Walk v u := (R.cons hvz).concat huy.symm
  have hcons : (Walk.cons huv q).IsCycle := by
    simpa only [q,Walk.concat_cons] using hc
  have hreverse := (cycleResidual_one_step_shift huv q hcons).reverse
  constructor
  · simpa [q,Walk.concat_eq_append] using hreverse
  · simp

#print axioms cycle_first_edge_reversed_residual
end GillibertGeodesicDeletion
