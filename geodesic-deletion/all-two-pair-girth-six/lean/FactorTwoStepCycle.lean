import TwoRegularCycleSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Any simple two-edge path in a finite two-regular graph extends
to a cycle with exactly that ordered initial segment. -/
theorem factor_two_step_extends_cycle
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) {u a b : V}
    (hua : F.Adj u a) (hab : F.Adj a b) (hub : u ≠ b) :
    ∃ c : F.Walk u u, c.IsCycle ∧ c.getVert 1 = a ∧ c.getVert 2 = b := by
  obtain ⟨q,hq⟩ := degree_two_cycle_through_neighbour_pair F hdeg a u b hua.symm hab hub
  have hold : (Walk.cons hua.symm (q.concat hab.symm)).IsCycle := by
    simpa only [Walk.concat_cons] using hq
  have hh := (Walk.cons_isCycle_iff _ _).mp hold
  let c : F.Walk u u := (q.concat hab.symm).reverse.cons hua
  have hc : c.IsCycle := by
    apply (Walk.cons_isCycle_iff _ _).mpr
    refine ⟨hh.1.reverse,?_⟩
    simpa only [Walk.edges_reverse,Sym2.eq_swap,List.mem_reverse] using hh.2
  refine ⟨c,hc,?_,?_⟩
  · simp [c,Walk.reverse_concat]
  · simp [c,Walk.reverse_concat]

#print axioms factor_two_step_extends_cycle
end GillibertGeodesicDeletion
