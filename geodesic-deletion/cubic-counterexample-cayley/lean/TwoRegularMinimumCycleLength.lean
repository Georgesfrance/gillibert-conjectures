import TwoRegularCycleSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem cycle_support_card_eq_length
    {V : Type*} [DecidableEq V] {F : SimpleGraph V} {u : V}
    (c : F.Walk u u) (hc : c.IsCycle) : c.support.toFinset.card = c.length := by
  have heq : c.support.toFinset = c.support.tail.toFinset := by
    rw [← c.cons_tail_support,List.toFinset_cons]
    exact Finset.insert_eq_of_mem
      (List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil))
  rw [heq,List.toFinset_card_of_nodup hc.support_nodup]
  simp

/-- Cycles through the same vertex in a two-regular graph have the same
support and hence the same length. -/
theorem cycles_same_length_of_degree_two
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) {u : V}
    (c d : F.Walk u u) (hc : c.IsCycle) (hd : d.IsCycle) :
    c.length = d.length := by
  have hsub (a b : F.Walk u u) (ha : a.IsCycle) :
      ∀ z ∈ b.support, z ∈ a.support := by
    have hclosed {x y : V} (hx : x ∈ a.support) (hxy : F.Adj x y) :
        y ∈ a.support := by
      have hx' := a.mem_verts_toSubgraph.mpr hx
      have hh := (ha.adj_toSubgraph_iff_of_isCycles
        (isCycles_of_degree_two F hdeg) hx' y).mpr hxy
      exact a.mem_verts_toSubgraph.mp (a.toSubgraph.edge_vert hh.symm)
    have hwalk : ∀ {x y : V} (p : F.Walk x y), x ∈ a.support → y ∈ a.support := by
      intro x y p
      induction p with
      | nil => exact fun h => h
      | cons h p ih => exact fun hx => ih (hclosed hx h)
    intro z hz
    obtain ⟨i,hi,_⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hh := hwalk (b.take i) a.start_mem_support
    simpa only [hi] using hh
  have heq : c.support.toFinset = d.support.toFinset := by
    ext z
    simp only [List.mem_toFinset]
    exact ⟨hsub d c hd z,hsub c d hc z⟩
  rw [← cycle_support_card_eq_length c hc,← cycle_support_card_eq_length d hd,heq]

/-- If each vertex lies on an ambient minimum cycle contained in a
two-regular factor, every factor cycle has ambient girth length. -/
theorem two_regular_cycles_minimum_of_local_minimum_cycle_supply
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (hsupply : ∀ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = G.girth ∧
      ∀ e ∈ c.edges, e ∈ F.edgeSet) :
    ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length = G.girth := by
  intro u c hc
  obtain ⟨d,hd,hlen,hedges⟩ := hsupply u
  let dF := d.transfer F hedges
  have hdF : dF.IsCycle := hd.transfer hedges
  have heq := cycles_same_length_of_degree_two F hdeg c dF hc hdF
  exact heq.trans ((d.length_transfer hedges).trans hlen)

#print axioms cycles_same_length_of_degree_two
#print axioms two_regular_cycles_minimum_of_local_minimum_cycle_supply
end GillibertGeodesicDeletion
