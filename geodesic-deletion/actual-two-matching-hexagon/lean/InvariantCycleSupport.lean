import TwoRegularCycleSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem cycle_support_closed_under_walk_of_degree_two
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) {u x y : V}
    (c : F.Walk u u) (hc : c.IsCycle) (p : F.Walk x y)
    (hx : x ∈ c.support) : y ∈ c.support := by
  have hclosed {a b : V} (ha : a ∈ c.support) (hab : F.Adj a b) : b ∈ c.support := by
    have hh := (hc.adj_toSubgraph_iff_of_isCycles (isCycles_of_degree_two F hdeg)
      (c.mem_verts_toSubgraph.mpr ha) b).mpr hab
    exact c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hh.symm)
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih (hclosed hx h)

/-- An automorphism preserving a two-factor stabilizes a cycle whenever
it takes one vertex of that cycle to another vertex of the same cycle. -/
theorem invariant_two_regular_cycle_support_map
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (φ : G ≃g G)
    (hinv : ∀ x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle)
    (hroot : φ u ∈ c.support) :
    ∀ x ∈ c.support, φ x ∈ c.support := by
  intro x hx
  obtain ⟨i,hi,_⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  let f : F →g F := { toFun := φ, map_rel' := by intro a b h; exact (hinv a b).mpr h }
  have hh := cycle_support_closed_under_walk_of_degree_two F hdeg c hc
    ((c.take i).map f) hroot
  change φ (c.getVert i) ∈ c.support at hh
  simpa only [hi] using hh

#print axioms invariant_two_regular_cycle_support_map
end GillibertGeodesicDeletion
