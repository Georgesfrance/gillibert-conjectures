import MixedCycleOrbitSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem isCycles_of_degree_two
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) : F.IsCycles := by
  classical
  intro x hx
  rw [← F.coe_neighborFinset x,Set.ncard_coe_finset]
  exact (F.card_neighborFinset_eq_degree x).trans (hdeg x)

/-- Every vertex of a finite two-regular graph belongs to a cycle. -/
theorem exists_cycle_at_of_degree_two
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) (u : V) :
    ∃ c : F.Walk u u, c.IsCycle := by
  classical
  have hn : (F.neighborSet u).Nonempty := by
    have hh : 0 < (F.neighborFinset u).card := by simp [hdeg]
    obtain ⟨s,hs⟩ := Finset.card_pos.mp hh
    exact ⟨s,(F.mem_neighborFinset u s).mp hs⟩
  obtain ⟨c,hc,_⟩ := (isCycles_of_degree_two F hdeg).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := F.connectedComponentMk u) (v := u) (by simp) hn
  exact ⟨c,hc⟩

/-- In a two-regular factor, every incident neighbour pair lies on its
component cycle, with no transitivity assumption. -/
theorem degree_two_cycle_through_neighbour_pair
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (u s t : V) (hus : F.Adj u s) (hut : F.Adj u t) (hst : s ≠ t) :
    ∃ q : F.Walk s t, ((q.cons hus).concat hut.symm).IsCycle := by
  classical
  obtain ⟨c,hc⟩ := exists_cycle_at_of_degree_two F hdeg u
  have hu : u ∈ c.toSubgraph.verts := c.mem_verts_toSubgraph.mpr c.start_mem_support
  have hs : c.toSubgraph.Adj u s :=
    (hc.adj_toSubgraph_iff_of_isCycles (isCycles_of_degree_two F hdeg) hu s).mpr hus
  have ht : c.toSubgraph.Adj u t :=
    (hc.adj_toSubgraph_iff_of_isCycles (isCycles_of_degree_two F hdeg) hu t).mpr hut
  have horbit : PairInAutomorphismOrbit F u s t u s t := ⟨1,rfl,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨q,hq,_⟩ := cycle_through_pair_of_cycle_orbit_witness
    u s t hus hut c hc c.length rfl u s t hs ht hst horbit
  exact ⟨q,hq⟩

#print axioms exists_cycle_at_of_degree_two
#print axioms degree_two_cycle_through_neighbour_pair
end GillibertGeodesicDeletion
