import MinimumCycleLocalLink
import MixedCycleOrbitSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem minimumCyclePair_supplies_path
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u s t : V)
    (hus : G.Adj u s) (hut : G.Adj u t) (h : MinimumCyclePair G u s t) :
    ∃ q : G.Walk s t, ((q.cons hus).concat hut.symm).IsCycle ∧
      ((q.cons hus).concat hut.symm).length = G.girth := by
  obtain ⟨hst,c,hc,hlen,hN⟩ := h
  have hs : c.toSubgraph.Adj u s := by change s ∈ c.toSubgraph.neighborSet u; rw [hN]; simp
  have ht : c.toSubgraph.Adj u t := by change t ∈ c.toSubgraph.neighborSet u; rw [hN]; simp
  exact cycle_through_pair_of_cycle_orbit_witness u s t hus hut c hc G.girth hlen
    u s t hs ht hst ⟨1,rfl,Or.inl ⟨rfl,rfl⟩⟩

#print axioms minimumCyclePair_supplies_path
end GillibertGeodesicDeletion
