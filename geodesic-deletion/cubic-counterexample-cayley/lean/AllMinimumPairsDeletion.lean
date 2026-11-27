import MinimumCyclePairSupply
import OddGirthBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The all-pairs branch of the minimum-cycle link classification. -/
theorem hasGeodesicDeletion_of_all_minimum_cycle_pairs
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ x, 2 ≤ G.degree x)
    (hodd : Odd G.girth)
    (hall : ∀ u s t, G.Adj u s → G.Adj u t → s ≠ t → MinimumCyclePair G u s t) :
    HasGeodesicDeletion G := by
  apply hasGeodesicDeletion_of_minimum_odd_cycles_through_two_arcs G hG hdeg
  intro u s t hus hut hst
  obtain ⟨q,hq,hlen⟩ := minimumCyclePair_supplies_path G u s t hus hut
    (hall u s t hus hut hst)
  obtain ⟨r,hr⟩ := hodd
  exact ⟨r,q,hq,by omega,hlen⟩

#print axioms hasGeodesicDeletion_of_all_minimum_cycle_pairs
end GillibertGeodesicDeletion
