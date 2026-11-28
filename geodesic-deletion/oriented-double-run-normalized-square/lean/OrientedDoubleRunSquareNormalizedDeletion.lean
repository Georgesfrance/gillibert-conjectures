import CommutingDoubleRunAllGirthDeletion
import DoubleRunHexagonAllGirthDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The normalized commuting-or-inverting double-run square family.
This theorem does not assume or assert a classification of all six-words. -/
theorem hasGeodesicDeletion_of_oriented_double_run_square_normalized
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ u,G.degree u=3)
    (f m : H) (hm : m*m=1) (hf : f*f≠1)
    (hr : m*(f*f)*m=f*f ∨ m*(f*f)*m=(f*f)⁻¹)
    (hAdj : ∀ u v,G.Adj u v ↔ v=u*m ∨ v=u*f ∨ v=u*f⁻¹) :
    HasGeodesicDeletion G := by
  intro u v p hpath hdist
  rcases hr with hc | hi
  · exact hasGeodesicDeletion_of_oriented_double_run_commuting_square_all_girth
      G hG hreg f m hm hf hc hAdj p hpath hdist
  · exact hasGeodesicDeletion_of_oriented_double_run_inverting_square_all_girth
      G hG hreg f m hm hf hi hAdj p hpath hdist

#print axioms hasGeodesicDeletion_of_oriented_double_run_square_normalized
end GillibertGeodesicDeletion
