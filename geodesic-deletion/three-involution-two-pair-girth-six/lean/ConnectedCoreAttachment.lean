import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Vertices may be reattached to a connected nonempty induced core
when each newly retained vertex has a neighbour in that core. -/
theorem connected_induce_of_core_and_external_neighbours
    {V : Type*} (G : SimpleGraph V) (C S : Set V)
    (hCS : C ⊆ S) (hC : (G.induce C).Connected)
    (hattach : ∀ x ∈ S, x ∉ C → ∃ y ∈ C, G.Adj x y) :
    (G.induce S).Connected := by
  let f : G.induce C →g G.induce S :=
    { toFun := fun x => ⟨x.val,hCS x.property⟩
      map_rel' := by intro x y h; exact h }
  obtain ⟨r⟩ := hC.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨f r,?_⟩
  intro x
  by_cases hx : x.val ∈ C
  · exact (hC.preconnected r ⟨x.val,hx⟩).map f
  · obtain ⟨y,hy,hxy⟩ := hattach x.val x.property hx
    have hh := (hC.preconnected r ⟨y,hy⟩).map f
    have ha : (G.induce S).Adj (f ⟨y,hy⟩) x := hxy.symm
    exact hh.trans ha.reachable

#print axioms connected_induce_of_core_and_external_neighbours
end GillibertGeodesicDeletion
