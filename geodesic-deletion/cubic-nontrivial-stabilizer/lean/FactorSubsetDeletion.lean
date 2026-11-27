import FactorComponentQuotient
import ConnectedCoreAttachment

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- If every vertex has a neighbour outside its factor component,
deleting any subset of one component preserves connectivity. -/
theorem connected_factor_subset_complement
    {V : Type*} [Fintype V] (G F : SimpleGraph V)
    (hG : G.Connected) (hFG : F ≤ G)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hout : ∀ x, ∃ y, G.Adj x y ∧ F.connectedComponentMk y ≠ F.connectedComponentMk x) :
    ∀ (A : F.ConnectedComponent) (D : Set V),
      D ⊆ {x | F.connectedComponentMk x = A} → (G.induce {x | x ∉ D}).Connected := by
  classical
  obtain ⟨x⟩ := hG.nonempty
  obtain ⟨y,_,hy⟩ := hout x
  let : Nontrivial F.ConnectedComponent := ⟨⟨F.connectedComponentMk y,F.connectedComponentMk x,hy⟩⟩
  intro A D hD
  let C : Set V := {x | F.connectedComponentMk x ≠ A}
  have hC : (G.induce C).Connected := connected_factor_component_complement G F hG hFG hVT hinv A
  refine connected_induce_of_core_and_external_neighbours G C {x | x ∉ D} ?_ hC ?_
  · intro z hz hzd
    exact hz (hD hzd)
  · intro z hz hzc
    have hzA : F.connectedComponentMk z = A := by simpa [C] using hzc
    obtain ⟨w,hzw,hw⟩ := hout z
    refine ⟨w,?_,hzw⟩
    change F.connectedComponentMk w ≠ A
    simpa only [hzA] using hw

#print axioms connected_factor_subset_complement
end GillibertGeodesicDeletion
