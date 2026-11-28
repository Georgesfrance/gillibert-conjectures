import FactorSubsetDeletion
import EvenFactorRunBound
import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The third neighbour of a cubic vertex lies outside its component
of any two-factor made of ordinary minimum even cycles. -/
theorem even_minimum_factor_has_external_neighbour
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hFG : F ≤ G) (hGdeg : ∀ x, G.degree x = 3) (hFdeg : ∀ x, F.degree x = 2)
    (r : ℕ) (hg : G.girth = 2*r)
    (hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = G.girth) :
    ∀ x, ∃ y, G.Adj x y ∧ F.connectedComponentMk y ≠ F.connectedComponentMk x := by
  classical
  intro x
  obtain ⟨c,hc⟩ := exists_cycle_at_of_degree_two F hFdeg x
  obtain ⟨s,t,hus,hut,q,hst,hceq⟩ := even_cycle_two_arc_decomposition c hc
  obtain ⟨y,hxy,hys,hyt,_⟩ := even_third_neighbour_of_degree_three G x s t
    (hGdeg x) (hFG hus) (hFG hut) hst
  refine ⟨y,hxy,?_⟩
  intro he
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact he.symm
  have hym := walk_endpoint_mem_cycle_support_of_degree_two F hFdeg c hc p
  let φ : F →g G := { toFun := id, map_rel' := by intro a b h; exact hFG h }
  have hφ : Function.Injective φ := fun _ _ h => h
  have hcG : (c.map φ).IsCycle := hc.map hφ
  have hlG : (c.map φ).length = G.girth := by simpa using hFmin x c hc
  have hymG : y ∈ (c.map φ).support := by simpa [φ] using hym
  have hsG : (c.map φ).getVert 1 = s := by simp [φ,hceq,Walk.concat_cons]
  have htG : (c.map φ).reverse.getVert 1 = t := by simp [φ,hceq,Walk.reverse_concat]
  have hh := neighbour_on_minimum_even_cycle (c.map φ) hcG r (hlG.trans hg) hlG hxy hymG
  rcases hh with hh | hh
  · exact hys (hh.trans hsG)
  · exact hyt (hh.trans htG)

/-- Invariant components of ordinary minimum even cycles admit deletion
of ANY subset, with nonempty connected complement. -/
theorem connected_even_minimum_factor_subset_complement
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hGdeg : ∀ x, G.degree x = 3) (hFdeg : ∀ x, F.degree x = 2)
    (r : ℕ) (hg : G.girth = 2*r)
    (hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = G.girth)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y) :
    ∀ (A : F.ConnectedComponent) (D : Set V),
      D ⊆ {x | F.connectedComponentMk x = A} → (G.induce {x | x ∉ D}).Connected := by
  exact connected_factor_subset_complement G F hG hFG hVT hinv
    (even_minimum_factor_has_external_neighbour G F hFG hGdeg hFdeg r hg hFmin)

#print axioms even_minimum_factor_has_external_neighbour
#print axioms connected_even_minimum_factor_subset_complement
end GillibertGeodesicDeletion
