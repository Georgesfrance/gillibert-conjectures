import FactorSubsetDeletion
import EvenFactorRunBound
import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem square_factor_has_external_neighbour
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hFG : F ≤ G) (hGdeg : ∀ x, G.degree x = 3)
    (hFdeg : ∀ x, F.degree x = 2) (hg : 4 ≤ G.girth)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4) :
    ∀ x, ∃ y, G.Adj x y ∧ F.connectedComponentMk y ≠ F.connectedComponentMk x := by
  classical
  intro x
  obtain ⟨c,hc⟩ := exists_cycle_at_of_degree_two F hFdeg x
  have hl := hlen x c hc
  have he4 : c.getVert 4 = x := by rw [← hl]; simp
  have h01 : F.Adj x (c.getVert 1) := by
    simpa using c.adj_getVert_succ (by omega : 0 < c.length)
  have h12 : F.Adj (c.getVert 1) (c.getVert 2) :=
    c.adj_getVert_succ (by omega : 1 < c.length)
  have h30 : F.Adj (c.getVert 3) x := by
    simpa only [he4] using c.adj_getVert_succ (by omega : 3 < c.length)
  have h13 : c.getVert 1 ≠ c.getVert 3 := by
    intro h
    have := hc.getVert_injOn' (by omega : 1 ≤ c.length-1)
      (by omega : 3 ≤ c.length-1) h
    omega
  obtain ⟨y,hxy,hy1,hy3,_⟩ := even_third_neighbour_of_degree_three
    G x (c.getVert 1) (c.getVert 3) (hGdeg x) (hFG h01) (hFG h30.symm) h13
  refine ⟨y,hxy,?_⟩
  intro he
  obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact he.symm
  have hym := walk_endpoint_mem_cycle_support_of_degree_two F hFdeg c hc q
  obtain ⟨i,hi,hib⟩ := Walk.mem_support_iff_exists_getVert.mp hym
  have hi4 : i ≤ 4 := by omega
  interval_cases i
  · have hyx : y = x := by simpa using hi.symm
    exact hxy.ne hyx.symm
  · exact hy1 hi.symm
  · have h02 : x ≠ c.getVert 2 := by
      intro h
      have hh : c.getVert 0 = c.getVert 2 := by simpa using h
      have := hc.getVert_injOn' (by omega : 0 ≤ c.length-1)
        (by omega : 2 ≤ c.length-1) hh
      omega
    have hp : ((hFG h12).toWalk.cons (hFG h01)).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨(hFG h12).isPath_toWalk,by simp [(hFG h01).ne,h02]⟩
    have hxy2 : G.Adj x (c.getVert 2) := by simpa only [hi] using hxy
    have hh := paths_eq_of_sum_length_lt_girth hp hxy2.isPath_toWalk
      (by simp only [Walk.length_cons,Walk.length_nil]; omega)
    have := congrArg Walk.length hh
    simp at this
  · exact hy3 hi.symm
  · have hyx : y = x := by simpa only [he4] using hi.symm
    exact hxy.ne hyx.symm

/-- Removing any subset of one invariant square-factor component leaves
a connected nonempty graph. External neighbours are derived, not assumed. -/
theorem connected_square_factor_subset_complement
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hGdeg : ∀ x, G.degree x = 3) (hFdeg : ∀ x, F.degree x = 2)
    (hg : 4 ≤ G.girth)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y) :
    ∀ (A : F.ConnectedComponent) (D : Set V),
      D ⊆ {x | F.connectedComponentMk x = A} →
      (G.induce {x | x ∉ D}).Connected := by
  exact connected_factor_subset_complement G F hG hFG hVT hinv
    (square_factor_has_external_neighbour G F hFG hGdeg hFdeg hg hlen)

#print axioms square_factor_has_external_neighbour
#print axioms connected_square_factor_subset_complement
end GillibertGeodesicDeletion
