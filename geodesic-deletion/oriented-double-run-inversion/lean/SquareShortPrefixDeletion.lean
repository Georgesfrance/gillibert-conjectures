import SquareFactorExternalNeighbour
import C4NoBadHalfPrefix

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- All short prefixes confined to a factor square are deletable,
including the empty-edge walk and a whole half-square. -/
theorem connected_short_square_prefix_complement
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hreg : ∀ x, G.degree x = 3) (hdeg : ∀ x, F.degree x = 2)
    (hg : 4 ≤ G.girth)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u v : V} (c : F.Walk u u) (p : G.Walk u v)
    (hshort : p.length ≤ 2)
    (hfirst : 1 ≤ p.length → p.getVert 1 = c.getVert 1)
    (hsecond : 2 ≤ p.length → p.getVert 2 = c.getVert 2) :
    (G.induce {z | z ∉ p.support}).Connected := by
  apply connected_square_factor_subset_complement G F hG hFG hreg hdeg hg hlen hVT hinv
    (F.connectedComponentMk u) {z | z ∈ p.support}
  intro z hz
  obtain ⟨i,hi,hib⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hcomp (j : ℕ) : F.connectedComponentMk (c.getVert j) = F.connectedComponentMk u :=
    (SimpleGraph.ConnectedComponent.sound (show F.Reachable u (c.getVert j) from ⟨c.take j⟩)).symm
  change F.connectedComponentMk z = F.connectedComponentMk u
  rw [← hi]
  have hi2 : i ≤ 2 := by omega
  interval_cases i
  · simp
  · rw [hfirst (by omega)]
    exact hcomp 1
  · rw [hsecond (by omega)]
    exact hcomp 2

/-- A minimum bad geodesic cannot begin with a half-square, now with
the former length-at-most-two exception discharged. -/
theorem minimum_bad_geodesic_cannot_have_square_half_prefix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hreg : ∀ x, G.degree x = 3) (hdeg : ∀ x, F.degree x = 2)
    (hg : 4 ≤ G.girth)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u v : V} (c : F.Walk u u) (hc : c.IsCycle)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hfirst : p.getVert 1 = c.getVert 1) (hsecond : p.getVert 2 = c.getVert 2)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z | z ∉ r.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) : False := by
  by_cases hlong : 2 < p.length
  · exact minimum_bad_geodesic_cannot_have_continued_square_half_prefix G F hreg hFG hdeg
      hVT hinv hg c hc (hlen u c hc) p hp hlong hfirst hsecond hmin hbad
  · exact hbad (connected_short_square_prefix_complement G F hG hFG hreg hdeg hg hlen
      hVT hinv c p (by omega) (fun _ => hfirst) (fun _ => hsecond))

#print axioms connected_short_square_prefix_complement
#print axioms minimum_bad_geodesic_cannot_have_square_half_prefix
end GillibertGeodesicDeletion
