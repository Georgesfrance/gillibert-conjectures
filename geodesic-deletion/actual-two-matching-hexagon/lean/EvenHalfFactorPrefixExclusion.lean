import HalfFactorCycleChart
import EvenFactorHalfTurnReturn
import EvenMinimumFactorExternalNeighbour

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- An actual half-turn for each minimum factor cycle eliminates the
exact half-prefix obstruction, including paths ending at the midpoint. -/
theorem minimum_bad_geodesic_no_even_half_factor_prefix_of_half_turns
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hreg : ∀ x, G.degree x = 3) (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (r : ℕ) (hg : G.girth = 2*r)
    (hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = G.girth)
    (hturn : ∀ x (c : F.Walk x x), c.IsCycle → c.length = 2*r →
      ∃ χ : G ≃g G, ∀ i, i ≤ r → χ (c.getVert i) = c.getVert (i+r))
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hmin : ∀ {x y} (q : G.Walk x y), q.length = G.dist x y → q.length < p.length →
      (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    ¬ HasHalfFactorPrefix F p (2*r) := by
  intro hhalf
  have hFlen : ∀ x (c : F.Walk x x), c.IsCycle → c.length = 2*r := by
    intro x c hc
    exact (hFmin x c hc).trans hg
  obtain ⟨c,hc,hclen,hprefix⟩ := half_factor_prefix_has_even_cycle_chart G F hdeg r hFlen p hp hhalf
  by_cases hcont : r < p.length
  · obtain ⟨χ,hχ⟩ := hturn u c hc hclen
    exact minimum_bad_geodesic_cannot_have_continued_half_cycle_with_half_turn G F hreg hFG
      c hc r hclen p hp hcont hprefix χ hχ hmin hbad
  · apply hbad
    apply connected_even_minimum_factor_subset_complement G F hG hFG hreg hdeg r hg hFmin
      hVT hinv (F.connectedComponentMk u) {z | z ∈ p.support}
    intro z hz
    change z ∈ p.support at hz
    obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have he : c.getVert i = z := (hprefix i (by omega)).symm.trans hi
    have hr : F.Reachable u z := by
      simpa only [he] using (show F.Reachable u (c.getVert i) from ⟨c.take i⟩)
    exact (SimpleGraph.ConnectedComponent.sound hr).symm

/-- The complete factor-dart orbit derives every required half-turn;
no auxiliary chart, symmetry, or path-length exception remains. -/
theorem minimum_bad_geodesic_no_even_half_factor_prefix_of_complete_orbits
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hreg : ∀ x, G.degree x = 3) (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (r : ℕ) (hg : G.girth = 2*r)
    (hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = G.girth)
    (hcomplete : ∀ u t, F.Adj u t → ∀ x y, F.Adj x y →
      NeighbourInAutomorphismOrbit G u t x y)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hmin : ∀ {x y} (q : G.Walk x y), q.length = G.dist x y → q.length < p.length →
      (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    ¬ HasHalfFactorPrefix F p (2*r) := by
  apply minimum_bad_geodesic_no_even_half_factor_prefix_of_half_turns G F hG hFG hreg hdeg
    hVT hinv r hg hFmin ?_ p hp hmin hbad
  intro x c hc hclen
  have hfirst : F.Adj x (c.getVert 1) := by
    simpa only [Walk.getVert_zero] using c.adj_getVert_succ
      (by have hh := hc.three_le_length; omega : 0 < c.length)
  obtain ⟨χ,_,_,hχ⟩ := even_factor_cycle_half_turn_of_complete_dart_orbit G F hdeg hinv
    c hc r hclen (hcomplete x (c.getVert 1) hfirst)
  exact ⟨χ,hχ⟩

#print axioms minimum_bad_geodesic_no_even_half_factor_prefix_of_half_turns
#print axioms minimum_bad_geodesic_no_even_half_factor_prefix_of_complete_orbits
end GillibertGeodesicDeletion
