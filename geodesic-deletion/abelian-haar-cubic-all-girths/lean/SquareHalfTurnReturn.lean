import CycleSquareHalfTurn
import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A global square half-turn sends a half-square geodesic prefix
back to its original start through a vertex outside the original path.
This supplies the concrete first-return configuration. -/
theorem square_half_turn_supplies_first_return
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hFG : F ≤ G) (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hg : 4 ≤ G.girth) {u v : V}
    (c : F.Walk u u) (hc : c.IsCycle) (hlen : c.length = 4)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hfirst : p.getVert 1 = c.getVert 1) (hsecond : p.getVert 2 = c.getVert 2) :
    ∃ χ : G ≃g G, χ u = p.getVert 2 ∧
      χ (p.getVert 1) ∉ p.support ∧ χ (p.getVert 2) = u := by
  classical
  obtain ⟨χ,hχ⟩ := invariant_four_cycle_has_global_half_turn G F hFG hdeg hVT hinv hg c hc hlen
  have h0 : χ u = c.getVert 2 := by
    have hh := hχ (0 : Fin 4)
    have he : squareHalfTurn (0 : Fin 4) = 2 := by decide
    rw [he] at hh
    change χ (c.getVert 0) = c.getVert 2 at hh
    simpa only [Walk.getVert_zero] using hh
  have h1 : χ (c.getVert 1) = c.getVert 3 := by
    have hh := hχ (1 : Fin 4)
    have he : squareHalfTurn (1 : Fin 4) = 3 := by decide
    rw [he] at hh
    exact hh
  have h2 : χ (c.getVert 2) = u := by
    have hh := hχ (2 : Fin 4)
    have he : squareHalfTurn (2 : Fin 4) = 0 := by decide
    rw [he] at hh
    change χ (c.getVert 2) = c.getVert 0 at hh
    simpa only [Walk.getVert_zero] using hh
  have hclose : c.getVert 4 = u := by rw [← hlen]; simp
  have h03 : G.Adj u (c.getVert 3) := by
    have hh := c.adj_getVert_succ (by omega : 3 < c.length)
    have hh' : F.Adj (c.getVert 3) u := by simpa only [hclose] using hh
    exact hFG hh'.symm
  have h3out : c.getVert 3 ∉ p.support := by
    intro hm
    obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have he := geodesic_dist_getVert p hp 0 i (by omega) hile
    have he' : G.dist u (c.getVert 3) = i := by
      simpa [hi,Nat.dist_eq_sub_of_le (Nat.zero_le i)] using he
    have hd : G.dist u (c.getVert 3) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h03
    have hi1 : i = 1 := by omega
    have heq : c.getVert 1 = c.getVert 3 := by simpa only [hi1,hfirst] using hi
    have hh := hc.getVert_injOn' (by change 1 ≤ c.length-1; omega)
      (by change 3 ≤ c.length-1; omega) heq
    omega
  refine ⟨χ,h0.trans hsecond.symm,?_,?_⟩
  · rw [hfirst,h1]
    exact h3out
  · rw [hsecond]
    exact h2

#print axioms square_half_turn_supplies_first_return
end GillibertGeodesicDeletion
