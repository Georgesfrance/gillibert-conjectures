import BidirectionalOrientedEvenHalfTurn
import EvenHalfFactorPrefixExclusion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The oriented factor case excludes the exact half-prefix obstruction
in every even girth, regardless of the path's initial direction. -/
theorem minimum_bad_geodesic_no_even_half_factor_prefix_of_orientation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hreg : ∀ x, G.degree x = 3) (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (r : ℕ) (hg : G.girth = 2*r)
    (hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = G.girth)
    (f : V → V) (hf : ∀ x, F.Adj x (f x))
    (heq : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hbij : Function.Bijective f) (hnonmut : ∀ x, f (f x) ≠ x)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hmin : ∀ {x y} (q : G.Walk x y), q.length = G.dist x y → q.length < p.length →
      (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    ¬ HasHalfFactorPrefix F p (2*r) := by
  apply minimum_bad_geodesic_no_even_half_factor_prefix_of_half_turns G F hG hFG hreg hdeg
    hVT hinv r hg hFmin ?_ p hp hmin hbad
  intro x c hc hlen
  obtain ⟨χ,_,_,hχ⟩ := even_factor_cycle_half_turn_of_orientation_any_direction G F hdeg hVT
    hinv f hf heq hbij hnonmut c hc r hlen
  exact ⟨χ,hχ⟩

#print axioms minimum_bad_geodesic_no_even_half_factor_prefix_of_orientation
end GillibertGeodesicDeletion
