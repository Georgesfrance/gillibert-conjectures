import FactorTwoStepCycle
import SquareShortPrefixDeletion
import EvenFactorHalfPrefixReduction

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The half-factor-prefix obstruction returned by the even mixed-cycle
reduction is impossible for a minimum bad path in a square factor. -/
theorem minimum_bad_geodesic_has_no_half_square_factor_prefix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hFG : F ≤ G)
    (hreg : ∀ x, G.degree x = 3) (hdeg : ∀ x, F.degree x = 2)
    (hg : 4 ≤ G.girth)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z | z ∉ r.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    ¬ HasHalfFactorPrefix F p 4 := by
  intro hhalf
  obtain ⟨i,hi,h4,hip,hprefix⟩ := hhalf
  have hie : i = 2 := by omega
  subst i
  cases p with
  | nil => simp at hip
  | @cons u a v hua q =>
    cases q with
    | nil => simp at hip
    | @cons a b v hab r =>
      have hFua : F.Adj u a := hprefix s(u,a) (by simp [Walk.take])
      have hFab : F.Adj a b := hprefix s(a,b) (by simp [Walk.take])
      have hub : u ≠ b := by
        intro he
        have hpath := (r.cons hab |>.cons hua).isPath_of_length_eq_dist hp
        have hh := ((Walk.cons_isPath_iff hua (r.cons hab)).mp hpath).2
        apply hh
        simp [he]
      obtain ⟨c,hc,hc1,hc2⟩ := factor_two_step_extends_cycle F hdeg hFua hFab hub
      exact minimum_bad_geodesic_cannot_have_square_half_prefix G F hG hFG hreg hdeg hg
        hlen hVT hinv c hc (r.cons hab |>.cons hua) hp
        (by simpa using hc1.symm) (by simpa using hc2.symm) hmin hbad

#print axioms minimum_bad_geodesic_has_no_half_square_factor_prefix
end GillibertGeodesicDeletion
