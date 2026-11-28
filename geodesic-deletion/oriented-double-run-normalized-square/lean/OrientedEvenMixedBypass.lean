import EvenMixedSourceDichotomy
import NonmutualFactorSelection
import OrientedEvenHalfPrefixExclusion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- An invariant minimum even factor with a coherent equivariant
orientation supplies every mixed bypass for a minimum bad geodesic.
Cycle supply and the orbit classification are derived internally. -/
theorem oriented_even_mixed_bypass_for_minimum_bad_geodesic
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel F.Adj] [DecidableRel M.Adj]
    (hG : G.Connected) (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x = 3) (hFdeg : ∀ x, F.degree x = 2)
    (hMdeg : ∀ x, M.degree x = 1)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hFinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (r : ℕ) (hg : G.girth = 2*r)
    (hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = G.girth)
    (f : V → V) (hf : ∀ x, F.Adj x (f x))
    (heq : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hbij : Function.Bijective f) (hnonmut : ∀ x, f (f x) ≠ x)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hmin : ∀ {x y} (q : G.Walk x y), q.length = G.dist x y → q.length < p.length →
      (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  have hFG : F ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inl hxy
  have hNoHalf := minimum_bad_geodesic_no_even_half_factor_prefix_of_orientation G F hG hFG
    hreg hFdeg hVT hFinv r hg hFmin f hf heq hbij hnonmut p hp hmin hbad
  have hNoHalf' : ¬ HasHalfFactorPrefix F p G.girth := by simpa only [hg] using hNoHalf
  rcases even_mixed_source_bypass_or_mutual_of_no_half_prefix G F M hG hdecomp hdis
    hreg hFdeg hMdeg hVT hFinv hMinv G.girth hFmin p hp hMs hFt hsout htout hNoHalf'
    with hr | ⟨g,hg,heqg,hmut,_⟩
  · exact hr
  · exact False.elim (equivariant_factor_selections_nonmutual_of_orientation G F hFdeg hVT
      f hf heq hbij hnonmut g hg heqg u hmut)

#print axioms oriented_even_mixed_bypass_for_minimum_bad_geodesic
end GillibertGeodesicDeletion
