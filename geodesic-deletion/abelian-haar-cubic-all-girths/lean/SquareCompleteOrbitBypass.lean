import HalfSquarePrefixExclusion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Complete factor-dart orbit case: the mixed-cycle bypass follows
for a minimum bad geodesic, since the only even-prefix obstruction
has been eliminated. The mixed minimum-cycle supply stays explicit. -/
theorem complete_orbit_square_mixed_bypass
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
    (hg : 4 ≤ G.girth)
    (hFmin : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4)
    (h : ℕ) (hminimum : ∀ (x : V) (c : G.Walk x x), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s) (hFt : F.Adj u t)
    (hcomplete : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = h)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z | z ∉ r.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  have hFG : F ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inl hxy
  have hhalf := complete_orbit_failed_mixed_bypass_has_half_factor_prefix G F M
    hdecomp hdis hreg hMdeg hMinv 4 hFmin h hminimum p hp hus hut hMs hFt
    hcomplete hsout htout hno q hc hlen
  exact minimum_bad_geodesic_has_no_half_square_factor_prefix G F hG hFG hreg hFdeg
    hg hFmin hVT hFinv p hp hmin hbad hhalf

/-- The oriented factor-dart orbit case admits the same bypass. -/
theorem oriented_square_mixed_bypass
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
    (hg : 4 ≤ G.girth)
    (hFmin : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4)
    (σ : Equiv.Perm V) (horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x)
    (hne : ∀ x, σ x ≠ σ.symm x)
    (h : ℕ) (hminimum : ∀ (x : V) (c : G.Walk x x), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s) (hFt : F.Adj u t)
    (horbit : ∀ x y, NeighbourInAutomorphismOrbit G u t x y ↔ y = σ x)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = h)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z | z ∉ r.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  have hFG : F ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inl hxy
  have hhalf := oriented_failed_mixed_bypass_has_half_factor_prefix G F M
    hdecomp hdis hreg hMdeg hMinv σ horient hne 4 hFmin h hminimum p hp hus hut hMs hFt
    horbit hsout htout hno q hc hlen
  exact minimum_bad_geodesic_has_no_half_square_factor_prefix G F hG hFG hreg hFdeg
    hg hFmin hVT hFinv p hp hmin hbad hhalf

#print axioms complete_orbit_square_mixed_bypass
#print axioms oriented_square_mixed_bypass
end GillibertGeodesicDeletion
