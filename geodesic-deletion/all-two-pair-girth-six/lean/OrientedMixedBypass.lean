import ThetaMixedPairOrbitWitness
import MixedPairOrbitSource
import MixedCycleTheta

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- In the oriented mixed-pair orbit case, a shortest mixed cycle
through the surviving pair supplies an actual geodesic bypass. -/
theorem oriented_mixed_pair_geodesic_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x = 3) (hMdeg : ∀ x, M.degree x = 1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (σ : Equiv.Perm V)
    (horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x)
    (hne : ∀ x, σ x ≠ σ.symm x)
    (h : ℕ)
    (hminimum : ∀ (a : V) (c : G.Walk a a), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (a : V) (c : F.Walk a a), c.IsCycle → Odd c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (horbit : ∀ x y, NeighbourInAutomorphismOrbit G u t x y ↔ y = σ x)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = h) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  obtain ⟨r,hr,heven,_,_,_⟩ := minimum_mixed_cycle_antipode_of_no_bypass
    G F M hdecomp h hminimum hFodd p hp hus hut hMs hsout htout hno q hc hlen
  have hR : EvenCyclePairRigidOn G r (PairInAutomorphismOrbit G u s t) :=
    mixed_cycle_pair_rigid_on_orbit_of_no_bypass G F M hdecomp h
    hminimum hFodd r heven p hp hus hut hMs hsout htout hno
  apply mixed_no_bypass_contradicts_orbit_rigidity G F M hdecomp h hminimum hFodd
    r heven (PairInAutomorphismOrbit G u s t) hR ?_
    p hp hus hut hMs hsout htout hno q hc hlen
  intro a z p' q' d' hp' hq' hd' hpq hpd hqd
  exact theta_supplies_source_mixed_pair_orbit_witness G F M hdecomp hdis hreg
    hMdeg hMinv σ horient hne u s t hMs hFt horbit r hr
    p' q' d' hp' hq' hd' hpq hpd hqd

#print axioms oriented_mixed_pair_geodesic_bypass
end GillibertGeodesicDeletion
