import EvenFactorPairOrbitSource
import MixedCycleTheta
import ThetaMixedPairOrbitWitness
import ThetaCompletePairOrbitWitness
import EvenFactorRunBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The precise even-factor obstruction: if orbit rigidity can be tested
on every theta, failure of an MF bypass forces a half-factor prefix. -/
theorem failed_mixed_bypass_has_half_factor_prefix_of_theta_orbit_witness
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G=F⊔M)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (h : ℕ) (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length=h)
    (hwitness : ∀ r, 2 ≤ r → h=2*r →
      ∀ {a z : V} (p q d : G.Walk a z),
      p.length=r → q.length=r → d.length=r →
      (p.append q.reverse).IsCycle → (p.append d.reverse).IsCycle →
      (q.append d.reverse).IsCycle →
      ∃ i, 0 < i ∧ i < r ∧
        (PairInAutomorphismOrbit G u s t (p.getVert i) (p.getVert (i+1)) (p.getVert (i-1)) ∨
         PairInAutomorphismOrbit G u s t (q.getVert i) (q.getVert (i+1)) (q.getVert (i-1)) ∨
         PairInAutomorphismOrbit G u s t (d.getVert i) (d.getVert (i+1)) (d.getVert (i-1)))) :
    HasHalfFactorPrefix F p g := by
  classical
  by_contra hNoHalf
  have hEither := even_factor_no_bypass_antipode_or_half_prefix G F M hdecomp h hminimum
    g hFmin p hp hus hut hMs hsout htout hno q hc hlen
  rcases hEither with ⟨r,hr,heven,hrp,hanti,havoid⟩ | hhalf
  · have hR : EvenCyclePairRigidOn G r (PairInAutomorphismOrbit G u s t) :=
      even_factor_pair_rigid_on_orbit_of_no_half_prefix G F M hdecomp h hminimum
      g hFmin r heven p hp hus hut hMs hsout htout hno hNoHalf
    obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := antipodal_prefix_supplies_three_equal_arms
      r hr ((q.cons hus).concat hut.symm) hc (hlen.trans heven) p hp hrp hanti havoid
    exact theta_impossible_of_predicate_witness r (PairInAutomorphismOrbit G u s t) hR
      a b d ha hb hd hab had hbd (hwitness r hr heven a b d ha hb hd hab had hbd)
  · exact hNoHalf hhalf

/-- In the oriented cycle-dart case, a failed mixed bypass has a half-
factor prefix even though the factor cycles need not be odd. -/
theorem oriented_failed_mixed_bypass_has_half_factor_prefix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G=F⊔M) (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x=3) (hMdeg : ∀ x, M.degree x=1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (σ : Equiv.Perm V) (horient : ∀ x y, F.Adj x y ↔ y=σ x ∨ y=σ.symm x)
    (hne : ∀ x, σ x ≠ σ.symm x)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (h : ℕ) (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s) (hFt : F.Adj u t)
    (horbit : ∀ x y, NeighbourInAutomorphismOrbit G u t x y ↔ y=σ x)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length=h) : HasHalfFactorPrefix F p g := by
  apply failed_mixed_bypass_has_half_factor_prefix_of_theta_orbit_witness G F M hdecomp
    g hFmin h hminimum p hp hus hut hMs hsout htout hno q hc hlen
  intro r hr _heven a z p' q' d' hp' hq' hd' hpq hpd hqd
  exact theta_supplies_source_mixed_pair_orbit_witness G F M hdecomp hdis hreg hMdeg hMinv
    σ horient hne u s t hMs hFt horbit r hr p' q' d' hp' hq' hd' hpq hpd hqd

/-- The complete cycle-dart orbit case has the same necessary half-
factor prefix, without selecting an orientation. -/
theorem complete_orbit_failed_mixed_bypass_has_half_factor_prefix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G=F⊔M) (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x=3) (hMdeg : ∀ x, M.degree x=1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (h : ℕ) (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s) (hFt : F.Adj u t)
    (hcomplete : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length=h) : HasHalfFactorPrefix F p g := by
  apply failed_mixed_bypass_has_half_factor_prefix_of_theta_orbit_witness G F M hdecomp
    g hFmin h hminimum p hp hus hut hMs hsout htout hno q hc hlen
  intro r hr _heven a z p' q' d' hp' hq' hd' hpq hpd hqd
  exact theta_supplies_complete_source_mixed_pair_orbit_witness G F M hdecomp hdis hreg hMdeg hMinv
    u s t hMs hFt hcomplete r hr p' q' d' hp' hq' hd' hpq hpd hqd

/-- If a half-factor prefix continues, its next edge is necessarily M. -/
theorem half_factor_prefix_continues_along_matching
    {V : Type*} [Fintype V] (G F M : SimpleGraph V) [DecidableRel F.Adj]
    (hdecomp : G=F⊔M) (hFdeg : ∀ x, F.degree x=2) (r : ℕ)
    (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=2*r)
    {u v : V} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hhalf : HasHalfFactorPrefix F p (2*r)) (hrlt : r < p.length) :
    M.Adj (p.getVert r) (p.getVert (r+1)) := by
  obtain ⟨i,hi,hgi,hile,hprefix⟩ := hhalf
  have hie : i=r := by omega
  subst i
  exact geodesic_after_half_factor_prefix_uses_complement G F M hdecomp hFdeg r hFmin
    p hp hrlt hprefix

#print axioms failed_mixed_bypass_has_half_factor_prefix_of_theta_orbit_witness
#print axioms oriented_failed_mixed_bypass_has_half_factor_prefix
#print axioms complete_orbit_failed_mixed_bypass_has_half_factor_prefix
#print axioms half_factor_prefix_continues_along_matching
end GillibertGeodesicDeletion
