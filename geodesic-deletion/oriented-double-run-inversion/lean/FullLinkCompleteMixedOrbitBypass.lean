import ThetaCompletePairOrbitWitness
import EvenGirthRigidity
import EvenPairGeodesicDeletion
import MinimumCyclePairSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- An actual complete factor-dart orbit supplies an internal mixed
theta witness in every even girth, without any parity assumption on r. -/
theorem minimum_even_mixed_pair_bypass_of_complete_factor_orbit
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G=F⊔M) (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x=3) (hMdeg : ∀ x, M.degree x=1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (r : ℕ) (hr : 2≤r) (hg : G.girth=2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (hpair : MinimumCyclePair G u s t)
    (hcomplete : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y)
    (hsout : s∉p.support) (htout : t∉p.support) :
    (G.induce {z | z∉p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  obtain ⟨q,hc,hmin⟩ := minimumCyclePair_supplies_path G u s t hus hut hpair
  have hlen : ((q.cons hus).concat hut.symm).length=2*r := hmin.trans hg
  have hR : EvenCyclePairRigidOn G r (PairInAutomorphismOrbit G u s t) :=
    even_cycle_pair_rigid_on_orbit_of_source r u s t (p.getVert r)
      (fun c hc hcl hports => source_even_antipode_of_no_bypass p hp hus hut
        hsout htout hno r hg c hc hcl hports)
  obtain ⟨hrp,hanti,havoid⟩ := minimum_even_cycle_antipode_of_no_bypass
    p hp hus hut hsout htout hno q hc r hlen hmin
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := antipodal_prefix_supplies_three_equal_arms
    r hr ((q.cons hus).concat hut.symm) hc hlen p hp hrp hanti havoid
  have hw := theta_supplies_complete_source_mixed_pair_orbit_witness G F M
    hdecomp hdis hreg hMdeg hMinv u s t hMs hFt hcomplete r hr a b c
    ha hb hc' hab hac hbc
  exact theta_impossible_of_predicate_witness r (PairInAutomorphismOrbit G u s t)
    hR a b c ha hb hc' hab hac hbc hw

#print axioms minimum_even_mixed_pair_bypass_of_complete_factor_orbit
end GillibertGeodesicDeletion
