import ThetaMatchingPair
import MixedPairDartOrbit
import MixedPairOrbitSource
import MixedCycleTheta

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem theta_supplies_complete_orbit_mixed_pair_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x = 3) (hMdeg : ∀ x, M.degree x = 1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (u s t : V) (hus : M.Adj u s) (hut : F.Adj u t)
    (horbit : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y)
    {a z : V} (r : ℕ) (hr : 2 ≤ r) (p q d : G.Walk a z)
    (hp : p.length = r) (hq : q.length = r) (hd : d.length = r)
    (hpq : (p.append q.reverse).IsCycle)
    (hpd : (p.append d.reverse).IsCycle)
    (hqd : (q.append d.reverse).IsCycle) :
    ∃ i, 0 < i ∧ i < r ∧
      (PairInAutomorphismOrbit G u s t (p.getVert i) (p.getVert (i+1)) (p.getVert (i-1)) ∨
       PairInAutomorphismOrbit G u s t (q.getVert i) (q.getVert (i+1)) (q.getVert (i-1)) ∨
       PairInAutomorphismOrbit G u s t (d.getVert i) (d.getVert (i+1)) (d.getVert (i-1))) := by
  classical
  obtain ⟨x,m,f,hxa,hxz,hxm,hxf,hmf,hM,hF⟩ :=
    theta_supplies_internal_matching_pair G F M hdecomp hreg hMdeg
      r hr p q d hp hq hd hpq hpd hqd
  have hunique : ∀ x y w, M.Adj x y → M.Adj x w → y = w := by
    intro x y w hxy hxw
    obtain ⟨n,_,hn⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hn y hxy).trans (hn w hxw).symm
  have hP : PairInAutomorphismOrbit G u s t x m f :=
    (mixed_pair_orbit_iff_cycle_dart_orbit G F M hMinv hdis hunique
      u s t x m f hus hut hM).mpr (horbit x f hF)
  have hsym : ∀ x b c, PairInAutomorphismOrbit G u s t x b c →
      PairInAutomorphismOrbit G u s t x c b := by
    rintro x b c ⟨φ,hφ,hbc⟩
    exact ⟨φ,hφ,hbc.elim (fun h => Or.inr ⟨h.2,h.1⟩)
      (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  exact theta_predicate_witness_of_selected_neighbour_pair r hr p q d hp hq hd
    hpq hpd hqd (PairInAutomorphismOrbit G u s t) hsym x m f
    hxa hxz hxm hxf hmf hP

theorem complete_orbit_mixed_pair_geodesic_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x = 3) (hMdeg : ∀ x, M.degree x = 1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (h : ℕ)
    (hminimum : ∀ (a : V) (c : G.Walk a a), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (a : V) (c : F.Walk a a), c.IsCycle → Odd c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (horbit : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y)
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
  exact theta_supplies_complete_orbit_mixed_pair_witness G F M hdecomp hdis hreg
    hMdeg hMinv u s t hMs hFt horbit r hr p' q' d' hp' hq' hd' hpq hpd hqd

#print axioms theta_supplies_complete_orbit_mixed_pair_witness
#print axioms complete_orbit_mixed_pair_geodesic_bypass
end GillibertGeodesicDeletion
