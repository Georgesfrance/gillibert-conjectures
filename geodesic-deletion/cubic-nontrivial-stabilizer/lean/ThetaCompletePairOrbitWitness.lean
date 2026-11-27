import ThetaMatchingPair
import MixedPairDartOrbit

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The complete cycle-dart orbit case also supplies an actual source
MF orbit witness on every equal-arm theta, without any orientation. -/
theorem theta_supplies_complete_source_mixed_pair_orbit_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x=3) (hMdeg : ∀ x, M.degree x=1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (u s t : V) (hus : M.Adj u s) (hut : F.Adj u t)
    (hcomplete : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y)
    {a z : V} (r : ℕ) (hr : 2 ≤ r) (p q d : G.Walk a z)
    (hp : p.length=r) (hq : q.length=r) (hd : d.length=r)
    (hpq : (p.append q.reverse).IsCycle)
    (hpd : (p.append d.reverse).IsCycle)
    (hqd : (q.append d.reverse).IsCycle) :
    ∃ i, 0 < i ∧ i < r ∧
      (PairInAutomorphismOrbit G u s t (p.getVert i) (p.getVert (i+1)) (p.getVert (i-1)) ∨
       PairInAutomorphismOrbit G u s t (q.getVert i) (q.getVert (i+1)) (q.getVert (i-1)) ∨
       PairInAutomorphismOrbit G u s t (d.getVert i) (d.getVert (i+1)) (d.getVert (i-1))) := by
  classical
  obtain ⟨x,m,f,hxa,hxz,hxm,hxf,hmf,hM,hF⟩ := theta_supplies_internal_matching_pair
    G F M hdecomp hreg hMdeg r hr p q d hp hq hd hpq hpd hqd
  have hunique : ∀ x y w, M.Adj x y → M.Adj x w → y=w := by
    intro x y w hxy hxw
    obtain ⟨m,_,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm w hxw).symm
  have horb : PairInAutomorphismOrbit G u s t x m f :=
    (mixed_pair_orbit_iff_cycle_dart_orbit G F M hMinv hdis hunique u s t x m f hus hut hM).mpr
      (hcomplete x f hF)
  have hsym : ∀ x b c, PairInAutomorphismOrbit G u s t x b c → PairInAutomorphismOrbit G u s t x c b := by
    rintro x b c ⟨φ,hφ,hbc⟩
    exact ⟨φ,hφ,hbc.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  exact theta_predicate_witness_of_selected_neighbour_pair r hr p q d hp hq hd hpq hpd hqd
    (PairInAutomorphismOrbit G u s t) hsym x m f hxa hxz hxm hxf hmf horb

#print axioms theta_supplies_complete_source_mixed_pair_orbit_witness
end GillibertGeodesicDeletion
