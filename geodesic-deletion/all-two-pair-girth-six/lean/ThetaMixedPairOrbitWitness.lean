import ThetaMixedOrientationWitness
import MixedPairDartOrbit

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Full orbit witness on an equal-arm theta in the oriented case.
The selected mixed pair is derived, rather than assumed. -/
theorem theta_supplies_source_mixed_pair_orbit_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x = 3) (hMdeg : ∀ x, M.degree x = 1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (σ : Equiv.Perm V)
    (horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x)
    (hne : ∀ x, σ x ≠ σ.symm x)
    (u s t : V) (hus : M.Adj u s) (hut : F.Adj u t)
    (horbit : ∀ x y, NeighbourInAutomorphismOrbit G u t x y ↔ y = σ x)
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
  let H := thetaSpanningGraph p q d
  obtain ⟨⟨x,hx,hout,hin⟩,_⟩ := theta_supplies_both_internal_orientation_types
    G F M hdecomp hdis hreg hMdeg σ horient hne r hr p q d hp hq hd hpq hpd hqd
  have hxa : x ≠ a := by intro he; exact hx (by simp [he])
  have hxz : x ≠ z := by intro he; exact hx (by simp [he])
  have hpair : ∃ b c, b ≠ c ∧ H.neighborSet x = {b,c} :=
    thetaSpanningGraph_nonroot_neighborSet_pair r hr p q d hp hq hd hpq hpd hqd
      x (σ x) hxa hxz hout
  have hdec : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y := by
    intro x y hh
    simpa only [hdecomp,SimpleGraph.sup_adj] using hh
  have hunique : ∀ x y w, M.Adj x y → M.Adj x w → y = w := by
    intro x y w hxy hxw
    obtain ⟨m,_,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm w hxw).symm
  obtain ⟨m,hxm,hmne,horb⟩ := outgoing_boundary_supplies_source_pair_orbit
    G F M H σ (thetaSpanningGraph_le p q d) hdec horient hMinv hdis hunique
      u s t hus hut horbit x hout hin hpair
  have hsym : ∀ x b c, PairInAutomorphismOrbit G u s t x b c →
      PairInAutomorphismOrbit G u s t x c b := by
    rintro x b c ⟨φ,hφ,hbc⟩
    exact ⟨φ,hφ,hbc.elim (fun h => Or.inr ⟨h.2,h.1⟩)
      (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  exact theta_predicate_witness_of_selected_neighbour_pair r hr p q d hp hq hd
    hpq hpd hqd (PairInAutomorphismOrbit G u s t) hsym x m (σ x)
    hxa hxz hxm hout hmne horb

#print axioms theta_supplies_source_mixed_pair_orbit_witness
end GillibertGeodesicDeletion
