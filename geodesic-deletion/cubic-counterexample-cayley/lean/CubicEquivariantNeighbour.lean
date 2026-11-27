import MinimumCyclePairTransport
import NeighbourOrbitSelection
import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem cubic_orbit_adj
    {V : Type*} (G : SimpleGraph V) {u s x y : V} (hus : G.Adj u s)
    (h : NeighbourInAutomorphismOrbit G u s x y) : G.Adj x y := by
  obtain ⟨φ,hx,hy⟩ := h
  apply φ.map_rel_iff.mp
  simpa only [hx,hy] using hus

/-- A non-arc-transitive finite cubic vertex-transitive graph admits
an equivariant bijective choice of one neighbour at every vertex.
The local fixed point is derived from the action on three neighbours. -/
theorem cubic_vertex_transitive_arc_or_equivariant_neighbour
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) :
    IsArcTransitive G ∨ ∃ f : V → V, (∀ x, G.Adj x (f x)) ∧
      (∀ (φ : G ≃g G) x, f (φ x) = φ (f x)) ∧ Function.Bijective f := by
  classical
  by_cases hfull : ∀ u s, G.Adj u s → ∀ x y, G.Adj x y →
      NeighbourInAutomorphismOrbit G u s x y
  · left
    intro u s x y hus hxy
    obtain ⟨φ,hx,hy⟩ := hfull u s hus x y hxy
    exact ⟨φ.symm,by simpa using congrArg φ.symm hx.symm,
      by simpa using congrArg φ.symm hy.symm⟩
  · push Not at hfull
    obtain ⟨u,a,hua,x,y,hxy,hno⟩ := hfull
    obtain ⟨θ,hθ⟩ := hVT x u
    let b := θ y
    have hub : G.Adj u b := by simpa only [hθ] using θ.map_rel_iff.mpr hxy
    have hbno : ¬ NeighbourInAutomorphismOrbit G u a u b := by
      intro hh
      apply hno
      apply (neighbour_orbit_map_iff G u a x y θ).mp
      simpa only [hθ] using hh
    have hab : a ≠ b := by
      intro he
      apply hbno
      exact ⟨1,rfl,he.symm⟩
    obtain ⟨c,huc,hca,hcb,hall⟩ := even_third_neighbour_of_degree_three
      G u a b (hreg u) hua hub hab
    have hex : ∃ s, G.Adj u s ∧ ∃! z, NeighbourInAutomorphismOrbit G u s u z := by
      by_cases hcO : NeighbourInAutomorphismOrbit G u a u c
      · refine ⟨b,hub,b,⟨1,rfl,rfl⟩,?_⟩
        intro z hz
        have huz := cubic_orbit_adj G hub hz
        rcases hall z huz with he | he | he
        · obtain ⟨φ,hφ0,hφz⟩ := hz
          have hza : NeighbourInAutomorphismOrbit G u a u z := by
            simpa only [he] using (show NeighbourInAutomorphismOrbit G u a u a from ⟨1,rfl,rfl⟩)
          have hh := (neighbour_orbit_map_iff G u a u z φ).mpr hza
          exact False.elim (hbno (by simpa only [hφ0,hφz] using hh))
        · exact he
        · obtain ⟨φ,hφ0,hφz⟩ := hz
          have hza : NeighbourInAutomorphismOrbit G u a u z := by simpa only [he] using hcO
          have hh := (neighbour_orbit_map_iff G u a u z φ).mpr hza
          exact False.elim (hbno (by simpa only [hφ0,hφz] using hh))
      · refine ⟨a,hua,a,⟨1,rfl,rfl⟩,?_⟩
        intro z hz
        rcases hall z (cubic_orbit_adj G hua hz) with he | he | he
        · exact he
        · exact False.elim (hbno (by simpa only [he] using hz))
        · exact False.elim (hcO (by simpa only [he] using hz))
    obtain ⟨s,hus,hs⟩ := hex
    obtain ⟨f,hf,heq,hbij⟩ := equivariant_selection_of_unique_invariant_relation
      G (NeighbourInAutomorphismOrbit G u s) hVT
      (fun φ x y => neighbour_orbit_map_iff G u s x y φ) u hs
    exact Or.inr ⟨f,(fun x => cubic_orbit_adj G hus (hf x)),heq,hbij⟩

#print axioms cubic_vertex_transitive_arc_or_equivariant_neighbour
end GillibertGeodesicDeletion
