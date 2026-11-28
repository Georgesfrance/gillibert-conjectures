import SinglePairEvenCompleteOrbitDeletion
import SinglePairEvenOrientedDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem complete_factor_orbits_of_one_complete_orbit
    {V : Type*} (G F : SimpleGraph V) (u t : V)
    (hcomplete : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y) :
    ∀ a b, F.Adj a b → ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G a b x y := by
  intro a b hab x y hxy
  obtain ⟨φ,hφ0,hφ1⟩ := hcomplete x y hxy
  obtain ⟨ψ,hψ0,hψ1⟩ := hcomplete a b hab
  refine ⟨φ.trans ψ.symm,?_,?_⟩
  · change ψ.symm (φ x) = a
    rw [hφ0]
    simpa using congrArg ψ.symm hψ0.symm
  · change ψ.symm (φ y) = b
    rw [hφ1]
    simpa using congrArg ψ.symm hψ1.symm

/-- The entire remaining single-pair even-girth branch has a globally
mutual equivariant factor-neighbour selection. Complete and oriented
orbits are discharged by complete deletion theorems. -/
theorem single_pair_even_deletion_or_mutual_factor_selection
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G) :
    HasGeodesicDeletion G ∨ ∃ f : V → V,
      (∀ x, (minimumCycleFactor G).Adj x (f x)) ∧
      (∀ (φ : G ≃g G) x, f (φ x) = φ (f x)) ∧ Function.Involutive f := by
  classical
  let F := minimumCycleFactor G
  have hdeg : ∀ x, F.degree x = 2 := minimumCycleFactor_degree_two_of_single_pair G hSingle
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨c,hc⟩ := exists_cycle_at_of_degree_two F hdeg u
  let t := c.getVert 1
  have hut : F.Adj u t := by
    simpa only [Walk.getVert_zero] using c.adj_getVert_succ
      (by have hh := hc.three_le_length; omega : 0 < c.length)
  rcases neighbour_orbit_complete_or_equivariant_selection G F hVT hdeg
    (minimumCycleFactor_invariant G) u t hut with hcomplete | ⟨f,hf,_,heq,_⟩
  · left
    intro x y p hpath hp
    exact hasGeodesicDeletion_of_single_minimum_even_pair_complete_factor_orbits G hG hreg r hr hg
      hVT hSingle (complete_factor_orbits_of_one_complete_orbit G F u t hcomplete) p hpath hp
  · by_cases hmut : f (f u) = u
    · right
      refine ⟨f,hf,heq,?_⟩
      intro x
      obtain ⟨φ,hφ⟩ := hVT u x
      rw [← hφ,heq φ u,heq φ (f u),hmut]
    · have hnonmut : ∀ x, f (f x) ≠ x := by
        intro x hx
        obtain ⟨φ,hφ⟩ := hVT u x
        apply hmut
        apply φ.injective
        simpa only [← hφ,heq φ u,heq φ (f u)] using hx
      left
      intro x y p hpath hp
      exact hasGeodesicDeletion_of_single_minimum_even_pair_equivariant_orientation G hG hreg r hr hg
        hVT hSingle f hf heq hnonmut p hpath hp

#print axioms complete_factor_orbits_of_one_complete_orbit
#print axioms single_pair_even_deletion_or_mutual_factor_selection
end GillibertGeodesicDeletion
