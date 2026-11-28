import NeighbourOrbitSelection
import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- VT and actual local movement of either nonmatching neighbour imply
a complete orbit on directed nonmatching edges. -/
theorem matching_local_swap_gives_complete_nonmatching_dart_orbit
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x=y)
    (m : V → V) (hm : ∀ x, G.Adj x (m x))
    (heq : ∀ (σ : G ≃g G) x, m (σ x)=σ (m x))
    (hswap : ∀ x y, G.Adj x y → y≠m x →
      ∃ σ : G ≃g G, σ x=x ∧ σ y≠y)
    (u t : V) (hut : G.Adj u t) (htm : t≠m u)
    (x y : V) (hxy : G.Adj x y) (hym : y≠m x) :
    NeighbourInAutomorphismOrbit G u t x y := by
  obtain ⟨τ,hτ⟩ := hVT x u
  have hτy : G.Adj u (τ y) := by
    simpa only [hτ] using τ.map_rel_iff.mpr hxy
  have hτym : τ y≠m u := by
    intro he
    apply hym
    apply τ.injective
    calc
      τ y = m u := he
      _ = m (τ x) := by rw [hτ]
      _ = τ (m x) := heq τ x
  by_cases hyt : τ y=t
  · exact ⟨τ,hτ,hyt⟩
  obtain ⟨σ,hσ,hσt⟩ := hswap u t hut htm
  have hσm : σ (m u)=m u := by rw [← heq σ u,hσ]
  obtain ⟨z,_,_,_,hall⟩ := even_third_neighbour_of_degree_three G u (m u) t
    (hreg u) (hm u) hut htm.symm
  have hτyz : τ y=z := by
    rcases hall (τ y) hτy with he | he | he
    · exact (hτym he).elim
    · exact (hyt he).elim
    · exact he
  have hσtz : σ t=z := by
    rcases hall (σ t) (by simpa only [hσ] using σ.map_rel_iff.mpr hut) with he | he | he
    · exact (htm (σ.injective (he.trans hσm.symm))).elim
    · exact (hσt he).elim
    · exact he
  have hσty : σ t=τ y := hσtz.trans hτyz.symm
  refine ⟨τ.trans σ.symm,?_,?_⟩
  · change σ.symm (τ x)=u
    rw [hτ]
    exact (congrArg σ.symm hσ).symm.trans (σ.symm_apply_apply u)
  · change σ.symm (τ y)=t
    rw [← hσty]
    exact σ.symm_apply_apply t

#print axioms matching_local_swap_gives_complete_nonmatching_dart_orbit
end GillibertGeodesicDeletion
