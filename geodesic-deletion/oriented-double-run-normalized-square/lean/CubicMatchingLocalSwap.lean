import LocalStabilizerPropagation
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Any nontrivial stabilizer in a connected cubic VT graph with an
equivariant matching supplies movement of either nonmatching neighbour
at every root. The automorphism need not be the original witness. -/
theorem nontrivial_stabilizer_supplies_matching_local_swap
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x = y)
    (m : V → V) (hm : ∀ x, G.Adj x (m x))
    (heq : ∀ (σ : G ≃g G) x, m (σ x) = σ (m x))
    (φ : G ≃g G) (v w : V) (hv : φ v = v) (hw : φ w ≠ w)
    (u y : V) (huy : G.Adj u y) (hym : y ≠ m u) :
    ∃ σ : G ≃g G, σ u = u ∧ σ y ≠ y := by
  obtain ⟨σ,hσ,z,huz,hσz⟩ :=
    nontrivial_stabilizer_supplies_moved_neighbour G hG hVT φ v w hv hw u
  refine ⟨σ,hσ,?_⟩
  intro hσy
  have hσm : σ (m u) = m u := by rw [← heq σ u,hσ]
  have hzm : z ≠ m u := by
    intro he
    apply hσz
    simpa only [he] using hσm
  have hzy : z ≠ y := by
    intro he
    apply hσz
    simpa only [he] using hσy
  have hσzm : σ z ≠ m u := by
    intro he
    exact hzm (σ.injective (he.trans hσm.symm))
  have hσzy : σ z ≠ y := by
    intro he
    exact hzy (σ.injective (he.trans hσy.symm))
  have hσuz : G.Adj u (σ z) := by
    simpa only [hσ] using σ.map_rel_iff.mpr huz
  let S : Finset V := {m u,y,z,σ z}
  have hcard : S.card = 4 := by
    simp [S,hym.symm,hzm.symm,hzy.symm,hσzm.symm,hσzy.symm,hσz.symm]
  have hsub : S ⊆ G.neighborFinset u := by
    intro a ha
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (hm u)
    · exact (G.mem_neighborFinset _ _).mpr huy
    · exact (G.mem_neighborFinset _ _).mpr huz
    · exact (G.mem_neighborFinset _ _).mpr hσuz
  have hle : 4 ≤ 3 := by
    simpa only [hcard,SimpleGraph.card_neighborFinset_eq_degree,hreg] using Finset.card_le_card hsub
  exact (by decide : ¬ (4 ≤ 3)) hle

#print axioms nontrivial_stabilizer_supplies_matching_local_swap
end GillibertGeodesicDeletion
