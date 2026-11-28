import HaarAbelianGeodesicDeletion
import HaarAbelianVertexTransitive
import CubicGirthFourGeodesicDeletion
import CubicOddGirthGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- All finite connected cubic abelian Haar graphs satisfy full geodesic
deletion, with no girth restriction. The small-girth cases use the already
checked general cubic VT classes. Source only until its own successful check. -/
theorem hasGeodesicDeletion_abelianHaarGraph
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card = 3)
    (hG : (abelianHaarGraph (S : Set A)).Connected) :
    HasGeodesicDeletion (abelianHaarGraph (S : Set A)) := by
  classical
  let G := abelianHaarGraph (S : Set A)
  have hreg : ∀ x,G.degree x = 3 := fun x => (abelianHaarGraph_degree_eq_card S x).trans hS
  have hVT : ∀ x y,∃ φ : G ≃g G,φ x = y := abelianHaarGraph_vertexTransitive (S : Set A)
  have hacyc : ¬ G.IsAcyclic := by
    obtain ⟨u⟩ := hG.nonempty
    let : Nontrivial (A ⊕ A) := SimpleGraph.nontrivial_of_degree_ne_zero
      (G := G) (v := u) (by rw [hreg u]; decide)
    intro ha
    have ht : G.IsTree := { connected := hG, isAcyclic := ha }
    obtain ⟨w,hw⟩ := ht.exists_vert_degree_one_of_nontrivial
    have hh := hreg w
    omega
  have hthree : 3 ≤ G.girth := G.three_le_girth hacyc
  intro u v p hpath hp
  by_cases hg : 5 ≤ G.girth
  · exact hasGeodesicDeletion_abelianHaarGraph_of_girth_ge_five S hS hG hg p hpath hp
  · have hsmall : G.girth = 3 ∨ G.girth = 4 := by omega
    rcases hsmall with hg3 | hg4
    · exact hasGeodesicDeletion_of_cubic_vertex_transitive_odd_girth G hG hreg hVT
        (by rw [hg3]; decide) p hpath hp
    · exact hasGeodesicDeletion_of_cubic_vertex_transitive_girth_four G hG hreg hVT hg4 p hpath hp

#print axioms hasGeodesicDeletion_abelianHaarGraph
end GillibertGeodesicDeletion
