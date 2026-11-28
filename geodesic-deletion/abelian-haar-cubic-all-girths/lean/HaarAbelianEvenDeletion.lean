import HaarAbelianCubicDegree
import BipartiteHalfSquareEvenDeletion
import AbelianAuxiliary

namespace GillibertGeodesicDeletion
open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- Connected cubic abelian Haar graphs of girth at least five have a
half-square satisfying the complete geodesic-deletion property. -/
theorem abelianHaarGraph_left_half_square_hasGeodesicDeletion
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card=3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth) :
    HasGeodesicDeletion (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))) := by
  classical
  rw [haar_left_half_square_eq_addCayley]
  apply hasGeodesicDeletion_addCayley_of_degree_ge_six
  · rw [← haar_left_half_square_eq_addCayley]
    exact haar_left_half_square_connected (S : Set A) hG
  · intro a
    have he := congrArg (fun J : SimpleGraph A => Nat.card (J.neighborSet a))
      (haar_left_half_square_eq_addCayley (S : Set A))
    simp only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] at he
    exact le_of_eq ((haar_left_half_square_degree_six S hS hg a).symm.trans he)

/-- The even left-to-left case for the actual Haar model, with every
auxiliary degree and half-square connectivity hypothesis discharged. -/
theorem abelianHaarGraph_even_left_geodesic_complement_connected
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card=3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth)
    {a a' : A} (p : (abelianHaarGraph (S : Set A)).Walk (Sum.inl a) (Sum.inl a'))
    (hp : p.length=(abelianHaarGraph (S : Set A)).dist (Sum.inl a) (Sum.inl a'))
    (k : ℕ) (hlen : p.length=2*k) :
    ((abelianHaarGraph (S : Set A)).induce {z | z∉p.support}).Connected := by
  classical
  apply even_geodesic_complement_connected_of_half_square_geodesic_deletion
    (abelianHaarGraph (S : Set A))
    (abelianHaarGraph_no_left_edges (S : Set A))
    (abelianHaarGraph_no_right_edges (S : Set A))
    (fun b => (abelianHaarGraph_right_degree S b).trans hS) hg
    (abelianHaarGraph_left_half_square_hasGeodesicDeletion S hS hG hg) p hp k hlen

#print axioms abelianHaarGraph_left_half_square_hasGeodesicDeletion
#print axioms abelianHaarGraph_even_left_geodesic_complement_connected
end GillibertGeodesicDeletion
