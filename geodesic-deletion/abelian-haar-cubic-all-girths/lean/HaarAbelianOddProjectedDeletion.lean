import HaarAbelianAffineShape
import HaarAbelianAffineTripleRobust
import HaarAbelianEvenDeletion
import BipartiteHalfSquareOddProjection
import BipartiteHalfSquareOddSurvival
import TwoEdgeRouteDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Both cases of the odd obstruction in the ACTUAL Haar half-square:
if the other triangle vertex survives it supplies a real bypass; if it
is removed, the derived affine triple supplies robust cyclic deletion. -/
theorem haar_odd_projected_complement_delete_pair_connected
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card = 3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth)
    (b0 a0 x y a' : A)
    (h : (abelianHaarGraph (S : Set A)).Adj (Sum.inr b0) (Sum.inl a0))
    (q : (abelianHaarGraph (S : Set A)).Walk (Sum.inl a0) (Sum.inl a'))
    (hp : (q.cons h).length = (abelianHaarGraph (S : Set A)).dist (Sum.inr b0) (Sum.inl a'))
    (hxS : x-b0 ∈ (S : Set A)) (hyS : y-b0 ∈ (S : Set A))
    (hxa : x ≠ a0) (hya : y ≠ a0)
    (hall : ∀ s ∈ (S : Set A),s = a0-b0 ∨ s = x-b0 ∨ s = y-b0)
    (r : (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).Walk a0 a')
    (hr : r.length = (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).dist a0 a')
    (hsupport : ∀ z,z ∈ r.support ↔ Sum.inl z ∈ (q.cons h).support)
    (hx : x ∉ r.support) (hy : y ∉ r.support) :
    (((leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).induce
      {z | z ∉ r.support}).deleteEdges {s((⟨x,hx⟩ : {z | z ∉ r.support}),⟨y,hy⟩)}).Connected := by
  classical
  have ha : a0-b0 ∈ (S : Set A) := h
  by_cases hw : x+y-a0 ∈ r.support
  · have hwp : Sum.inl (x+y-a0) ∈ (q.cons h).support := (hsupport _).mp hw
    have hstep := haar_removed_other_triangle_forces_half_square_step (S : Set A) hg
      b0 a0 x y a' h q hp hxS hyS hxa hwp
    have hrel := haar_exceptional_contact_forces_cyclic_relation (S : Set A) hg
      b0 a0 x y ha hxS hyS hxa hya hall hstep
    obtain ⟨g,hshape⟩ := haar_affine_shape_of_exceptional_relation (S : Set A)
      b0 a0 x y ha hxS hyS hall hrel
    exact haar_affine_triple_half_square_robust_deletion S hS hG hg (a0-b0) g hshape
      r hr ⟨x,hx⟩ ⟨y,hy⟩
  · let K := leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))
    let H := K.induce {z | z ∉ r.support}
    have hH : H.Connected :=
      (abelianHaarGraph_left_half_square_hasGeodesicDeletion S hS hG hg)
        r (r.isPath_of_length_eq_dist hr) hr
    obtain ⟨hxw,hyw⟩ := haar_other_triangle_edges (S : Set A) b0 a0 x y
      ha hxS hyS hxa hya
    have hXW : H.Adj ⟨x,hx⟩ ⟨x+y-a0,hw⟩ := hxw
    have hWY : H.Adj ⟨x+y-a0,hw⟩ ⟨y,hy⟩ := hyw.symm
    exact connected_delete_edge_of_two_edge_route H hH hXW hWY

#print axioms haar_odd_projected_complement_delete_pair_connected
end GillibertGeodesicDeletion
