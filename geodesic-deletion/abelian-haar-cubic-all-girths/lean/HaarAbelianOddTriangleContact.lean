import HaarAbelianOddTriangle
import BipartiteHalfSquareMetric

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- If the other triangle vertex is removed by the odd geodesic, it is
forced to be a half-square neighbour of the initial left neighbour.
No uncontrolled projection order is assumed. -/
theorem haar_removed_other_triangle_forces_half_square_step
    {A : Type*} [AddCommGroup A] (S : Set A)
    (hg : 5 ≤ (abelianHaarGraph S).girth)
    (b0 a0 x y a' : A)
    (h : (abelianHaarGraph S).Adj (Sum.inr b0) (Sum.inl a0))
    (q : (abelianHaarGraph S).Walk (Sum.inl a0) (Sum.inl a'))
    (hp : (q.cons h).length = (abelianHaarGraph S).dist (Sum.inr b0) (Sum.inl a'))
    (hx : x-b0 ∈ S) (hy : y-b0 ∈ S) (hxa : x ≠ a0)
    (hw : Sum.inl (x+y-a0) ∈ (q.cons h).support) :
    (leftBipartiteHalfSquare (abelianHaarGraph S)).Adj a0 (x+y-a0) := by
  classical
  let G := abelianHaarGraph S
  have ha : a0-b0 ∈ S := h
  have hqgeo : q.length = (abelianHaarGraph S).dist (Sum.inl a0) (Sum.inl a') := by
    obtain ⟨s,hs⟩ := q.reachable.exists_walk_length_eq_dist
    have hshort := (abelianHaarGraph S).dist_le (s.cons h)
    have hlong := (abelianHaarGraph S).dist_le q
    simp only [Walk.length_cons] at hp hshort
    omega
  have hwq : Sum.inl (x+y-a0) ∈ q.support := by
    simpa only [Walk.support_cons,List.mem_cons,Sum.inl_ne_inr,false_or] using hw
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hwq
  have hd := geodesic_dist_getVert q hqgeo 0 i (by omega) hil
  have hdleft : (abelianHaarGraph S).dist (Sum.inl a0) (Sum.inl (x+y-a0)) = i := by
    simpa only [Walk.getVert_zero,hi,Nat.dist_zero_left] using hd
  have hdroot := geodesic_dist_getVert (q.cons h) hp 0 (i+1) (by omega) (by
    simp only [Walk.length_cons]
    omega)
  have hdroot' : (abelianHaarGraph S).dist (Sum.inr b0) (Sum.inl (x+y-a0)) = i+1 := by
    simpa only [Walk.getVert_zero,Walk.getVert_cons_succ,hi,Nat.dist_zero_left] using hdroot
  have hthree := haar_other_triangle_vertex_dist_le_three S b0 a0 x y ha hx hy
  have hdle : (abelianHaarGraph S).dist (Sum.inl a0) (Sum.inl (x+y-a0)) ≤ 2 := by
    change (abelianHaarGraph S).dist (Sum.inr b0) (Sum.inl (x+y-a0)) ≤ 3 at hthree
    omega
  have hne : a0 ≠ x+y-a0 := (haar_other_triangle_vertex_ne_initial S hg b0 a0 x y ha hx hy hxa).symm
  exact left_half_square_adj_of_dist_le_two G (abelianHaarGraph_no_left_edges S)
    (q.takeUntil _ hwq).reachable hdle hne

#print axioms haar_removed_other_triangle_forces_half_square_step
end GillibertGeodesicDeletion
