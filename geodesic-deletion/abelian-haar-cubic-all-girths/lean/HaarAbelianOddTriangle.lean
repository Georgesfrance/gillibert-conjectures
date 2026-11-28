import HaarAbelianHalfSquareModel

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The other triangle in an abelian Haar half-square is constructed
from actual Haar edges, without an assumed local bypass. -/
theorem haar_other_triangle_edges
    {A : Type*} [AddCommGroup A] (S : Set A) (b0 a0 x y : A)
    (ha : a0-b0 ∈ S) (hx : x-b0 ∈ S) (hy : y-b0 ∈ S)
    (hxa : x ≠ a0) (hya : y ≠ a0) :
    (leftBipartiteHalfSquare (abelianHaarGraph S)).Adj x (x+y-a0) ∧
      (leftBipartiteHalfSquare (abelianHaarGraph S)).Adj y (x+y-a0) := by
  have hxw : x ≠ x+y-a0 := by
    intro he
    exact hya (add_left_cancel (sub_eq_iff_eq_add.mp he.symm))
  have hyw : y ≠ x+y-a0 := by
    intro he
    have hh : x+y = y+a0 := sub_eq_iff_eq_add.mp he.symm
    exact hxa (add_right_cancel (hh.trans (add_comm y a0)))
  constructor
  · refine ⟨hxw,x-a0+b0,?_,?_⟩
    · change x-(x-a0+b0) ∈ S
      have he : x-(x-a0+b0) = a0-b0 := by abel
      rw [he]
      exact ha
    · change (x+y-a0)-(x-a0+b0) ∈ S
      have he : (x+y-a0)-(x-a0+b0) = y-b0 := by abel
      rw [he]
      exact hy
  · refine ⟨hyw,y-a0+b0,?_,?_⟩
    · change y-(y-a0+b0) ∈ S
      have he : y-(y-a0+b0) = a0-b0 := by abel
      rw [he]
      exact ha
    · change (x+y-a0)-(y-a0+b0) ∈ S
      have he : (x+y-a0)-(y-a0+b0) = x-b0 := by abel
      rw [he]
      exact hx

/-- Absence of four-cycles keeps the other triangle away from the
initial left neighbour. This is derived through actual difference uniqueness. -/
theorem haar_other_triangle_vertex_ne_initial
    {A : Type*} [AddCommGroup A] (S : Set A)
    (hg : 5 ≤ (abelianHaarGraph S).girth) (b0 a0 x y : A)
    (ha : a0-b0 ∈ S) (hx : x-b0 ∈ S) (hy : y-b0 ∈ S)
    (hxa : x ≠ a0) : x+y-a0 ≠ a0 := by
  intro hw
  have hxval : x = a0+a0-y := eq_sub_of_add_eq (sub_eq_iff_eq_add.mp hw)
  have hst : a0-b0 ≠ x-b0 := by
    intro he
    have hh := congrArg (fun z => z+b0) he
    have hh' : a0=x := by simpa only [sub_add_cancel] using hh
    exact hxa hh'.symm
  have he : (x-b0)-(a0-b0) = (a0-b0)-(y-b0) := by
    rw [hxval]
    abel
  obtain ⟨_,hxx⟩ := haar_nonzero_difference_representation_unique S hg ha hx hy ha hst he
  have hh := congrArg (fun z => z+b0) hxx
  exact hxa (by simpa only [sub_add_cancel] using hh)

/-- The other triangle vertex has an actual three-edge route from the
removed right endpoint. This is the distance input for the exceptional case. -/
theorem haar_other_triangle_vertex_dist_le_three
    {A : Type*} [AddCommGroup A] (S : Set A) (b0 a0 x y : A)
    (ha : a0-b0 ∈ S) (hx : x-b0 ∈ S) (hy : y-b0 ∈ S) :
    (abelianHaarGraph S).dist (Sum.inr b0) (Sum.inl (x+y-a0)) ≤ 3 := by
  let G := abelianHaarGraph S
  have h1 : G.Adj (Sum.inr b0) (Sum.inl x) := hx
  have h2 : G.Adj (Sum.inl x) (Sum.inr (x-a0+b0)) := by
    change x-(x-a0+b0) ∈ S
    have he : x-(x-a0+b0) = a0-b0 := by abel
    rw [he]
    exact ha
  have h3 : G.Adj (Sum.inr (x-a0+b0)) (Sum.inl (x+y-a0)) := by
    change (x+y-a0)-(x-a0+b0) ∈ S
    have he : (x+y-a0)-(x-a0+b0) = y-b0 := by abel
    rw [he]
    exact hy
  let q := (h3.toWalk.cons h2).cons h1
  have hh := G.dist_le q
  simpa only [q,Walk.length_cons,Walk.length_nil] using hh

#print axioms haar_other_triangle_edges
#print axioms haar_other_triangle_vertex_ne_initial
#print axioms haar_other_triangle_vertex_dist_le_three
end GillibertGeodesicDeletion
