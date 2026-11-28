import HaarAbelianOddTriangleContact

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem sum_in_six_differences_forces_cyclic_relation
    {A : Type*} [AddCommGroup A] (X Y : A)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hXX : X+X ≠ 0) (hYY : Y+Y ≠ 0)
    (hcase : X+Y = X ∨ X+Y = -X ∨ X+Y = Y ∨ X+Y = -Y ∨
      X+Y = X-Y ∨ X+Y = Y-X) :
    Y = -(X+X) ∨ X = -(Y+Y) := by
  rcases hcase with h | h | h | h | h | h
  · exact (hY (add_left_cancel (show X+Y = X+0 by simpa using h))).elim
  · left
    have hh := congrArg (fun z : A => z-X) h
    convert hh using 1 <;> abel
  · exact (hX (add_right_cancel (show X+Y = 0+Y by simpa using h))).elim
  · right
    have hh := congrArg (fun z : A => z-Y) h
    convert hh using 1 <;> abel
  · have he : Y = -Y := by
      have hh := congrArg (fun z : A => z-X) h
      convert hh using 1 <;> abel
    apply False.elim
    apply hYY
    calc
      Y+Y = -Y+Y := congrArg (fun z => z+Y) he
      _ = 0 := neg_add_cancel Y
  · have he : X = -X := by
      have hh := congrArg (fun z : A => z-Y) h
      convert hh using 1 <;> abel
    apply False.elim
    apply hXX
    calc
      X+X = -X+X := congrArg (fun z => z+X) he
      _ = 0 := neg_add_cancel X

theorem haar_neighbour_difference_double_ne_zero
    {A : Type*} [AddCommGroup A] (S : Set A)
    (hg : 5 ≤ (abelianHaarGraph S).girth) (b0 a0 x : A)
    (ha : a0-b0 ∈ S) (hx : x-b0 ∈ S) (hxa : x ≠ a0) :
    (x-a0)+(x-a0) ≠ 0 := by
  intro h2
  have hneg : x-a0 = -(x-a0) := by
    have hh := congrArg (fun z : A => z-(x-a0)) h2
    convert hh using 1 <;> abel
  have hst : a0-b0 ≠ x-b0 := by
    intro he
    have hh := congrArg (fun z => z+b0) he
    have hax : a0 = x := by simpa only [sub_add_cancel] using hh
    exact hxa hax.symm
  have he : (x-b0)-(a0-b0) = (a0-b0)-(x-b0) := by
    calc
      (x-b0)-(a0-b0) = x-a0 := by abel
      _ = -(x-a0) := hneg
      _ = (a0-b0)-(x-b0) := by abel
  obtain ⟨_,hxx⟩ := haar_nonzero_difference_representation_unique S hg ha hx hx ha hst he
  have hh := congrArg (fun z => z+b0) hxx
  exact hxa (by simpa only [sub_add_cancel] using hh)

theorem nonzero_difference_of_three_offset_points
    {A : Type*} [AddCommGroup A] (S : Set A) (s0 X Y d : A)
    (hS : ∀ s ∈ S,s = s0 ∨ s = s0+X ∨ s = s0+Y)
    (hd : d ∈ haarDifferenceSet S) :
    d = X ∨ d = -X ∨ d = Y ∨ d = -Y ∨ d = X-Y ∨ d = Y-X := by
  obtain ⟨hd0,s,hs,t,ht,he⟩ := hd
  rcases hS s hs with rfl | rfl | rfl
  · rcases hS t ht with rfl | rfl | rfl
    · exact (hd0 (by simpa only [sub_self] using he)).elim
    · exact Or.inr (Or.inl (by rw [he]; abel))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [he]; abel))))
  · rcases hS t ht with rfl | rfl | rfl
    · exact Or.inl (by rw [he]; abel)
    · exact (hd0 (he.trans (sub_self (s0+X)))).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [he]; abel)))))
  · rcases hS t ht with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by rw [he]; abel)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [he]; abel)))))
    · exact (hd0 (he.trans (sub_self (s0+Y)))).elim

/-- The exceptional contact forces the affine triple to be generated
by one difference. Every exclusion is derived from the real Haar girth. -/
theorem haar_exceptional_contact_forces_cyclic_relation
    {A : Type*} [AddCommGroup A] (S : Set A)
    (hg : 5 ≤ (abelianHaarGraph S).girth) (b0 a0 x y : A)
    (ha : a0-b0 ∈ S) (hx : x-b0 ∈ S) (hy : y-b0 ∈ S)
    (hxa : x ≠ a0) (hya : y ≠ a0)
    (hS : ∀ s ∈ S,s = a0-b0 ∨ s = x-b0 ∨ s = y-b0)
    (hadj : (leftBipartiteHalfSquare (abelianHaarGraph S)).Adj a0 (x+y-a0)) :
    y-a0 = -((x-a0)+(x-a0)) ∨ x-a0 = -((y-a0)+(y-a0)) := by
  have hSnorm : ∀ s ∈ S,s = a0-b0 ∨ s = (a0-b0)+(x-a0) ∨ s = (a0-b0)+(y-a0) := by
    intro s hs
    rcases hS s hs with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl (he.trans (by abel)))
    · exact Or.inr (Or.inr (he.trans (by abel)))
  have hdiff : (x-a0)+(y-a0) ∈ haarDifferenceSet S := by
    have hh := (haar_left_half_square_adj_iff S a0 (x+y-a0)).mp hadj
    convert hh.2 using 1; abel
  have hcases := nonzero_difference_of_three_offset_points S (a0-b0) (x-a0) (y-a0)
    ((x-a0)+(y-a0)) hSnorm hdiff
  exact sum_in_six_differences_forces_cyclic_relation (x-a0) (y-a0)
    (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hya)
    (haar_neighbour_difference_double_ne_zero S hg b0 a0 x ha hx hxa)
    (haar_neighbour_difference_double_ne_zero S hg b0 a0 y ha hy hya) hcases

#print axioms sum_in_six_differences_forces_cyclic_relation
#print axioms haar_neighbour_difference_double_ne_zero
#print axioms nonzero_difference_of_three_offset_points
#print axioms haar_exceptional_contact_forces_cyclic_relation
end GillibertGeodesicDeletion
