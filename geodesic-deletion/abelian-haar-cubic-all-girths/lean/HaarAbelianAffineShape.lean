import HaarAbelianExceptionalRelation

namespace GillibertGeodesicDeletion

/-- The relation forced by the removed other-triangle vertex gives the
ACTUAL affine connection triple, in either ordering of the two neighbours. -/
theorem haar_affine_shape_of_exceptional_relation
    {A : Type*} [AddCommGroup A] (S : Set A) (b0 a0 x y : A)
    (ha : a0-b0 ∈ S) (hx : x-b0 ∈ S) (hy : y-b0 ∈ S)
    (hall : ∀ s ∈ S,s = a0-b0 ∨ s = x-b0 ∨ s = y-b0)
    (hrel : y-a0 = -((x-a0)+(x-a0)) ∨ x-a0 = -((y-a0)+(y-a0))) :
    ∃ g : A,S = {a0-b0,(a0-b0)+g,(a0-b0)-g-g} := by
  have hfull : S = {a0-b0,x-b0,y-b0} := by
    ext s
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · exact hall s
    · rintro (rfl | rfl | rfl)
      · exact ha
      · exact hx
      · exact hy
  rcases hrel with hrel | hrel
  · have heX : x-b0 = (a0-b0)+(x-a0) := by abel
    have heY : y-b0 = (a0-b0)-(x-a0)-(x-a0) := by
      calc
        y-b0 = (a0-b0)+(y-a0) := by abel
        _ = (a0-b0)+(-((x-a0)+(x-a0))) := by rw [hrel]
        _ = (a0-b0)-(x-a0)-(x-a0) := by abel
    refine ⟨x-a0,?_⟩
    simpa only [heX,heY] using hfull
  · have heY : y-b0 = (a0-b0)+(y-a0) := by abel
    have heX : x-b0 = (a0-b0)-(y-a0)-(y-a0) := by
      calc
        x-b0 = (a0-b0)+(x-a0) := by abel
        _ = (a0-b0)+(-((y-a0)+(y-a0))) := by rw [hrel]
        _ = (a0-b0)-(y-a0)-(y-a0) := by abel
    refine ⟨y-a0,?_⟩
    rw [hfull,heX,heY]
    ext z
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto

#print axioms haar_affine_shape_of_exceptional_relation
end GillibertGeodesicDeletion
