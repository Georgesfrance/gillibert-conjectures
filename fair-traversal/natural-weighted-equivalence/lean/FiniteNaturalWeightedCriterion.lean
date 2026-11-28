import FiniteNaturalStrictSeparator

namespace GillibertFairTraversal
open scoped BigOperators

/- Draft exact finite criterion: natural weights suffice whenever target
and witness vectors all have the same coordinate mass. -/
theorem real_weighted_witnesses_of_natural_weighted_witnesses
    {E J : Type*} [Fintype E] [Fintype J]
    (x : E → ℚ) (y : J → E → ℚ)
    (hmass : ∀ j,(∑ e,y j e)=∑ e,x e)
    (hnat : ∀ z : E → ℕ,∃ j,(∑ e,(z e : ℚ)*x e)≤∑ e,(z e : ℚ)*y j e) :
    ∀ w : E → ℝ,∃ j,(∑ e,w e*(x e : ℝ))≤∑ e,w e*(y j e : ℝ) := by
  intro w
  by_contra hn
  have hstrict (j : J) :
      (∑ e,w e*(y j e : ℝ))<(∑ e,w e*(x e : ℝ)) := by
    apply lt_of_not_ge
    intro hj
    exact hn ⟨j,hj⟩
  obtain ⟨z,hz⟩ := exists_natural_strict_separator_of_equal_mass_real_separator
    x y hmass w hstrict
  obtain ⟨j,hj⟩ := hnat z
  exact (not_le_of_gt (hz j)) hj

theorem natural_weighted_witnesses_iff_real_weighted_witnesses
    {E J : Type*} [Fintype E] [Fintype J]
    (x : E → ℚ) (y : J → E → ℚ)
    (hmass : ∀ j,(∑ e,y j e)=∑ e,x e) :
    (∀ z : E → ℕ,∃ j,(∑ e,(z e : ℚ)*x e)≤∑ e,(z e : ℚ)*y j e) ↔
      ∀ w : E → ℝ,∃ j,(∑ e,w e*(x e : ℝ))≤∑ e,w e*(y j e : ℝ) := by
  constructor
  · exact real_weighted_witnesses_of_natural_weighted_witnesses x y hmass
  · intro hr z
    obtain ⟨j,hj⟩ := hr (fun e => (z e : ℝ))
    refine ⟨j,?_⟩
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast] using hj

#print axioms real_weighted_witnesses_of_natural_weighted_witnesses
#print axioms natural_weighted_witnesses_iff_real_weighted_witnesses
end GillibertFairTraversal
