import FiniteOrthantNaturalMix
import Mathlib.Tactic.Ring

/-! SOURCE ONLY. Natural mixtures balancing two actual count functions.
The strict orthants are derived by the graph adapter, not assumed by
the final graph theorem. No linear-programming witness is supplied. -/
namespace GillibertFairTraversal
open scoped BigOperators

theorem exists_natural_balanced_counts
    {E : Type} [Fintype E]
    (A B : (E → Bool) → E → ℕ) (T : ℕ)
    (htotal : ∀ s e, A s e + B s e = T)
    (hfalse : ∀ s e, s e = false → B s e < A s e)
    (htrue : ∀ s e, s e = true → A s e < B s e) :
    ∃ (I : Type) (hI : Fintype I) (s : I → E → Bool) (w : I → ℕ) (D : ℕ),
      letI := hI
      0 < D ∧ (∑ i : I, w i) = D ∧
        (∀ e, (∑ i : I, w i * A (s i) e) = ∑ i : I, w i * B (s i) e) ∧
        (∀ e, (∑ i : I, w i * A (s i) e) +
          (∑ i : I, w i * B (s i) e) = D * T) := by
  classical
  let v : (E → Bool) → E → ℚ := fun s e => (A s e : ℚ) - (B s e : ℚ)
  have hp : ∀ s e, s e = false → 0 < v s e := by
    intro s e hs
    dsimp [v]
    exact sub_pos.mpr (by exact_mod_cast hfalse s e hs)
  have hn : ∀ s e, s e = true → v s e < 0 := by
    intro s e hs
    dsimp [v]
    exact sub_neg.mpr (by exact_mod_cast htrue s e hs)
  obtain ⟨I,hI,s,w,hw,hzero⟩ :=
    exists_indexed_natural_mix_of_strict_orthants v hp hn
  letI : Fintype I := hI
  refine ⟨I,hI,s,w,∑ i : I, w i,hw,rfl,?_,?_⟩
  · intro e
    have hz := hzero e
    have heq : (∑ i : I, (w i : ℚ) * (A (s i) e : ℚ)) =
        ∑ i : I, (w i : ℚ) * (B (s i) e : ℚ) := by
      apply sub_eq_zero.mp
      simpa only [v, mul_sub, Finset.sum_sub_distrib] using hz
    exact_mod_cast heq
  · intro e
    calc
      _ = ∑ i : I, w i * (A (s i) e + B (s i) e) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = ∑ i : I, w i * T := by simp_rw [htotal]
      _ = (∑ i : I, w i) * T := by rw [Finset.sum_mul]

#print axioms exists_natural_balanced_counts
end GillibertFairTraversal
