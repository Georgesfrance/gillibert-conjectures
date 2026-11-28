import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-! SOURCE ONLY. Exact sums and strict dominance for a family with one
exceptional branch. The exceptional two counts need only have sum mu-1. -/
namespace GillibertFairTraversal
open scoped BigOperators

theorem sum_constant_off_one {E : Type} [Fintype E] [DecidableEq E]
    (f : E → ℕ) (v : E) (q : ℕ) (h : ∀ j, j ≠ v → f j = q) :
    (∑ j : E, f j) = (Fintype.card E - 1) * q + f v := by
  classical
  have he : (∑ j ∈ Finset.univ.erase v, f j) =
      (Fintype.card E - 1) * q := by
    calc
      _ = ∑ _j ∈ Finset.univ.erase v, q := by
        apply Finset.sum_congr rfl
        intro j hj
        exact h j (Finset.mem_erase.mp hj).1
      _ = _ := by simp
  calc
    _ = (∑ j ∈ Finset.univ.erase v, f j) + f v :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
    _ = _ := by rw [he]

theorem branch_counts_total_and_dominance
    {E : Type} [Fintype E] [DecidableEq E]
    (mu : ℕ) (hmu : 2 ≤ mu) (hc : 3 ≤ Fintype.card E)
    (A B : E → ℕ) (v : E)
    (hbranch : A v + B v = mu - 1)
    (hoff : ∀ j, j ≠ v → A j = mu ∧ B j = 0) :
    (∑ j : E, A j) + (∑ j : E, B j) = Fintype.card E * mu - 1 ∧
      (∑ j : E, B j) < ∑ j : E, A j := by
  have hA := sum_constant_off_one A v mu (fun j hj => (hoff j hj).1)
  have hB := sum_constant_off_one B v 0 (fun j hj => (hoff j hj).2)
  rw [hA,hB]
  simp only [mul_zero, zero_add]
  have hm : mu - 1 + 1 = mu := by omega
  have hc' : Fintype.card E - 1 + 1 = Fintype.card E := by omega
  have hprod : 1 ≤ Fintype.card E * mu := by nlinarith
  have hpred : Fintype.card E * mu - 1 + 1 = Fintype.card E * mu := by omega
  constructor <;> nlinarith

#print axioms sum_constant_off_one
#print axioms branch_counts_total_and_dominance
end GillibertFairTraversal
