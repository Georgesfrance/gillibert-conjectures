import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! SOURCE ONLY until checked. Exact common positive natural denominator
for an arbitrary finite family of nonnegative rational coefficients. -/

namespace GillibertFairTraversal

theorem exists_common_natural_denominator
    {I : Type*} [Fintype I] (x : I → ℚ) (hx : ∀ i, 0 ≤ x i) :
    ∃ M : ℕ, 0 < M ∧ ∃ n : I → ℕ, ∀ i, (n i : ℚ) = (M : ℚ) * x i := by
  classical
  let d : I → ℕ := fun i => (x i).den
  let M := ∏ i : I, d i
  let n : I → ℕ := fun i => (x i).num.toNat * ∏ j ∈ Finset.univ.erase i, d j
  have hMne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (x i).den_ne_zero)
  have hM : 0 < M := Nat.pos_of_ne_zero hMne
  refine ⟨M,hM,n,?_⟩
  intro i
  have hnum : (0 : ℤ) ≤ (x i).num := Rat.num_nonneg.mpr (hx i)
  have hcast : ((x i).num.toNat : ℚ) = ((x i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hd : (d i : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
  have hprod : M = (∏ j ∈ Finset.univ.erase i, d j) * d i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  change (((x i).num.toNat * ∏ j ∈ Finset.univ.erase i, d j : ℕ) : ℚ) = _
  rw [Nat.cast_mul, hcast, hprod, Nat.cast_mul]
  conv_rhs => rw [← (x i).num_div_den]
  change _ = _ * (d i : ℚ) * (((x i).num : ℚ) / (d i : ℚ))
  field_simp [hd]

#print axioms exists_common_natural_denominator
end GillibertFairTraversal
