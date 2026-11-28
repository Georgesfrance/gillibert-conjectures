import ResidualPermutationWalk
import ResidualRowMean
import DeletedPortResidualMean

/-!
Locally certified. The unsplit-clique estimate needed by BOTH
global charging paths: an actual Hamiltonian path with two prescribed
distinct endpoints has weight at least the common row sum. In fact only
the middle-vertex row sums are needed. No transitivity or sign premise.
The Option coordinates will subsequently be transported to arbitrary ports.
-/

namespace GillibertFairTraversal.FixedEndpointConstantRow
open SimpleGraph TwoValueFreeGain IntrinsicTwoValueGain
open PermutationEndpointAverage ResidualRowMean ResidualPermutationWalk

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem middle_row_balance (w : Sym2 (Ports I) → ℝ) (D : ℝ)
    (hrow : ∀ i : I, rowWeight w (some (some i)) = D) (i : I) :
    w s(none,some (some i)) + w s(some (some i),some none) +
      (∑ j : {j : I // j ≠ i}, w s(some (some i),some (some j.1))) = D := by
  have hr := DeletedPortResidualMean.rowWeight_add_diag w (some (some i))
  rw [hrow i] at hr
  simp only [Fintype.sum_option] at hr
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun j : I => w s(some (some i),some (some j))) i] at hr
  have hs : w s(some (some i),none) = w s(none,some (some i)) :=
    congrArg w Sym2.eq_swap
  rw [hs] at hr
  linarith

/-- The exact average of the genuine fixed-endpoint Hamiltonian paths is D. -/
theorem actual_fixed_endpoint_mean
    (m : ℕ) (e : Fin (m + 1) ≃ I) (w : Sym2 (Ports I) → ℝ) (D : ℝ)
    (hrow : ∀ i : I, rowWeight w (some (some i)) = D) :
    (∑ σ : Equiv.Perm I, walkWeight w (sequenceWalk m e σ)) =
      (Fintype.card (Equiv.Perm I) : ℝ) * D := by
  simp_rw [sequenceWalk_weight]
  have hmean := permutationCost_mean m e
    (fun i => w s(none,some (some i)))
    (fun i => w s(some (some i),some none))
    (fun _ => (0 : ℝ))
    (fun i j => w s(some (some i),some (some j))) D D
    (fun i => by simpa only [zero_add] using middle_row_balance w D hrow i)
    (by simp)
  simpa only [sub_self, zero_div, add_zero] using hmean

/-- A real fixed-endpoint Hamiltonian walk, not a fractional edge profile. -/
theorem exists_actual_fixed_endpoint_path_ge_row
    (m : ℕ) (e : Fin (m + 1) ≃ I) (w : Sym2 (Ports I) → ℝ) (D : ℝ)
    (hrow : ∀ i : I, rowWeight w (some (some i)) = D) :
    ∃ p : (⊤ : SimpleGraph (Ports I)).Walk none (some none),
      p.IsHamiltonian ∧ D ≤ walkWeight w p := by
  obtain ⟨σ,hσ⟩ := exists_permutationCost_ge_mean m e
    (fun i => w s(none,some (some i)))
    (fun i => w s(some (some i),some none))
    (fun _ => (0 : ℝ))
    (fun i j => w s(some (some i),some (some j))) D D
    (fun i => by simpa only [zero_add] using middle_row_balance w D hrow i)
    (by simp)
  refine ⟨sequenceWalk m e σ,sequenceWalk_hamiltonian m e σ,?_⟩
  rw [sequenceWalk_weight]
  simpa only [sub_self, zero_div, add_zero] using hσ

end GillibertFairTraversal.FixedEndpointConstantRow

#print axioms GillibertFairTraversal.FixedEndpointConstantRow.actual_fixed_endpoint_mean
#print axioms GillibertFairTraversal.FixedEndpointConstantRow.exists_actual_fixed_endpoint_path_ge_row
