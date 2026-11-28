import ResidualPermutationWalk
import ResidualRowMean
import IntrinsicTwoValueFreeGain

/-!
Locally certified exact row-constant residual mean with actual Hamiltonian Walks.
Full ports are Option (Option (Option I)): the deleted port is none, the
prescribed residual endpoints are some none and some (some none), and
some (some (some i)) are the middle ports. There are m+4 full ports.
-/

namespace GillibertFairTraversal.DeletedPortResidualMean

open SimpleGraph TwoValueFreeGain IntrinsicTwoValueGain
open PermutationEndpointAverage ResidualRowMean ResidualPermutationWalk

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev FullPorts (I : Type*) := Option (Option (Option I))

def middle (i : I) : FullPorts I := some (some (some i))

def residualWeight (w : Sym2 (FullPorts I) → ℝ) : Sym2 (Ports I) → ℝ :=
  fun e => w (e.map Option.some)

theorem rowWeight_add_diag {R : Type*} [Fintype R] [DecidableEq R]
    (w : Sym2 R → ℝ) (u : R) :
    rowWeight w u + w s(u,u) = ∑ v : R, w s(u,v) := by
  exact Finset.sum_erase_add Finset.univ (fun v => w s(u,v)) (Finset.mem_univ u)

/-- Constant full rows imply precisely the middle/deleted row balance
used by the permutation average, with no assumptions on signs. -/
theorem full_row_balances
    (w : Sym2 (FullPorts I) → ℝ) (D : ℝ)
    (hrows : ∀ u, rowWeight w u = D) :
    (∀ i : I,
      w s(none,middle i) + w s(some none,middle i) +
        w s(middle i,some (some none)) +
          (∑ j : {j : I // j ≠ i}, w s(middle i,middle j.1)) = D) ∧
    ((∑ i : I, w s(none,middle i)) +
      (w s(none,some none) + w s(none,some (some none))) = D) := by
  constructor
  · intro i
    have hr := rowWeight_add_diag w (middle i)
    rw [hrows] at hr
    simp only [Fintype.sum_option] at hr
    change D + w s(middle i,middle i) = w s(middle i,none) +
      (w s(middle i,some none) + (w s(middle i,some (some none)) +
        ∑ j : I, w s(middle i,middle j))) at hr
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun j : I => w s(middle i,middle j)) i] at hr
    have h₁ : w s(middle i,none) = w s(none,middle i) := congrArg w Sym2.eq_swap
    have h₂ : w s(middle i,some none) = w s(some none,middle i) := congrArg w Sym2.eq_swap
    rw [h₁, h₂] at hr
    linarith
  · have hr := rowWeight_add_diag w (none : FullPorts I)
    rw [hrows] at hr
    simp only [Fintype.sum_option] at hr
    simp only [middle]
    linarith

/-- Exact mean of genuine endpoint-fixed residual Hamiltonian paths.
The denominator m+1 is d-3; m=0 is the unique-middle d=4 case. -/
theorem actual_residual_mean
    (m : ℕ) (e : Fin (m + 1) ≃ I)
    (w : Sym2 (FullPorts I) → ℝ) (D : ℝ)
    (hrows : ∀ u, rowWeight w u = D) :
    (∑ σ : Equiv.Perm I, walkWeight (residualWeight w) (sequenceWalk m e σ)) =
      (Fintype.card (Equiv.Perm I) : ℝ) *
        (D + (w s(none,some none) + w s(none,some (some none)) - D) /
          ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨hmid, hdeleted⟩ := full_row_balances w D hrows
  simp_rw [sequenceWalk_weight]
  simp only [residualWeight, Sym2.map_mk]
  exact permutationCost_mean m e
    (fun i => w s(some none,middle i))
    (fun i => w s(middle i,some (some none)))
    (fun i => w s(none,middle i))
    (fun i j => w s(middle i,middle j)) D
    (w s(none,some none) + w s(none,some (some none))) hmid hdeleted

/-- An actual residual Hamiltonian path attains the exact row-sum mean. -/
theorem exists_actual_residual_path_ge_mean
    (m : ℕ) (e : Fin (m + 1) ≃ I)
    (w : Sym2 (FullPorts I) → ℝ) (D : ℝ)
    (hrows : ∀ u, rowWeight w u = D) :
    ∃ p : (⊤ : SimpleGraph (Ports I)).Walk none (some none), p.IsHamiltonian ∧
      D + (w s(none,some none) + w s(none,some (some none)) - D) /
        ((m + 1 : ℕ) : ℝ) ≤ walkWeight (residualWeight w) p := by
  obtain ⟨hmid, hdeleted⟩ := full_row_balances w D hrows
  obtain ⟨σ, hσ⟩ := exists_permutationCost_ge_mean m e
    (fun i => w s(some none,middle i))
    (fun i => w s(middle i,some (some none)))
    (fun i => w s(none,middle i))
    (fun i j => w s(middle i,middle j)) D
    (w s(none,some none) + w s(none,some (some none))) hmid hdeleted
  refine ⟨sequenceWalk m e σ, sequenceWalk_hamiltonian m e σ, ?_⟩
  simpa only [sequenceWalk_weight, residualWeight, Sym2.map_mk, middle] using hσ

end GillibertFairTraversal.DeletedPortResidualMean

#print axioms GillibertFairTraversal.DeletedPortResidualMean.actual_residual_mean
#print axioms GillibertFairTraversal.DeletedPortResidualMean.exists_actual_residual_path_ge_mean
