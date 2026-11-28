import PermutationEndpointAverage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Locally certified row-sum algebra and exact permutation mean.
The functions describe a deleted port s, fixed endpoints r,t, and middle
ports I. A later bridge identifies the sequence cost with an actual Walk.
-/

namespace GillibertFairTraversal.ResidualRowMean

open PermutationEndpointAverage

variable {I : Type*} [Fintype I] [DecidableEq I]

def pairSigmaEquiv : DistinctPair I ≃ (Σ i : I, {j : I // j ≠ i}) where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2.symm⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_pairs_eq_rows (wi : I → I → ℝ) :
    (∑ p : DistinctPair I, wi p.1.1 p.1.2) =
      ∑ i : I, ∑ j : {j : I // j ≠ i}, wi i j.1 := by
  calc
    _ = ∑ p : (Σ i : I, {j : I // j ≠ i}), wi p.1 p.2.1 := by
      apply Fintype.sum_equiv pairSigmaEquiv
      intro p
      rfl
    _ = _ := Fintype.sum_sigma _

/-- Only the deleted row and the middle rows are needed for this algebra.
The endpoint rows themselves need not be assumed separately. -/
theorem residual_aggregate
    (wr wt ws : I → ℝ) (wi : I → I → ℝ) (D B : ℝ)
    (hrows : ∀ i, ws i + wr i + wt i +
      (∑ j : {j : I // j ≠ i}, wi i j.1) = D)
    (hdeleted : (∑ i : I, ws i) + B = D) :
    ((∑ i : I, wr i) + (∑ i : I, wt i) + ∑ p : DistinctPair I, wi p.1.1 p.1.2) =
      ((Fintype.card I : ℝ) - 1) * D + B := by
  have hs : (∑ i : I, (ws i + wr i + wt i +
      (∑ j : {j : I // j ≠ i}, wi i j.1))) = (Fintype.card I : ℝ) * D := by
    simp only [hrows, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_pairs_eq_rows]
  simp only [Finset.sum_add_distrib] at hs
  linarith

/-- Exact finite average after deleting s and fixing the two residual endpoints.
The middle cardinal is m+1, so the original complete clique has m+4 ports. -/
theorem permutationCost_mean
    (m : ℕ) (e : Fin (m + 1) ≃ I)
    (wr wt ws : I → ℝ) (wi : I → I → ℝ) (D B : ℝ)
    (hrows : ∀ i, ws i + wr i + wt i +
      (∑ j : {j : I // j ≠ i}, wi i j.1) = D)
    (hdeleted : (∑ i : I, ws i) + B = D) :
    (∑ σ : Equiv.Perm I, permutationCost m e wr wt wi σ) =
      (Fintype.card (Equiv.Perm I) : ℝ) *
        (D + (B - D) / ((m + 1 : ℕ) : ℝ)) := by
  have hcard : Fintype.card I = m + 1 := by simpa using Fintype.card_congr e.symm
  have hcost := permutationCost_sum m e wr wt wi
  rw [residual_aggregate wr wt ws wi D B hrows hdeleted, hcard] at hcost
  have hk : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  apply mul_left_cancel₀ hk
  calc
    _ = (Fintype.card (Equiv.Perm I) : ℝ) *
        ((((m + 1 : ℕ) : ℝ) - 1) * D + B) := hcost
    _ = _ := by field_simp; ring

/-- At least one actual permutation sequence reaches the exact mean. -/
theorem exists_permutationCost_ge_mean
    (m : ℕ) (e : Fin (m + 1) ≃ I)
    (wr wt ws : I → ℝ) (wi : I → I → ℝ) (D B : ℝ)
    (hrows : ∀ i, ws i + wr i + wt i +
      (∑ j : {j : I // j ≠ i}, wi i j.1) = D)
    (hdeleted : (∑ i : I, ws i) + B = D) :
    ∃ σ : Equiv.Perm I,
      D + (B - D) / ((m + 1 : ℕ) : ℝ) ≤ permutationCost m e wr wt wi σ := by
  classical
  let T := D + (B - D) / ((m + 1 : ℕ) : ℝ)
  by_contra hnone
  have hlt (σ : Equiv.Perm I) : permutationCost m e wr wt wi σ < T := by
    by_contra h
    exact hnone ⟨σ, le_of_not_gt h⟩
  have hs : (∑ σ : Equiv.Perm I, permutationCost m e wr wt wi σ) <
      ∑ _σ : Equiv.Perm I, T := by
    apply Finset.sum_lt_sum
    · intro σ hσ
      exact (hlt σ).le
    · exact ⟨1, Finset.mem_univ _, hlt 1⟩
  have hmean := permutationCost_mean m e wr wt ws wi D B hrows hdeleted
  rw [hmean] at hs
  have hbad : (Fintype.card (Equiv.Perm I) : ℝ) * T <
      (Fintype.card (Equiv.Perm I) : ℝ) * T := by
    simpa only [T, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
  exact (lt_irrefl _) hbad

end GillibertFairTraversal.ResidualRowMean

#print axioms GillibertFairTraversal.ResidualRowMean.permutationCost_mean
#print axioms GillibertFairTraversal.ResidualRowMean.exists_permutationCost_ge_mean
