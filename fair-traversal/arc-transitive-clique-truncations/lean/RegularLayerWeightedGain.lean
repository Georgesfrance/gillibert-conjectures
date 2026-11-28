import RegularLayerChain
import TwoValueWeightedFreeGain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Locally certified weighted assembly of a finite regular-layer decomposition.
The intrinsic finite threshold decomposition remains a separate final step.
-/

namespace GillibertFairTraversal.RegularLayerWeightedGain

open SimpleGraph TwoValueFreeGain RegularLayerChain

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem layerCount_cons (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b z : V} (hab : (⊤ : SimpleGraph V).Adj a b)
    (p : (⊤ : SimpleGraph V).Walk b z) :
    layerCount H (Walk.cons hab p) =
      layerCount H p + (if H.Adj a b then 1 else 0) := by
  by_cases h : H.Adj a b <;> simp [layerCount, Walk.edges_cons, h]

omit [Fintype V] [DecidableEq V] in
/-- Exact real weight identity for any finite nonnegative layer decomposition. -/
theorem walkWeight_eq_regular_layer_sum
    (n : ℕ) (Gs : ℕ → SimpleGraph V) [hdec : ∀ i, DecidableRel (Gs i).Adj]
    (c : ℕ → ℝ) (lo : ℝ) (w : Sym2 V → ℝ)
    (hrep : ∀ a b, a ≠ b → w s(a,b) = lo +
      ∑ i ∈ Finset.range n, c i * (if (Gs i).Adj a b then 1 else 0))
    {a b : V} (p : (⊤ : SimpleGraph V).Walk a b) :
    walkWeight w p = lo * p.length +
      ∑ i ∈ Finset.range n, c i * (layerCount (Gs i) p : ℝ) := by
  induction p with
  | nil => simp [walkWeight, layerCount]
  | @cons a b z hab p ih =>
      rw [walkWeight_cons, hrep a b hab, ih, Walk.length_cons]
      simp_rw [layerCount_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, mul_add]
      rw [Finset.sum_add_distrib]
      ring

/-- Weighted surplus for the complete finite chain, before transporting the
start by a transitive weight-preserving automorphism. -/
theorem exists_weighted_hamiltonian_regular_layer_gain
    (n : ℕ) (u₀ : V) (Gs : ℕ → SimpleGraph V) (degrees : ℕ → ℕ)
    [hdec : ∀ i, DecidableRel (Gs i).Adj]
    (hreg : ∀ i ≤ n, ∀ v, (Gs i).degree v = degrees i)
    (hpos : ∀ i ≤ n, 1 ≤ degrees i)
    (hinc : ∀ i < n, Gs i ≤ Gs (i + 1))
    (hstrict : ∀ i < n, degrees i < degrees (i + 1))
    (htop : Gs n = ⊤) (c : ℕ → ℝ) (hc : ∀ i < n, 0 ≤ c i)
    (lo : ℝ) (w : Sym2 V → ℝ)
    (hrep : ∀ a b, a ≠ b → w s(a,b) = lo +
      ∑ i ∈ Finset.range n, c i * (if (Gs i).Adj a b then 1 else 0)) :
    ∃ (a b : V) (p : (⊤ : SimpleGraph V).Walk a b), p.IsHamiltonian ∧
      lo * ((Fintype.card V - 1 : ℕ) : ℝ) +
          (∑ i ∈ Finset.range n, c i * (degrees i : ℝ)) +
          (∑ i ∈ Finset.range n, c i) ≤ walkWeight w p := by
  obtain ⟨a, b, p, hp, hcounts⟩ :=
    exists_hamiltonian_chain_surplus n u₀ Gs degrees hreg hpos hinc hstrict htop
  refine ⟨a, b, p, hp, ?_⟩
  have hsum : (∑ i ∈ Finset.range n, c i * ((degrees i : ℝ) + 1)) ≤
      ∑ i ∈ Finset.range n, c i * (layerCount (Gs i) p : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hir : i < n := Finset.mem_range.mp hi
    have hcast : (degrees i : ℝ) + 1 ≤ (layerCount (Gs i) p : ℝ) := by
      exact_mod_cast hcounts i hir
    exact mul_le_mul_of_nonneg_left hcast (hc i hir)
  rw [walkWeight_eq_regular_layer_sum n Gs c lo w hrep p, hp.length_eq]
  have hsplit : (∑ i ∈ Finset.range n, c i * ((degrees i : ℝ) + 1)) =
      (∑ i ∈ Finset.range n, c i * (degrees i : ℝ)) +
        (∑ i ∈ Finset.range n, c i) := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib]
  rw [hsplit] at hsum
  linarith

end GillibertFairTraversal.RegularLayerWeightedGain

#print axioms GillibertFairTraversal.RegularLayerWeightedGain.exists_weighted_hamiltonian_regular_layer_gain
