import CompleteGraphHeavyHamiltonianPath
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Locally certified two-value weighted local gain; this is not full Fair.
The heavy-count and regular-path modules are frozen dependencies.
-/

namespace GillibertFairTraversal.TwoValueFreeGain

open SimpleGraph CompleteHeavyPath

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum of real weights of the actual undirected edges of a walk. -/
def walkWeight (w : Sym2 V → ℝ) {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) : ℝ :=
  (p.edges.map w).sum

omit [Fintype V] [DecidableEq V] in
theorem walkWeight_cons (w : Sym2 V → ℝ) {a b z : V}
    (hab : (⊤ : SimpleGraph V).Adj a b) (p : (⊤ : SimpleGraph V).Walk b z) :
    walkWeight w (Walk.cons hab p) = w s(a,b) + walkWeight w p := by
  simp [walkWeight, Walk.edges_cons]

omit [Fintype V] [DecidableEq V] in
theorem heavyCount_cons {a b z : V}
    (hab : (⊤ : SimpleGraph V).Adj a b) (p : (⊤ : SimpleGraph V).Walk b z) :
    heavyCount G (Walk.cons hab p) =
      (if G.Adj a b then 1 else 0) + heavyCount G p := by
  by_cases h : G.Adj a b <;> simp [heavyCount, Walk.edges_cons, h, Nat.add_comm]

omit [Fintype V] [DecidableEq V] in
/-- Exact decomposition of the real walk weight into its length and heavy count.
The low weight may be negative; only the final inequality needs hi > lo. -/
theorem walkWeight_eq_length_heavyCount
    (w : Sym2 V → ℝ) (lo hi : ℝ)
    (hweights : ∀ a b, a ≠ b → w s(a,b) = if G.Adj a b then hi else lo)
    {a b : V} (p : (⊤ : SimpleGraph V).Walk a b) :
    walkWeight w p = lo * p.length + (hi - lo) * heavyCount G p := by
  induction p with
  | nil => simp [walkWeight, heavyCount]
  | @cons a b z hab p ih =>
      rw [walkWeight_cons, hweights a b hab, heavyCount_cons, Walk.length_cons, ih]
      by_cases h : G.Adj a b <;> simp [h, Nat.cast_add] <;> ring

/-- Genuine weighted local gain from any prescribed start in a complete graph
whose two edge weights are represented by a nonzero proper regular heavy graph. -/
theorem exists_weighted_hamiltonian_gain
    {k : ℕ} (hreg : ∀ v, G.degree v = k) (hk : 1 ≤ k)
    (hproper : k + 1 < Fintype.card V)
    (w : Sym2 V → ℝ) (lo hi : ℝ) (hlohi : lo < hi)
    (hweights : ∀ a b, a ≠ b → w s(a,b) = if G.Adj a b then hi else lo)
    (u : V) :
    ∃ (v : V) (p : (⊤ : SimpleGraph V).Walk u v), p.IsHamiltonian ∧
      ((Fintype.card V - 1 : ℕ) : ℝ) * lo + (k : ℝ) * (hi - lo) + (hi - lo)
        ≤ walkWeight w p := by
  obtain ⟨v, p, hp, hcount⟩ := regular_heavy_hamiltonian_from G hreg hk hproper u
  refine ⟨v, p, hp, ?_⟩
  rw [walkWeight_eq_length_heavyCount G w lo hi hweights, hp.length_eq]
  have hcast : (k : ℝ) + 1 ≤ (heavyCount G p : ℝ) := by exact_mod_cast hcount
  nlinarith

end GillibertFairTraversal.TwoValueFreeGain

#print axioms GillibertFairTraversal.TwoValueFreeGain.walkWeight_eq_length_heavyCount
#print axioms GillibertFairTraversal.TwoValueFreeGain.exists_weighted_hamiltonian_gain
