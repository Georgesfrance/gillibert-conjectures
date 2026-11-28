import ParallelCliqueTruncationWeightedPorts
import WeightedHamiltonianBlockAssembly
import Mathlib.Algebra.BigOperators.Fin

/-!
Locally verified LOW support assembled from actual full-fibre walks.
The endpoint ports and weights still come from local block selection;
these intermediate inputs are not the final arc-transitive theorem.
-/

namespace GillibertFairTraversal.ParallelTruncationLowAssembly

open SimpleGraph ResidualPermutationWalk BlockListWeight

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ)

structure FullFibreBlock (v : V) where
  first : (ParallelPort H m)
  last : (ParallelPort H m)
  walk : (parallelCliqueTruncation H m).Walk first last
  isPath : walk.IsPath
  support : ∀ x : (ParallelPort H m), x ∈ walk.support ↔ x.1.fst = v

def blocks {N : ℕ} (vertices : Fin N ≃ V)
    (B : ∀ i : Fin N, FullFibreBlock H m (vertices i)) : List (List (ParallelPort H m)) :=
  List.ofFn fun i => (B i).walk.support

theorem walk_head? {W : Type*} {G : SimpleGraph W} {a b : W} (p : G.Walk a b) :
    p.support.head? = some a := by cases p <;> rfl

theorem walk_last? {W : Type*} {G : SimpleGraph W} {a b : W} (p : G.Walk a b) :
    p.support.getLast? = some b := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
      cases p <;> simp_all [Walk.support_cons, Walk.support_nil]

theorem boundaryWeight_const {W : Type*} (f : W → W → ℝ) (beta : ℝ) :
    ∀ (ls : List (List W)), ls.IsChain (fun l r => seamWeight f l r = beta) →
      boundaryWeight f ls = ((ls.length - 1 : ℕ) : ℝ) * beta := by
  intro ls
  induction ls with
  | nil => intro _; simp [boundaryWeight]
  | cons l ls ih =>
      intro hc
      cases ls with
      | nil => simp [boundaryWeight]
      | cons r ls =>
          rw [boundaryWeight, hc.rel, ih hc.of_cons]
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring

omit [Fintype V] [DecidableRel H.Adj] in
/-- The explicitly ordered actual full-clique blocks form the LOW Hamiltonian
path; its cost has no assumed global-path premise. -/
theorem exists_low_of_full_blocks
    {N : ℕ} (hN : 2 ≤ N) (vertices : Fin N ≃ V)
    (B : ∀ i : Fin N, FullFibreBlock H m (vertices i))
    (hlink : ∀ i : Fin (N - 1),
      parallelMate H m (B ⟨i.val, by omega⟩).last = (B ⟨i.val + 1, by omega⟩).first)
    (w : Sym2 (ParallelPort H m) → ℝ) (D R beta : ℝ)
    (hbeta : ∀ a : (ParallelPort H m), w s(a,parallelMate H m a) = beta)
    (hcost : ∀ i, D ≤ graphWalkWeight w (B i).walk)
    (hfirst : D + R ≤ graphWalkWeight w (B ⟨0, by omega⟩).walk)
    (hlast : D + R ≤ graphWalkWeight w (B ⟨N - 1, by omega⟩).walk) :
    ∃ a b : (ParallelPort H m), ∃ p : (parallelCliqueTruncation H m).Walk a b,
      p.IsHamiltonian ∧ p.support = (blocks H m vertices B).flatten ∧
        ((N - 1 : ℕ) : ℝ) * beta + (N : ℝ) * D + 2 * R ≤ graphWalkWeight w p := by
  classical
  let : Nonempty (ParallelPort H m) := ⟨(B ⟨0, by omega⟩).first⟩
  have hnone : [] ∉ blocks H m vertices B := by
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact (B i).walk.support_ne_nil hi
  have hn : ∀ l ∈ blocks H m vertices B, l.Nodup := by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact (B i).isPath.support_nodup
  have hdisj : (blocks H m vertices B).Pairwise List.Disjoint := by
    apply List.pairwise_ofFn.mpr
    intro i j hij x hx hy
    have hxi := (B i).support x |>.mp hx
    have hyj := (B j).support x |>.mp hy
    have heq : vertices i = vertices j := hxi.symm.trans hyj
    exact (ne_of_lt hij) (vertices.injective heq)
  have hinside : ∀ l ∈ blocks H m vertices B, l.IsChain (parallelCliqueTruncation H m).Adj := by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact (B i).walk.isChain_adj_support
  have hboundary : (blocks H m vertices B).IsChain (fun l r =>
      ∀ x ∈ l.getLast?, ∀ y ∈ r.head?, (parallelCliqueTruncation H m).Adj x y) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hin : i < N - 1 := by
      have hbound : i + 1 < N := by simpa only [blocks, List.length_ofFn] using hi
      omega
    let j : Fin (N - 1) := ⟨i, hin⟩
    simp only [blocks, List.getElem_ofFn, walk_head?, walk_last?, Option.mem_some_iff]
    intro x hx y hy
    subst x
    subst y
    exact Or.inr (hlink j).symm
  have hcover : ∀ x : (ParallelPort H m), ∃ l ∈ blocks H m vertices B, x ∈ l := by
    intro x
    let i := vertices.symm x.1.fst
    refine ⟨(B i).walk.support, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    apply ((B i).support x).mpr
    exact (vertices.apply_symm_apply x.1.fst).symm
  have hseams : (blocks H m vertices B).IsChain
      (fun l r => seamWeight (fun x y => w s(x,y)) l r = beta) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hin : i < N - 1 := by
      have hbound : i + 1 < N := by simpa only [blocks, List.length_ofFn] using hi
      omega
    let j : Fin (N - 1) := ⟨i, hin⟩
    simp only [blocks, List.getElem_ofFn, seamWeight, walk_head?, walk_last?]
    rw [← hlink j]
    exact hbeta _
  have hboundaryCost : boundaryWeight (fun x y => w s(x,y)) (blocks H m vertices B) =
      ((N - 1 : ℕ) : ℝ) * beta := by
    simpa only [blocks, List.length_ofFn] using
      boundaryWeight_const (fun x y => w s(x,y)) beta (blocks H m vertices B) hseams
  obtain ⟨a, b, p, hp, hs, hw⟩ := exists_weighted_hamiltonian_with_block_support
    (parallelCliqueTruncation H m) w (blocks H m vertices B) hnone hn hdisj hinside hboundary hcover
  have hsumEq : ((blocks H m vertices B).map (listCost (fun x y => w s(x,y)))).sum =
      ∑ i : Fin N, graphWalkWeight w (B i).walk := by
    simp only [blocks, List.map_ofFn, List.sum_ofFn, Function.comp_apply, graphWalkWeight_eq_listCost]
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨N - 1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let g : Fin N → ℝ := fun i => graphWalkWeight w (B i).walk - D
  have hg : ∀ i, 0 ≤ g i := fun i => sub_nonneg.mpr (hcost i)
  have hend : g i₀ + g i₁ ≤ ∑ i : Fin N, g i := by
    have hsub : ({i₀, i₁} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi hnot => hg i)
    simpa [hne] using h
  have hint : (N : ℝ) * D + 2 * R ≤ ∑ i : Fin N, graphWalkWeight w (B i).walk := by
    have hh₀ : R ≤ g i₀ := by dsimp [g, i₀]; linarith
    have hh₁ : R ≤ g i₁ := by dsimp [g, i₁]; linarith
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hend
    linarith
  refine ⟨a, b, p, hp, hs, ?_⟩
  rw [hw, hsumEq, hboundaryCost]
  linarith

end GillibertFairTraversal.ParallelTruncationLowAssembly

#print axioms GillibertFairTraversal.ParallelTruncationLowAssembly.exists_low_of_full_blocks
