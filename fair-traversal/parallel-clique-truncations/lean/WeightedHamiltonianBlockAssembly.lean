import HamiltonianBlockAssembly
import BlockListWeight

/-! SOURCE ONLY until checked. Simultaneous actual Hamiltonian support
and exact internal/boundary weight accounting for global block paths. -/

namespace GillibertFairTraversal
open SimpleGraph ResidualPermutationWalk BlockListWeight

theorem graphWalkWeight_reverse {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {a b : V} (p : G.Walk a b) :
    graphWalkWeight w p.reverse = graphWalkWeight w p := by
  simp only [graphWalkWeight, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

theorem graphWalkWeight_eq_listCost {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {a b : V} (p : G.Walk a b) :
    graphWalkWeight w p = listCost (fun x y => w s(x,y)) p.support := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
    rw [graphWalkWeight_cons, ih]
    cases p <;> rfl

/-- The resulting walk is Hamiltonian in G itself, with the exact cost
of its internal block edges plus its actual interblock boundary edges. -/
theorem exists_weighted_hamiltonian_with_block_support
    {V : Type*} [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (blocks : List (List V))
    (hnone : [] ∉ blocks)
    (hnodup : ∀ l ∈ blocks, l.Nodup)
    (hdisj : blocks.Pairwise List.Disjoint)
    (hinside : ∀ l ∈ blocks, l.IsChain G.Adj)
    (hboundary : blocks.IsChain (fun l₁ l₂ =>
      ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, G.Adj x y))
    (hcover : ∀ x : V, ∃ l ∈ blocks, x ∈ l) :
    ∃ a b : V, ∃ p : G.Walk a b,
      p.IsHamiltonian ∧ p.support = blocks.flatten ∧
      graphWalkWeight w p =
        (blocks.map (listCost (fun x y => w s(x,y)))).sum +
          boundaryWeight (fun x y => w s(x,y)) blocks := by
  obtain ⟨a,b,p,hp,hs⟩ := exists_hamiltonian_with_block_support
    G blocks hnone hnodup hdisj hinside hboundary hcover
  refine ⟨a,b,p,hp,hs,?_⟩
  rw [graphWalkWeight_eq_listCost, hs, listCost_flatten _ _ hnone]

#print axioms graphWalkWeight_eq_listCost
#print axioms graphWalkWeight_reverse
#print axioms exists_weighted_hamiltonian_with_block_support
end GillibertFairTraversal
