import FairCartesianColumnCounts

namespace GillibertFairTraversal.CartesianTraversal
open SimpleGraph
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {r s : ℕ}
variable {a b : Fin r → V} {c d : Fin s → W}
variable (P : ∀ i,G.Walk (a i) (b i)) (Q : ∀ j,H.Walk (c j) (d j))

theorem family_row_count (y : W) (e : Sym2 V) (k : ℕ)
    (hq : ∀ j,(Q j).IsHamiltonian) (cover : ∑ i, (P i).edges.count e = k) :
    (∑ i, ∑ j, ((snake (Q j) (P i)).2.darts.countP (inRow y e) +
      (snake (Q j) (P i).reverse).2.darts.countP (inRow y e))) = 2*s*k := by
  simp only [snake_row_edge_count, Walk.edges_reverse, List.count_reverse, hq _ y,
    Nat.mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, cover]
  change s*k+s*k=2*s*k
  ring

theorem family_column_count (x : V) (e : Sym2 W) (t k : ℕ)
    (ends : (∑ i, ((if x=a i then 1 else 0)+(if x=b i then 1 else 0))) = t)
    (cover : ∑ j, (Q j).edges.count e = k) :
    (∑ i, ∑ j, ((snake (Q j) (P i)).2.darts.countP (inColumn x e) +
      (snake (Q j) (P i).reverse).2.darts.countP (inColumn x e))) = t*k := by
  simp only [snake_column_edge_pair_count, ← Finset.mul_sum, cover, ← Finset.sum_mul, ends]

#print axioms family_row_count
#print axioms family_column_count
end GillibertFairTraversal.CartesianTraversal