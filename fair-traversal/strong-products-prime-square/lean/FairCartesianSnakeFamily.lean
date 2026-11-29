import FairCartesianFamilyCounts

namespace GillibertFairTraversal.CartesianTraversal
open SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {r s : ℕ}
variable {a b : Fin r → V} {c d : Fin s → W}
variable (P : ∀ i,G.Walk (a i) (b i)) (Q : ∀ j,H.Walk (c j) (d j))

def snakeFamily (z : Bool × Fin r × Fin s) : Σ a,Σ b,(G.boxProd H).Walk a b :=
  if z.1 then ⟨_,snake (Q z.2.2) (P z.2.1).reverse⟩
  else ⟨_,snake (Q z.2.2) (P z.2.1)⟩

theorem snakeFamily_ham [DecidableEq V] [DecidableEq W]
    (hp : ∀ i,(P i).IsHamiltonian) (hq : ∀ j,(Q j).IsHamiltonian)
    (z : Bool × Fin r × Fin s) : (snakeFamily P Q z).2.2.IsHamiltonian := by
  obtain ⟨flag,i,j⟩ := z
  cases flag
  · exact snake_isHamiltonian (hp i) (hq j)
  · apply snake_isHamiltonian _ (hq j)
    intro v
    simpa using hp i v

theorem snakeFamily_sum (f : (G.boxProd H).Dart → Bool) :
    (∑ z, (snakeFamily P Q z).2.2.darts.countP f) =
      ∑ i, ∑ j, ((snake (Q j) (P i)).2.darts.countP f +
        (snake (Q j) (P i).reverse).2.darts.countP f) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,snakeFamily]
  simp [add_comm]

theorem snakeFamily_rows [DecidableEq V] [DecidableEq W]
    (y : W) (e : Sym2 V) (k : ℕ) (hq : ∀ j,(Q j).IsHamiltonian)
    (cov : ∑ i,(P i).edges.count e = k) :
    (∑ z,(snakeFamily P Q z).2.2.darts.countP (inRow y e)) = 2*s*k :=
  (snakeFamily_sum P Q _).trans (family_row_count P Q y e k hq cov)

theorem snakeFamily_columns [DecidableEq V] [DecidableEq W]
    (x : V) (e : Sym2 W) (t k : ℕ)
    (ends : (∑ i, ((if x=a i then 1 else 0)+(if x=b i then 1 else 0))) = t)
    (cov : ∑ j,(Q j).edges.count e = k) :
    (∑ z,(snakeFamily P Q z).2.2.darts.countP (inColumn x e)) = t*k :=
  (snakeFamily_sum P Q _).trans (family_column_count P Q x e t k ends cov)

#print axioms snakeFamily_rows
#print axioms snakeFamily_columns
end GillibertFairTraversal.CartesianTraversal