import FairStrongSpanningCorrection
import FairStrongAxialFamilyCounts

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset

/-- Per-pair data needed from the four grid traversals. Each count is over the
four variants of a single pair of input paths. -/
structure PairSnakes {V : Type} [DecidableEq V] (G : SimpleGraph V) {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d) where
  start : Fin 2 × Bool → V × V
  finish : Fin 2 × Bool → V × V
  walk : ∀ j,(strongProd G G).Walk (start j) (finish j)
  ham : ∀ j,(walk j).IsHamiltonian
  row : ∀ u x y, G.Adj x y →
    ∑ j,(walk j).edges.count s((x,u),(y,u)) =
      if s(x,y) ∈ p.edges then 2 * endpointWeight u c d else 0
  col : ∀ x u v, G.Adj u v →
    ∑ j,(walk j).edges.count s((x,u),(x,v)) =
      if s(u,v) ∈ q.edges then 2 * endpointWeight x a b else 0
  diag : ∀ x y u v, G.Adj x y → G.Adj u v →
    ∑ j,(walk j).edges.count s((x,u),(y,v)) =
      if s(x,y) ∈ p.edges then (if s(u,v) ∈ q.edges then 2 else 0) else 0

theorem fair_square_of_pair_counts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (reg : ∀ x,G.degree x=d)
    (hn : 2 ≤ Fintype.card V) (fg : Fair G)
    (make : ∀ {a b c e} (p : G.Walk a b) (q : G.Walk c e),
       p.IsHamiltonian → q.IsHamiltonian → Nonempty (PairSnakes G p q)) :
    Fair (strongProd G G) := by
  classical
  obtain ⟨r,k,hr,hk,a,b,P,hP,cov⟩ := fg
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨t,_,_,_,ht,ends⟩ := exists_uniform_endpoint_count_of_fair_regular_family
    G d r k hn reg a b P hP cov
  have hdeg := G.degree_lt_card_verts (a ⟨0,hr⟩)
  rw [reg] at hdeg
  have htk : t ≤ k := by
    by_contra! h
    have bad := Nat.mul_lt_mul_of_pos_right h (show 0 < Fintype.card V-1 by omega)
    have good := Nat.mul_le_mul_right k (show d ≤ Fintype.card V-1 by omega)
    nlinarith only [ht,bad,good]
  let S (i j : Fin r) := Classical.choice (make (P i) (P j) (hP i) (hP j))
  let A := (Fin r × Fin r) × (Fin 2 × Bool)
  apply fair_strong_of_axial_deficit G G d d reg reg
    ⟨r,k,hr,hk,a,b,P,hP,cov⟩ ⟨r,k,hr,hk,a,b,P,hP,cov⟩
    (fun z : A => (S z.1.1 z.1.2).start z.2)
    (fun z : A => (S z.1.1 z.1.2).finish z.2)
    (fun z : A => (S z.1.1 z.1.2).walk z.2) (fun z => (S _ _).ham z.2)
    (2*t*k) (2*k*k) (by gcongr) (by positivity)
  · intro u x y h
    exact sum_axial_rows P a b s(x,y) u k t (cov _ (by simpa using h)) (ends u)
      _ (fun i j => (S i j).row _ _ _ h)
  · intro x u v h
    exact sum_axial_cols a b P x s(u,v) t k (ends x) (cov _ (by simpa using h))
      _ (fun i j => (S i j).col _ _ _ h)
  · intro x y u v h h'
    have c₁ := cov s(x,y) (by simpa using h)
    have c₂ := cov s(u,v) (by simpa using h')
    dsimp only [A]
    rw [Fintype.sum_prod_type]
    simp_rw [PairSnakes.diag _ _ _ _ _ h h']
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_irrel]
    simp [Finset.sum_ite,c₁,c₂,Nat.mul_comm,Nat.mul_left_comm]

#print axioms fair_square_of_pair_counts
end GillibertFairTraversal.StrongSnake