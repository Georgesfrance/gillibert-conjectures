import FairStrongProduct
import FairCartesianProduct

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph CartesianCoverage

/-- Uniformly undersampled edges can be made up by a fair spanning subgraph. -/
theorem fair_of_spanning_deficit {V I : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [Nonempty I] {B G : SimpleGraph V} (hBG : B ≤ G) (fb : Fair B)
    (a b : I → V) (P : ∀ i,G.Walk (a i) (b i)) (hp : ∀ i,(P i).IsHamiltonian)
    (t k : ℕ) (ht : t ≤ k) (hk : 0 < k)
    (base : ∀ e ∈ B.edgeSet, ∑ i,(P i).edges.count e = t)
    (extra : ∀ e ∈ G.edgeSet, e ∉ B.edgeSet → ∑ i,(P i).edges.count e = k) : Fair G := by
  classical
  obtain ⟨r,l,_,hl,c,f,Q,hQ,cQ⟩ := fb
  let A : I ⊕ Fin r → V := Sum.elim a c
  let D : I ⊕ Fin r → V := Sum.elim b f
  let R : ∀ i : I ⊕ Fin r,G.Walk (A i) (D i) := fun i => match i with
    | .inl j => P j
    | .inr j => (Q j).mapLe hBG
  have ham : ∀ i,(R i).IsHamiltonian := by
    rintro (j|j)
    · exact hp j
    · intro v
      change ((Q j).mapLe hBG).support.count v = 1
      rw [Walk.support_mapLe_eq_support]
      exact hQ j v
  let w : I ⊕ Fin r → ℕ := Sum.elim (fun _ => l) (fun _ => k-t)
  apply fair_of_natural_weighted_hamiltonian_family G A D R ham w
    ⟨Sum.inl (Classical.choice ‹Nonempty I›),hl⟩ (l*k) (Nat.mul_pos hl hk)
  intro e he
  rw [Fintype.sum_sum_type]
  change (∑ i,if e ∈ (P i).edges then l else 0) +
    (∑ j,if e ∈ ((Q j).mapLe hBG).edges then k-t else 0) = l*k
  simp_rw [Walk.edges_mapLe_eq_edges, weighted_mem_eq_mul_count _ (hp _) e l,
    weighted_mem_eq_mul_count _ (hQ _) e (k-t)]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  by_cases hb : e ∈ B.edgeSet
  · have q : (∑ j,(Q j).edges.count e) = l := by
      rw [← cQ e hb]
      simp_rw [hamiltonian_edge_count _ (hQ _) _]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [q,base e hb,Nat.mul_comm (k-t),←Nat.mul_add]
    congr 1
    omega
  · have q (j) : e ∉ (Q j).edges := fun h => hb ((Q j).edges_subset_edgeSet h)
    simp [extra e he hb, List.count_eq_zero.mpr (q _)]

/-- Cartesian fairness supplies precisely the missing axial incidences. -/
theorem fair_strong_of_axial_deficit {V W I : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d e : ℕ) (regG : ∀ v,G.degree v=d) (regH : ∀ w,H.degree w=e)
    (fg : Fair G) (fh : Fair H)
    (a b : I → V × W) (P : ∀ i,(strongProd G H).Walk (a i) (b i))
    (hp : ∀ i,(P i).IsHamiltonian) (t k : ℕ) (ht : t ≤ k) (hk : 0 < k)
    (rows : ∀ u x y, G.Adj x y → ∑ i,(P i).edges.count s((x,u),(y,u)) = t)
    (cols : ∀ x u v, H.Adj u v → ∑ i,(P i).edges.count s((x,u),(x,v)) = t)
    (diag : ∀ x y u v, G.Adj x y → H.Adj u v →
      ∑ i,(P i).edges.count s((x,u),(y,v)) = k) : Fair (strongProd G H) := by
  have sub : G.boxProd H ≤ strongProd G H := by
    intro p q h
    rcases h with h|⟨h,h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h',h⟩)
  apply fair_of_spanning_deficit sub
    (CartesianTraversal.fair_boxProd_of_regular G H d e regG regH fg fh) a b P hp t k ht hk
  · intro edge
    refine Sym2.inductionOn edge ?_
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    change (G.Adj x y ∧ u=v) ∨ (H.Adj u v ∧ x=y) at he
    rcases he with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact rows _ _ _ h
    · exact cols _ _ _ h
  · intro edge
    refine Sym2.inductionOn edge ?_
    rintro ⟨x,u⟩ ⟨y,v⟩ he hn
    change (G.Adj x y ∧ u=v) ∨ (x=y ∧ H.Adj u v) ∨ (G.Adj x y ∧ H.Adj u v) at he
    change ¬ ((G.Adj x y ∧ u=v) ∨ (H.Adj u v ∧ x=y)) at hn
    rcases he with h|⟨h,h'⟩|⟨h,h'⟩
    · exact (hn (Or.inl h)).elim
    · exact (hn (Or.inr ⟨h',h⟩)).elim
    · exact diag _ _ _ _ h h'

#print axioms fair_of_spanning_deficit
#print axioms fair_strong_of_axial_deficit
end GillibertFairTraversal.StrongSnake