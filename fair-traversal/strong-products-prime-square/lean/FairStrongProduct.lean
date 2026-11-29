import FairCartesianCoverageBridge

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph CartesianCoverage

def strongProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨
    (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2)
  symm := by
    constructor
    rintro p q (⟨h, e⟩ | ⟨e, h⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h.symm, e.symm⟩
    · exact Or.inr (Or.inl ⟨e.symm, h.symm⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'.symm⟩)
  loopless := ⟨by simp⟩

/-- Per-edge assembly for the three strong-product directions. Finite
multiplicities can include repeated or unused Hamiltonian paths. -/
theorem fair_of_three_direction_counts
    {V W I : Type} [Fintype V] [Fintype W] [Fintype I] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (a b : I → V × W)
    (P : ∀ i,(strongProd G H).Walk (a i) (b i)) (hp : ∀ i,(P i).IsHamiltonian)
    (w : I → ℕ) (hw : ∃ i,0 < w i) (k : ℕ) (hk : 0 < k)
    (rows : ∀ u x y, G.Adj x y →
      ∑ i,w i*(P i).edges.count s((x,u),(y,u)) = k)
    (cols : ∀ x u v, H.Adj u v →
      ∑ i,w i*(P i).edges.count s((x,u),(x,v)) = k)
    (diag : ∀ x y u v, G.Adj x y → H.Adj u v →
      ∑ i,w i*(P i).edges.count s((x,u),(y,v)) = k) : Fair (strongProd G H) := by
  classical
  apply fair_of_natural_weighted_hamiltonian_family _ a b P hp w hw k hk
  intro e
  refine Sym2.inductionOn e ?_
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  simp_rw [weighted_mem_eq_mul_count _ (hp _) _]
  change (G.Adj x y ∧ u=v) ∨ (x=y ∧ H.Adj u v) ∨ (G.Adj x y ∧ H.Adj u v) at he
  rcases he with ⟨h,rfl⟩ | ⟨rfl,h⟩ | ⟨h,h'⟩
  · exact rows _ _ _ h
  · exact cols _ _ _ h
  · exact diag _ _ _ _ h h'

#print axioms fair_of_three_direction_counts
end GillibertFairTraversal.StrongSnake