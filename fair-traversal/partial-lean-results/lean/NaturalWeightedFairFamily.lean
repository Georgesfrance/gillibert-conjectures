import FiniteFairFamily

namespace GillibertFairTraversal
open SimpleGraph

/-- Arbitrary natural multiplicities of two genuine finite Hamiltonian
path families give the exact catalogue Fair witness when their total
edge coverage is constant and positive. -/
theorem fair_of_two_natural_weighted_families
    {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    (G : SimpleGraph V) (a₀ b₀ a₁ b₁ : J → V)
    (P₀ : ∀ j, G.Walk (a₀ j) (b₀ j)) (P₁ : ∀ j, G.Walk (a₁ j) (b₁ j))
    (hP₀ : ∀ j, (P₀ j).IsHamiltonian) (hP₁ : ∀ j, (P₁ j).IsHamiltonian)
    (c₀ c₁ k : ℕ) (hc₀ : 0 < c₀) (hk : 0 < k)
    (hcov : ∀ e ∈ G.edgeSet,
      c₀ * (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card +
      c₁ * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card = k) :
    Fair G := by
  classical
  let I := (Fin c₀ × J) ⊕ (Fin c₁ × J)
  let : Nonempty I := ⟨Sum.inl (⟨0,hc₀⟩,Classical.choice ‹Nonempty J›)⟩
  let a : I → V := Sum.elim (fun j => a₀ j.2) (fun j => a₁ j.2)
  let b : I → V := Sum.elim (fun j => b₀ j.2) (fun j => b₁ j.2)
  let P : ∀ i : I, G.Walk (a i) (b i) := fun i =>
    match i with
    | .inl j => P₀ j.2
    | .inr j => P₁ j.2
  have hP : ∀ i : I, (P i).IsHamiltonian := by
    intro i
    cases i with
    | inl j => exact hP₀ j.2
    | inr j => exact hP₁ j.2
  apply fair_of_uniform_finite_family G a b P hP k hk
  intro e he
  have hc : (Finset.univ.filter fun i : I => e ∈ (P i).edges).card =
      c₀ * (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card +
      c₁ * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    dsimp only [I,P]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp
    congr 1
    · change (∑ _j : Fin c₀, (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card) =
        c₀ * (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp
    · change (∑ _j : Fin c₁, (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card) =
        c₁ * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp
  exact hc.trans (hcov e he)

#print axioms fair_of_two_natural_weighted_families
end GillibertFairTraversal
