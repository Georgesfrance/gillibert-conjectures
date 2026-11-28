import FiniteFairFamily

/-! Source-only until a separate Lean check succeeds. This module assembles
two genuine finite families of Hamiltonian walks with arbitrary positive
integer repetition counts. It asserts no cyclic-bundle coverage facts. -/
namespace GillibertFairTraversal
open SimpleGraph

theorem fair_of_two_positive_weighted_families
    {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    (G : SimpleGraph V) (a₀ b₀ a₁ b₁ : J → V)
    (P₀ : ∀ j, G.Walk (a₀ j) (b₀ j)) (P₁ : ∀ j, G.Walk (a₁ j) (b₁ j))
    (hP₀ : ∀ j, (P₀ j).IsHamiltonian) (hP₁ : ∀ j, (P₁ j).IsHamiltonian)
    (w₀ w₁ k : ℕ) (hw₀ : 0 < w₀) (hk : 0 < k)
    (hcov : ∀ e ∈ G.edgeSet,
      w₀ * (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card +
      w₁ * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card = k) :
    Fair G := by
  classical
  let I := (Fin w₀ × J) ⊕ (Fin w₁ × J)
  have : Nonempty I := ⟨Sum.inl (⟨0, hw₀⟩, Classical.choice inferInstance)⟩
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
      w₀ * (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card +
      w₁ * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    dsimp only [I, P]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp
    congr 1
    · change (∑ _j : Fin w₀, (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card) =
        w₀ * (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp
    · change (∑ _j : Fin w₁, (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card) =
        w₁ * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp
  exact hc.trans (hcov e he)

#print axioms fair_of_two_positive_weighted_families
end GillibertFairTraversal
