import TruncationReduction

namespace GillibertFairTraversal
open SimpleGraph

/-- Reindex any nonempty finite uniform family by Fin r, as required by
the exact catalogue definition of Fair. -/
theorem fair_of_uniform_finite_family
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (a b : I → V) (P : ∀ i, G.Walk (a i) (b i))
    (hP : ∀ i, (P i).IsHamiltonian) (k : ℕ) (hk : 0 < k)
    (hcov : ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i : I => e ∈ (P i).edges).card = k) :
    Fair G := by
  classical
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,k,Fintype.card_pos,hk,
    (fun i => a (e.symm i)),(fun i => b (e.symm i)),
    (fun i => P (e.symm i)),(fun i => hP (e.symm i)),?_⟩
  intro x hx
  calc
    (Finset.univ.filter fun i => x ∈ (P (e.symm i)).edges).card =
        (Finset.univ.filter fun i : I => x ∈ (P i).edges).card := by
      apply Finset.card_equiv e.symm
      intro i
      simp
    _ = k := hcov x hx

#print axioms fair_of_uniform_finite_family

/-- One copy of the first indexed family and w copies of the second give
an actual Fair witness when their aggregate coverage is uniform. -/
theorem fair_of_two_weighted_families
    {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    (G : SimpleGraph V) (a₀ b₀ a₁ b₁ : J → V)
    (P₀ : ∀ j, G.Walk (a₀ j) (b₀ j)) (P₁ : ∀ j, G.Walk (a₁ j) (b₁ j))
    (hP₀ : ∀ j, (P₀ j).IsHamiltonian) (hP₁ : ∀ j, (P₁ j).IsHamiltonian)
    (w k : ℕ) (hk : 0 < k)
    (hcov : ∀ e ∈ G.edgeSet,
      (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card +
      w * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card = k) :
    Fair G := by
  classical
  let I := J ⊕ (Fin w × J)
  let a : I → V := Sum.elim a₀ (fun j => a₁ j.2)
  let b : I → V := Sum.elim b₀ (fun j => b₁ j.2)
  let P : ∀ i : I, G.Walk (a i) (b i) := fun i =>
    match i with
    | .inl j => P₀ j
    | .inr j => P₁ j.2
  have hP : ∀ i : I, (P i).IsHamiltonian := by
    intro i
    cases i with
    | inl j => exact hP₀ j
    | inr j => exact hP₁ j.2
  apply fair_of_uniform_finite_family G a b P hP k hk
  intro e he
  have hc : (Finset.univ.filter fun i : I => e ∈ (P i).edges).card =
      (Finset.univ.filter fun j : J => e ∈ (P₀ j).edges).card +
      w * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    dsimp only [I, P]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp
    congr 1
    change (∑ _j : Fin w, (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card) =
      w * (Finset.univ.filter fun j : J => e ∈ (P₁ j).edges).card
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp
  exact hc.trans (hcov e he)

#print axioms fair_of_two_weighted_families
end GillibertFairTraversal
