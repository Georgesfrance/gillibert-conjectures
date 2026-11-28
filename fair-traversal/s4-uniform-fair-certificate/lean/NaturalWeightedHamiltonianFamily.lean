import FiniteFairFamily

/-! SOURCE ONLY until checked. The exact repeated-path construction for
arbitrary finite natural multiplicities, rather than just two families.
It does NOT supply coefficients from the real weighted-path criterion. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem fair_of_natural_weighted_hamiltonian_family
    {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
    (G : SimpleGraph V) (a b : J → V)
    (P : ∀ j, G.Walk (a j) (b j)) (hP : ∀ j, (P j).IsHamiltonian)
    (n : J → ℕ) (hn : ∃ j, 0 < n j) (k : ℕ) (hk : 0 < k)
    (hcov : ∀ e ∈ G.edgeSet, (∑ j : J, if e ∈ (P j).edges then n j else 0) = k) :
    Fair G := by
  classical
  let I := Σ j : J, Fin (n j)
  have hI : Nonempty I := by
    obtain ⟨j,hj⟩ := hn
    exact ⟨⟨j,⟨0,hj⟩⟩⟩
  let : Nonempty I := hI
  let A : I → V := fun x => a x.1
  let B : I → V := fun x => b x.1
  let Q : ∀ x : I, G.Walk (A x) (B x) := fun x => P x.1
  apply fair_of_uniform_finite_family G A B Q (fun x => hP x.1) k hk
  intro e he
  calc
    (Finset.univ.filter fun x : I => e ∈ (Q x).edges).card =
        ∑ j : J, if e ∈ (P j).edges then n j else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      change (∑ x : (Σ j : J, Fin (n j)), if e ∈ (P x.1).edges then 1 else 0) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = k := hcov e he

#print axioms fair_of_natural_weighted_hamiltonian_family
end GillibertFairTraversal
