import NaturalWeightedHamiltonianFamily
import NonnegativeRationalDenominators

/-! SOURCE ONLY until checked. Rational uniform coefficients are converted
to the EXACT catalogue Fair family, not an approximate real mixture.
Obtaining rational coefficients from the real weighted criterion remains
a separate obligation. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem fair_of_rational_weighted_hamiltonian_family
    {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
    (G : SimpleGraph V) (a b : J → V)
    (P : ∀ j, G.Walk (a j) (b j)) (hP : ∀ j, (P j).IsHamiltonian)
    (coeff : J → ℚ) (hnonneg : ∀ j, 0 ≤ coeff j) (hsum : ∑ j : J, coeff j = 1)
    (c : ℚ) (hc : 0 < c)
    (hcov : ∀ e ∈ G.edgeSet, (∑ j : J, if e ∈ (P j).edges then coeff j else 0) = c) :
    Fair G := by
  classical
  let x : Option J → ℚ := fun i => match i with | none => c | some j => coeff j
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    cases i with
    | none => exact hc.le
    | some j => exact hnonneg j
  obtain ⟨M,hM,n,hn⟩ := exists_common_natural_denominator x hx
  have hMQ : (0 : ℚ) < M := by exact_mod_cast hM
  let k := n none
  let N : J → ℕ := fun j => n (some j)
  have hkQ : (0 : ℚ) < k := by
    change (0 : ℚ) < (n none : ℚ)
    rw [hn none]
    exact mul_pos hMQ hc
  have hk : 0 < k := by exact_mod_cast hkQ
  have hN (j : J) : (N j : ℚ) = (M : ℚ) * coeff j := hn (some j)
  have hNs : (∑ j : J, (N j : ℚ)) = (M : ℚ) := by
    simp_rw [hN]
    rw [← Finset.mul_sum, hsum, mul_one]
  have hpos : ∃ j, 0 < N j := by
    by_contra! hzero
    have hz (j : J) : N j = 0 := Nat.eq_zero_of_le_zero (hzero j)
    simp_rw [hz, Nat.cast_zero, Finset.sum_const_zero] at hNs
    exact (ne_of_gt hMQ) hNs.symm
  apply fair_of_natural_weighted_hamiltonian_family G a b P hP N hpos k hk
  intro e he
  have hrat : (∑ j : J, if e ∈ (P j).edges then (N j : ℚ) else 0) = (k : ℚ) := by
    calc
      _ = (M : ℚ) * (∑ j : J, if e ∈ (P j).edges then coeff j else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp [hN]
      _ = (M : ℚ) * c := congrArg (fun z => (M : ℚ) * z) (hcov e he)
      _ = (k : ℚ) := (hn none).symm
  exact_mod_cast hrat

#print axioms fair_of_rational_weighted_hamiltonian_family
end GillibertFairTraversal
