import Mathlib

namespace GillibertFairTraversal

open Finset

variable {Γ E : Type*} [Group Γ] [Fintype Γ] [Fintype E]
  [DecidableEq Γ] [DecidableEq E] [MulAction Γ E]

/-- Multiplicity of an edge in every group translate of one finite edge set. -/
def averagedCoverage (S : Finset E) (e : E) : ℕ :=
  (Finset.univ.filter fun g : Γ => g⁻¹ • e ∈ S).card

theorem averagedCoverage_smul (S : Finset E) (e : E) (h : Γ) :
    averagedCoverage (Γ := Γ) S (h • e) = averagedCoverage (Γ := Γ) S e := by
  classical
  unfold averagedCoverage
  apply Finset.card_bij' (fun g _ => h⁻¹ * g) (fun g _ => h * g)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    simpa only [mul_inv_rev, inv_inv, mul_smul] using hg
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using hg
  · intro g hg
    simp
  · intro g hg
    simp

#print axioms averagedCoverage_smul

/-- Under transitivity, translating one nonempty edge set gives positive constant coverage. -/
theorem exists_uniform_positive_coverage (S : Finset E) (hS : S.Nonempty)
    (htrans : ∀ x y : E, ∃ g : Γ, g • x = y) :
    ∃ k : ℕ, 0 < k ∧ ∀ e : E, averagedCoverage (Γ := Γ) S e = k := by
  classical
  obtain ⟨s, hs⟩ := hS
  refine ⟨averagedCoverage (Γ := Γ) S s, ?_, ?_⟩
  · unfold averagedCoverage
    apply Finset.card_pos.mpr
    refine ⟨1, ?_⟩
    simpa using hs
  · intro e
    obtain ⟨g, rfl⟩ := htrans s e
    exact averagedCoverage_smul S s g

#print axioms exists_uniform_positive_coverage

/-- Exact double-counting identity, including when there are multiple edge orbits. -/
theorem total_averagedCoverage (S : Finset E) :
    ∑ e : E, averagedCoverage (Γ := Γ) S e = Fintype.card Γ * S.card := by
  classical
  have hc (g : Γ) : (Finset.univ.filter fun e : E => g⁻¹ • e ∈ S).card = S.card := by
    apply Finset.card_equiv (MulAction.toPerm (g⁻¹))
    intro e
    simp
  calc
    ∑ e : E, averagedCoverage (Γ := Γ) S e =
        ∑ g : Γ, (Finset.univ.filter fun e : E => g⁻¹ • e ∈ S).card := by
      simp only [averagedCoverage, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = ∑ _g : Γ, S.card := by simp only [hc]
    _ = Fintype.card Γ * S.card := by simp

#print axioms total_averagedCoverage

/-- The uniform multiplicity is fixed by group order and size of the seed edge set. -/
theorem transitive_coverage_equation (S : Finset E)
    (htrans : ∀ x y : E, ∃ g : Γ, g • x = y) (e : E) :
    Fintype.card E * averagedCoverage (Γ := Γ) S e =
      Fintype.card Γ * S.card := by
  have hconst (f : E) : averagedCoverage (Γ := Γ) S f = averagedCoverage (Γ := Γ) S e := by
    obtain ⟨g, rfl⟩ := htrans e f
    exact averagedCoverage_smul S e g
  have ht := total_averagedCoverage (Γ := Γ) S
  simpa only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] using ht

#print axioms transitive_coverage_equation

end GillibertFairTraversal
