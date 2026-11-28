import Symmetrization

namespace GillibertFairTraversal
open Finset

variable {Γ E : Type*} [Group Γ] [Fintype Γ] [Fintype E]
  [DecidableEq Γ] [DecidableEq E] [MulAction Γ E]

omit [Fintype E] [DecidableEq Γ] in
theorem restricted_total_averagedCoverage (F S : Finset E)
    (hstable : ∀ (g : Γ) e, g • e ∈ F ↔ e ∈ F) :
    ∑ e ∈ F, averagedCoverage (Γ := Γ) S e =
      Fintype.card Γ * (S ∩ F).card := by
  classical
  have hc (g : Γ) : (F.filter fun e => g⁻¹ • e ∈ S).card = (S ∩ F).card := by
    apply Finset.card_equiv (MulAction.toPerm (g⁻¹))
    intro e
    simp only [Finset.mem_filter, Finset.mem_inter, MulAction.toPerm_apply]
    constructor
    · rintro ⟨heF,heS⟩
      exact ⟨heS, (hstable g⁻¹ e).mpr heF⟩
    · rintro ⟨heS,heF⟩
      exact ⟨(hstable g⁻¹ e).mp heF,heS⟩
  calc
    ∑ e ∈ F, averagedCoverage (Γ := Γ) S e =
        ∑ g : Γ, (F.filter fun e => g⁻¹ • e ∈ S).card := by
      simp only [averagedCoverage, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = Fintype.card Γ * (S ∩ F).card := by simp only [hc]; simp

theorem orbit_coverage_equation (F S : Finset E)
    (hstable : ∀ (g : Γ) e, g • e ∈ F ↔ e ∈ F)
    (htrans : ∀ x ∈ F, ∀ y ∈ F, ∃ g : Γ, g • x = y)
    (e : E) (he : e ∈ F) :
    F.card * averagedCoverage (Γ := Γ) S e =
      Fintype.card Γ * (S ∩ F).card := by
  have hconst (x : E) (hx : x ∈ F) :
      averagedCoverage (Γ := Γ) S x = averagedCoverage (Γ := Γ) S e := by
    obtain ⟨g,rfl⟩ := htrans e he x hx
    exact averagedCoverage_smul S e g
  have h := restricted_total_averagedCoverage F S hstable
  calc
    F.card * averagedCoverage (Γ := Γ) S e =
        ∑ _x ∈ F, averagedCoverage (Γ := Γ) S e := by simp
    _ = ∑ x ∈ F, averagedCoverage (Γ := Γ) S x :=
      Finset.sum_congr rfl (fun x hx => (hconst x hx).symm)
    _ = _ := h

/-- Exact integer balancing for two invariant edge classes. It produces a
positive common multiplicity for one seed and w copies of the other seed. -/
theorem balanced_two_orbit_coverage (F S T : Finset E) (w : ℕ)
    (hF : F.Nonempty) (hC : Fᶜ.Nonempty) (hS : S.Nonempty)
    (hstable : ∀ (g : Γ) e, g • e ∈ F ↔ e ∈ F)
    (htransF : ∀ x ∈ F, ∀ y ∈ F, ∃ g : Γ, g • x = y)
    (htransC : ∀ x ∈ Fᶜ, ∀ y ∈ Fᶜ, ∃ g : Γ, g • x = y)
    (hbalance : Fᶜ.card * ((S ∩ F).card + w * (T ∩ F).card) =
      F.card * ((S ∩ Fᶜ).card + w * (T ∩ Fᶜ).card)) :
    ∃ k : ℕ, 0 < k ∧ ∀ e : E,
      averagedCoverage (Γ := Γ) S e + w * averagedCoverage (Γ := Γ) T e = k := by
  classical
  let cov (e : E) := averagedCoverage (Γ := Γ) S e + w * averagedCoverage (Γ := Γ) T e
  have hstableC (g : Γ) (e : E) : g • e ∈ Fᶜ ↔ e ∈ Fᶜ := by
    simpa only [Finset.mem_compl] using not_congr (hstable g e)
  have equation (A : Finset E)
      (hA : ∀ (g : Γ) e, g • e ∈ A ↔ e ∈ A)
      (ht : ∀ x ∈ A, ∀ y ∈ A, ∃ g : Γ, g • x = y)
      (e : E) (he : e ∈ A) :
      A.card * cov e = Fintype.card Γ * ((S ∩ A).card + w * (T ∩ A).card) := by
    dsimp [cov]
    calc
      _ = A.card * averagedCoverage (Γ := Γ) S e +
          w * (A.card * averagedCoverage (Γ := Γ) T e) := by ring
      _ = _ := by rw [orbit_coverage_equation A S hA ht e he,
        orbit_coverage_equation A T hA ht e he]; ring
  have cross (e f : E) (he : e ∈ F) (hf : f ∈ Fᶜ) : cov e = cov f := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Finset.card_pos.mpr hF) (Finset.card_pos.mpr hC))
    calc
      (F.card * Fᶜ.card) * cov e = Fᶜ.card * (F.card * cov e) := by ring
      _ = Fᶜ.card * (Fintype.card Γ * ((S ∩ F).card + w * (T ∩ F).card)) := by
        rw [equation F hstable htransF e he]
      _ = Fintype.card Γ * (Fᶜ.card * ((S ∩ F).card + w * (T ∩ F).card)) := by ring
      _ = Fintype.card Γ * (F.card * ((S ∩ Fᶜ).card + w * (T ∩ Fᶜ).card)) := by rw [hbalance]
      _ = F.card * (Fᶜ.card * cov f) := by rw [equation Fᶜ hstableC htransC f hf]; ring
      _ = (F.card * Fᶜ.card) * cov f := by ring
  have within (A : Finset E)
      (ht : ∀ x ∈ A, ∀ y ∈ A, ∃ g : Γ, g • x = y)
      (e f : E) (he : e ∈ A) (hf : f ∈ A) : cov e = cov f := by
    obtain ⟨g,rfl⟩ := ht e he f hf
    simp only [cov, averagedCoverage_smul]
  obtain ⟨s,hs⟩ := hS
  have hpos : 0 < cov s := by
    have hv : 0 < averagedCoverage (Γ := Γ) S s := by
      apply Finset.card_pos.mpr
      exact ⟨1, by simpa [averagedCoverage] using hs⟩
    dsimp [cov]
    omega
  refine ⟨cov s,hpos,?_⟩
  intro e
  change cov e = cov s
  by_cases he : e ∈ F <;> by_cases hsF : s ∈ F
  · exact within F htransF e s he hsF
  · exact cross e s he (by simpa using hsF)
  · exact (cross s e hsF (by simpa using he)).symm
  · exact within Fᶜ htransC e s (by simpa using he) (by simpa using hsF)

#print axioms balanced_two_orbit_coverage
end GillibertFairTraversal
