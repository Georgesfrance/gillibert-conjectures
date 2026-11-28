import TwoOrbitFairness

namespace GillibertFairTraversal
open Finset
variable {Γ E : Type*} [Group Γ] [Fintype Γ] [Fintype E]
  [DecidableEq Γ] [DecidableEq E] [MulAction Γ E]

/-- Natural weights on two actual seeds; no path or profile is asserted here. -/
theorem balanced_two_weighted_orbit_coverage (F S T : Finset E) (a b : ℕ)
    (ha : 0 < a) (hF : F.Nonempty) (hC : Fᶜ.Nonempty) (hS : S.Nonempty)
    (hstable : ∀ (g : Γ) e,g • e ∈ F ↔ e ∈ F)
    (htransF : ∀ x ∈ F,∀ y ∈ F,∃ g : Γ,g • x=y)
    (htransC : ∀ x ∈ Fᶜ,∀ y ∈ Fᶜ,∃ g : Γ,g • x=y)
    (hbalance : Fᶜ.card*(a*(S∩F).card+b*(T∩F).card)=
      F.card*(a*(S∩Fᶜ).card+b*(T∩Fᶜ).card)) :
    ∃ k : ℕ,0 < k ∧ ∀ e : E,
      a*averagedCoverage (Γ := Γ) S e+b*averagedCoverage (Γ := Γ) T e=k := by
  classical
  let cov (e : E) := a*averagedCoverage (Γ := Γ) S e+b*averagedCoverage (Γ := Γ) T e
  have hstableC (g : Γ) (e : E) : g • e ∈ Fᶜ ↔ e ∈ Fᶜ := by
    simpa only [Finset.mem_compl] using not_congr (hstable g e)
  have equation (A : Finset E)
      (hA : ∀ (g : Γ) e,g • e ∈ A ↔ e ∈ A)
      (ht : ∀ x ∈ A,∀ y ∈ A,∃ g : Γ,g • x=y)
      (e : E) (he : e ∈ A) :
      A.card*cov e=Fintype.card Γ*(a*(S∩A).card+b*(T∩A).card) := by
    dsimp [cov]
    calc
      _ = a*(A.card*averagedCoverage (Γ := Γ) S e)+
          b*(A.card*averagedCoverage (Γ := Γ) T e) := by ring
      _ = _ := by
        rw [orbit_coverage_equation A S hA ht e he,
          orbit_coverage_equation A T hA ht e he]
        ring
  have cross (e f : E) (he : e ∈ F) (hf : f ∈ Fᶜ) : cov e=cov f := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Finset.card_pos.mpr hF) (Finset.card_pos.mpr hC))
    calc
      (F.card*Fᶜ.card)*cov e=Fᶜ.card*(F.card*cov e) := by ring
      _ = Fᶜ.card*(Fintype.card Γ*(a*(S∩F).card+b*(T∩F).card)) := by
        rw [equation F hstable htransF e he]
      _ = Fintype.card Γ*(Fᶜ.card*(a*(S∩F).card+b*(T∩F).card)) := by ring
      _ = Fintype.card Γ*(F.card*(a*(S∩Fᶜ).card+b*(T∩Fᶜ).card)) := by
        rw [hbalance]
      _ = F.card*(Fᶜ.card*cov f) := by
        rw [equation Fᶜ hstableC htransC f hf]
        ring
      _ = (F.card*Fᶜ.card)*cov f := by ring
  have within (A : Finset E)
      (ht : ∀ x ∈ A,∀ y ∈ A,∃ g : Γ,g • x=y)
      (e f : E) (he : e ∈ A) (hf : f ∈ A) : cov e=cov f := by
    obtain ⟨g,rfl⟩ := ht e he f hf
    simp only [cov,averagedCoverage_smul]
  obtain ⟨s,hs⟩ := hS
  have hpos : 0 < cov s := by
    have hv : 0 < averagedCoverage (Γ := Γ) S s := by
      apply Finset.card_pos.mpr
      exact ⟨1,by simpa [averagedCoverage] using hs⟩
    have hfirst := Nat.mul_pos ha hv
    dsimp [cov]
    omega
  refine ⟨cov s,hpos,?_⟩
  intro e
  change cov e=cov s
  by_cases he : e ∈ F <;> by_cases hsF : s ∈ F
  · exact within F htransF e s he hsF
  · exact cross e s he (by simpa using hsF)
  · exact (cross s e hsF (by simpa using he)).symm
  · exact within Fᶜ htransC e s (by simpa using he) (by simpa using hsF)

#print axioms balanced_two_weighted_orbit_coverage
end GillibertFairTraversal
