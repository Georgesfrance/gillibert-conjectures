import CompleteWeightReindexing
import FixedEndpointConstantRow

/-!
Locally certified arbitrary ports, with all coordinate choices transported by
actual equivalences. No published dependency is modified.
-/

namespace GillibertFairTraversal.ArbitraryPortWeightedPaths

open SimpleGraph TwoValueFreeGain IntrinsicTwoValueGain
open ResidualPermutationWalk DeletedPortResidualMean CompleteWeightReindexing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A true Hamiltonian path between any two distinct prescribed ports reaches D. -/
theorem exists_fixed_endpoint_path_ge_row
    (w : Sym2 V → ℝ) (D : ℝ) (hrows : ∀ v, rowWeight w v = D)
    (hd : 3 ≤ Fintype.card V) (r t : V) (hrt : r ≠ t) :
    ∃ p : (⊤ : SimpleGraph V).Walk r t, p.IsHamiltonian ∧ D ≤ walkWeight w p := by
  classical
  let I := AfterTwo r t hrt
  let E : Ports I ≃ V := twoMarkedEquiv r t hrt
  have hcard : Fintype.card I + 2 = Fintype.card V := by
    have h := Fintype.card_congr E
    simp only [Fintype.card_option] at h
    omega
  let m := Fintype.card I - 1
  have hm : Fintype.card I = m + 1 := by dsimp [m]; omega
  let e : Fin (m + 1) ≃ I := (Fintype.equivFinOfCardEq hm).symm
  let W := pullbackWeight E w
  have hW : ∀ i : I, rowWeight W (some (some i)) = D := by
    intro i
    rw [rowWeight_pullback]
    exact hrows _
  obtain ⟨p, hp, hbound⟩ :=
    FixedEndpointConstantRow.exists_actual_fixed_endpoint_path_ge_row m e W D hW
  have hEr : E none = r := twoMarkedEquiv_none r t hrt
  have hEt : E (some none) = t := twoMarkedEquiv_some_none r t hrt
  let q : (⊤ : SimpleGraph V).Walk r t :=
    (p.map (completeEquivIso E).toHom).copy hEr hEt
  have hq : q.IsHamiltonian := hamiltonian_copy _
    (hp.map (completeEquivIso E).toHom E.bijective) hEr hEt
  have hweight : walkWeight w q = walkWeight W p :=
    (CompleteWeightReindexing.walkWeight_copy w _ hEr hEt).trans (walkWeight_map_equiv E w p)
  exact ⟨q, hq, hweight.symm ▸ hbound⟩

/-- Residual HIGH estimate on arbitrary full ports after removing s.
There are no transitivity or sign hypotheses: only constant real rows. -/
theorem exists_deleted_port_path_ge_mean
    (w : Sym2 V → ℝ) (D : ℝ) (hrows : ∀ v, rowWeight w v = D)
    (hd : 4 ≤ Fintype.card V) (s r t : V)
    (hrs : r ≠ s) (hts : t ≠ s) (hrt : r ≠ t) :
    ∃ p : (⊤ : SimpleGraph {v : V // v ≠ s}).Walk ⟨r, hrs⟩ ⟨t, hts⟩,
      p.IsHamiltonian ∧
      D + (w s(s,r) + w s(s,t) - D) / ((Fintype.card V - 3 : ℕ) : ℝ) ≤
        walkWeight (pullbackWeight Subtype.val w) p := by
  classical
  let A := {v : V // v ≠ s}
  let rA : A := ⟨r, hrs⟩
  let tA : A := ⟨t, hts⟩
  have hrtA : rA ≠ tA := fun h => hrt (congrArg Subtype.val h)
  let I := AfterTwo rA tA hrtA
  let R : Ports I ≃ A := twoMarkedEquiv rA tA hrtA
  let E : FullPorts I ≃ V := (Equiv.optionCongr R).trans (Equiv.optionSubtypeNe s)
  have hEs : E none = s := rfl
  have hE_some (x : Ports I) : E (some x) = (R x).val := rfl
  have hRr : R none = rA := twoMarkedEquiv_none rA tA hrtA
  have hRt : R (some none) = tA := twoMarkedEquiv_some_none rA tA hrtA
  have hEr : E (some none) = r := (hE_some none).trans (congrArg Subtype.val hRr)
  have hEt : E (some (some none)) = t :=
    (hE_some (some none)).trans (congrArg Subtype.val hRt)
  have hcard : Fintype.card I + 3 = Fintype.card V := by
    have h := Fintype.card_congr E
    simp only [Fintype.card_option] at h
    omega
  let m := Fintype.card I - 1
  have hm : Fintype.card I = m + 1 := by dsimp [m]; omega
  have hden : m + 1 = Fintype.card V - 3 := by omega
  let e : Fin (m + 1) ≃ I := (Fintype.equivFinOfCardEq hm).symm
  let W := pullbackWeight E w
  have hW : ∀ x, rowWeight W x = D := by
    intro x
    rw [rowWeight_pullback]
    exact hrows _
  obtain ⟨p, hp, hbound⟩ := exists_actual_residual_path_ge_mean m e W D hW
  let wA : Sym2 A → ℝ := pullbackWeight Subtype.val w
  have hcompat : pullbackWeight R wA = residualWeight W := by
    funext z
    refine Sym2.inductionOn z ?_
    intro x y
    simp only [pullbackWeight, residualWeight, wA, W, Sym2.map_mk, hE_some]
  let q : (⊤ : SimpleGraph A).Walk rA tA :=
    (p.map (completeEquivIso R).toHom).copy hRr hRt
  have hq : q.IsHamiltonian := hamiltonian_copy _
    (hp.map (completeEquivIso R).toHom R.bijective) hRr hRt
  have hweight : walkWeight wA q = walkWeight (residualWeight W) p := by
    rw [show walkWeight wA q = walkWeight (pullbackWeight R wA) p from
      (CompleteWeightReindexing.walkWeight_copy wA _ hRr hRt).trans (walkWeight_map_equiv R wA p), hcompat]
  have hB : W s(none,some none) + W s(none,some (some none)) =
      w s(s,r) + w s(s,t) := by
    simp only [W, pullbackWeight, Sym2.map_mk, hEs, hEr, hEt]
  rw [hB, hden, ← hweight] at hbound
  exact ⟨q, hq, hbound⟩

end GillibertFairTraversal.ArbitraryPortWeightedPaths

#print axioms GillibertFairTraversal.ArbitraryPortWeightedPaths.exists_fixed_endpoint_path_ge_row
#print axioms GillibertFairTraversal.ArbitraryPortWeightedPaths.exists_deleted_port_path_ge_mean
