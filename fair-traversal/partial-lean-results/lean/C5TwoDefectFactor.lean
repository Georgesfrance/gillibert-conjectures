import C5SaturatedFactor

/-! The near-perfect quotient-matching model: two unmatched blocks carry
endpoints, all other blocks use the saturated construction. This proves the
degree pattern and exact maximal external-edge count, NOT connectivity. -/
namespace GillibertFairTraversal.C5TwoDefect
open SimpleGraph C5Saturated

def defectAdj (i j : Port) : Prop :=
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)

def defectMate (i : Port) : Port :=
  if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 4 else 3

instance : DecidableRel defectAdj := fun i j => by unfold defectAdj; infer_instance

private theorem defect_symm : ∀ i j, defectAdj i j → defectAdj j i := by decide
private theorem defect_irrefl : ∀ i, ¬ defectAdj i i := by decide
private theorem ordinary_symm : ∀ i j, internalAdj i j → internalAdj j i := by decide
private theorem ordinary_irrefl : ∀ i, ¬ internalAdj i i := by decide
private theorem defect_iff (i j : Port) :
    defectAdj i j ↔ i ≠ 0 ∧ j = defectMate i := by revert i j; decide
private theorem ordinary_iff (i j : Port) :
    internalAdj i j ↔ if i = 0 then j = 1 ∨ j = 4 else j = localMate i := by
  revert i j; decide

variable {B : Type*} [Fintype B] [DecidableEq B]
variable (D : Finset B)

def active (x : B × Port) : Prop := x.1 ∈ D ∨ x.2 ≠ 0

def internalGraph : SimpleGraph (B × Port) where
  Adj x y := x.1 = y.1 ∧ if x.1 ∈ D then defectAdj x.2 y.2 else internalAdj x.2 y.2
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rw [← h.1]
    by_cases hd : x.1 ∈ D
    · simpa [hd] using defect_symm _ _ (by simpa [hd] using h.2)
    · simpa [hd] using ordinary_symm _ _ (by simpa [hd] using h.2)⟩
  loopless := ⟨by
    intro x h
    by_cases hd : x.1 ∈ D
    · exact defect_irrefl x.2 (by simpa [hd] using h.2)
    · exact ordinary_irrefl x.2 (by simpa [hd] using h.2)⟩

variable (τ : B × Port → B × Port) (hinv : Function.Involutive τ)
variable (hcross : ∀ x, (τ x).1 ≠ x.1)
variable (hkeep : ∀ x, active D (τ x) ↔ active D x)

def keptMatching : SimpleGraph (B × Port) where
  Adj x y := τ x = y ∧ active D x
  symm := ⟨by
    intro x y h
    obtain ⟨rfl,hx⟩ := h
    exact ⟨hinv x,(hkeep x).mpr hx⟩⟩
  loopless := ⟨by intro x h; exact hcross x (congrArg Prod.fst h.1)⟩

def twoDefectFactor : SimpleGraph (B × Port) :=
  internalGraph D ⊔ keptMatching D τ hinv hcross hkeep

noncomputable instance : DecidableRel (internalGraph D).Adj := Classical.decRel _
noncomputable instance : DecidableRel (keptMatching D τ hinv hcross hkeep).Adj := Classical.decRel _
noncomputable instance : DecidableRel (twoDefectFactor D τ hinv hcross hkeep).Adj := Classical.decRel _

omit [Fintype B] in
theorem twoDefectFactor_le_ambient :
    twoDefectFactor D τ hinv hcross hkeep ≤ C5Saturated.ambientGraph τ hinv hcross := by
  intro x y h
  rcases h with h | h
  · left
    refine ⟨h.1, ?_⟩
    have hd : ∀ i j : Port, defectAdj i j → cycleAdj i j := by decide
    have ho : ∀ i j : Port, internalAdj i j → cycleAdj i j := by decide
    by_cases hx : x.1 ∈ D
    · exact hd _ _ (by simpa [hx] using h.2)
    · exact ho _ _ (by simpa [hx] using h.2)
  · exact Or.inr h.1

omit [Fintype B] in
theorem twoDefectFactor_inf_external :
    twoDefectFactor D τ hinv hcross hkeep ⊓ C5Saturated.externalGraph τ hinv hcross =
      keptMatching D τ hinv hcross hkeep := by
  ext x y
  constructor
  · rintro ⟨h | h,he⟩
    · exact False.elim (hcross x (he ▸ h.1.symm))
    · exact h
  · intro h; exact ⟨Or.inr h,h.1⟩

theorem twoDefectFactor_neighborFinset (x : B × Port) :
    (twoDefectFactor D τ hinv hcross hkeep).neighborFinset x =
    if x.1 ∈ D then
      if x.2 = 0 then {τ x} else {(x.1,defectMate x.2),τ x}
    else
      if x.2 = 0 then {(x.1,1),(x.1,4)} else {(x.1,localMate x.2),τ x} := by
  classical
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with ⟨b,i⟩
  rcases y with ⟨d,j⟩
  by_cases hd : b ∈ D <;> by_cases hi : i = 0 <;>
    simp [twoDefectFactor, internalGraph, keptMatching, active, defect_iff,
      ordinary_iff, hd, hi, Prod.mk.injEq, eq_comm]
  all_goals tauto

theorem twoDefectFactor_degree (x : B × Port) :
    (twoDefectFactor D τ hinv hcross hkeep).degree x =
      if x.1 ∈ D ∧ x.2 = 0 then 1 else 2 := by
  classical
  change ((twoDefectFactor D τ hinv hcross hkeep).neighborFinset x).card = _
  rw [twoDefectFactor_neighborFinset]
  have hd : (x.1,defectMate x.2) ≠ τ x := by
    intro he; exact hcross x (congrArg Prod.fst he).symm
  have ho : (x.1,localMate x.2) ≠ τ x := by
    intro he; exact hcross x (congrArg Prod.fst he).symm
  by_cases hb : x.1 ∈ D <;> by_cases hp : x.2 = 0 <;>
    simp [hb,hp,hd,ho,Prod.mk.injEq]

theorem keptMatching_degree (x : B × Port) :
    (keptMatching D τ hinv hcross hkeep).degree x =
      if x.1 ∈ D then 1 else if x.2 = 0 then 0 else 1 := by
  classical
  have he : (keptMatching D τ hinv hcross hkeep).neighborFinset x =
      if active D x then {τ x} else ∅ := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    by_cases h : active D x <;> simp [keptMatching,h,eq_comm]
  change ((keptMatching D τ hinv hcross hkeep).neighborFinset x).card = _
  rw [he]
  by_cases hb : x.1 ∈ D <;> by_cases hp : x.2 = 0 <;> simp [active,hb,hp]

theorem keptMatching_degree_sum :
    (∑ x : B × Port, (keptMatching D τ hinv hcross hkeep).degree x) =
      4 * Fintype.card B + D.card := by
  classical
  simp_rw [keptMatching_degree]
  rw [Fintype.sum_prod_type]
  have hp : (∑ r : Port, if r = 0 then 0 else 1 : ℕ) = 4 := by decide
  have hi (b : B) : (∑ r : Port, if b ∈ D then 1 else if r = 0 then 0 else 1 : ℕ) =
      4 + if b ∈ D then 1 else 0 := by
    by_cases hb : b ∈ D
    · simp [hb]
    · simpa [hb] using hp
  simp_rw [hi]
  have hh : (∑ b : B, if b ∈ D then 1 else 0 : ℕ) = D.card := by simp
  rw [Finset.sum_add_distrib,hh]
  simp [Nat.mul_comm]

theorem keptMatching_card_edges (hD : D.card = 2) :
    (keptMatching D τ hinv hcross hkeep).edgeFinset.card = 2 * Fintype.card B + 1 := by
  classical
  have hh := (keptMatching D τ hinv hcross hkeep).sum_degrees_eq_twice_card_edges
  rw [keptMatching_degree_sum,hD] at hh
  omega

/-- Exact degree pattern and maximal matching-edge count of the two-defect
construction. Connectivity, hence the actual Hamiltonian-path conclusion,
is deliberately not assumed or asserted. -/
theorem twoDefectFactor_spec (hD : D.card = 2) :
    twoDefectFactor D τ hinv hcross hkeep ≤ C5Saturated.ambientGraph τ hinv hcross ∧
    (∀ x, (twoDefectFactor D τ hinv hcross hkeep).degree x =
      if x.1 ∈ D ∧ x.2 = 0 then 1 else 2) ∧
    (twoDefectFactor D τ hinv hcross hkeep ⊓ C5Saturated.externalGraph τ hinv hcross).edgeFinset.card =
      2 * Fintype.card B + 1 := by
  classical
  refine ⟨twoDefectFactor_le_ambient D τ hinv hcross hkeep,?_,?_⟩
  · exact twoDefectFactor_degree D τ hinv hcross hkeep
  · have he : (twoDefectFactor D τ hinv hcross hkeep ⊓ C5Saturated.externalGraph τ hinv hcross).edgeFinset =
        (keptMatching D τ hinv hcross hkeep).edgeFinset := by
      ext e
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset,twoDefectFactor_inf_external]
    rw [he]
    exact keptMatching_card_edges D τ hinv hcross hkeep hD

omit [Fintype B] [DecidableEq B] in
theorem endpoint_card (hD : D.card = 2) : (D.product {(0 : Port)}).card = 2 := by
  simpa using hD

#print axioms twoDefectFactor_degree
#print axioms keptMatching_card_edges
#print axioms twoDefectFactor_spec
end GillibertFairTraversal.C5TwoDefect
