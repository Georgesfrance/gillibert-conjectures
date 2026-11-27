import Mathlib

/-! A general saturated spanning two-factor for pentagons plus an external matching.
Ports are rotated so that the chosen quotient perfect matching uses port zero.
The compatibility hypothesis says exactly that the external matching pairs these
chosen ports. No vertex transitivity or finite6250 certificate is assumed. -/
namespace GillibertFairTraversal.C5Saturated
open SimpleGraph

abbrev Port := Fin 5

def internalAdj (i j : Port) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

def cycleAdj (i j : Port) : Prop := i + 1 = j ∨ j + 1 = i

instance : DecidableRel internalAdj := fun i j => by
  unfold internalAdj
  infer_instance

instance : DecidableRel cycleAdj := fun i j => by
  unfold cycleAdj
  infer_instance

private theorem internal_symm : ∀ i j, internalAdj i j → internalAdj j i := by
  intro i j h
  simp only [internalAdj] at h ⊢
  tauto

private theorem internal_irrefl : ∀ i, ¬ internalAdj i i := by decide
private theorem cycle_symm : ∀ i j, cycleAdj i j → cycleAdj j i := by
  intro i j h
  exact h.symm
private theorem cycle_irrefl : ∀ i, ¬ cycleAdj i i := by decide

variable {B : Type*} [Fintype B] [DecidableEq B]

def internalGraph : SimpleGraph (B × Port) where
  Adj x y := x.1 = y.1 ∧ internalAdj x.2 y.2
  symm := ⟨by intro x y h; exact ⟨h.1.symm, internal_symm _ _ h.2⟩⟩
  loopless := ⟨by intro x h; exact internal_irrefl x.2 h.2⟩

def pentagonGraph : SimpleGraph (B × Port) where
  Adj x y := x.1 = y.1 ∧ cycleAdj x.2 y.2
  symm := ⟨by intro x y h; exact ⟨h.1.symm, cycle_symm _ _ h.2⟩⟩
  loopless := ⟨by intro x h; exact cycle_irrefl x.2 h.2⟩

variable (τ : B × Port → B × Port)
variable (hinv : Function.Involutive τ)
variable (hcross : ∀ x, (τ x).1 ≠ x.1)
variable (hzero : ∀ x, (τ x).2 = 0 ↔ x.2 = 0)

def externalGraph : SimpleGraph (B × Port) where
  Adj x y := τ x = y
  symm := ⟨by
    intro x y h
    subst y
    exact hinv x⟩
  loopless := ⟨by
    intro x h
    exact hcross x (congrArg Prod.fst h)⟩

def keptMatching : SimpleGraph (B × Port) where
  Adj x y := τ x = y ∧ x.2 ≠ 0
  symm := ⟨by
    intro x y h
    obtain ⟨rfl, hx⟩ := h
    exact ⟨hinv x, fun hz => hx ((hzero x).mp hz)⟩⟩
  loopless := ⟨by
    intro x h
    exact hcross x (congrArg Prod.fst h.1)⟩

def saturatedFactor : SimpleGraph (B × Port) :=
  internalGraph ⊔ keptMatching τ hinv hcross hzero

def ambientGraph : SimpleGraph (B × Port) :=
  pentagonGraph ⊔ externalGraph τ hinv hcross

instance : DecidableRel (internalGraph (B := B)).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ internalAdj x.2 y.2))

instance : DecidableRel (pentagonGraph (B := B)).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ cycleAdj x.2 y.2))

instance : DecidableRel (externalGraph τ hinv hcross).Adj := fun x y =>
  inferInstanceAs (Decidable (τ x = y))

instance : DecidableRel (keptMatching τ hinv hcross hzero).Adj := fun x y =>
  inferInstanceAs (Decidable (τ x = y ∧ x.2 ≠ 0))

instance : DecidableRel (saturatedFactor τ hinv hcross hzero).Adj :=
  inferInstanceAs (DecidableRel (internalGraph ⊔ keptMatching τ hinv hcross hzero).Adj)

omit [Fintype B] [DecidableEq B] in
theorem saturatedFactor_le_ambient :
    saturatedFactor τ hinv hcross hzero ≤ ambientGraph τ hinv hcross := by
  intro x y h
  rcases h with h | h
  · left
    refine ⟨h.1, ?_⟩
    have hh : ∀ i j : Port, internalAdj i j → cycleAdj i j := by decide
    exact hh _ _ h.2
  · exact Or.inr h.1

omit [Fintype B] [DecidableEq B] in
theorem saturatedFactor_inf_external :
    saturatedFactor τ hinv hcross hzero ⊓ externalGraph τ hinv hcross =
      keptMatching τ hinv hcross hzero := by
  ext x y
  constructor
  · rintro ⟨h | h, he⟩
    · exact False.elim (hcross x (he ▸ h.1.symm))
    · exact h
  · intro h
    exact ⟨Or.inr h, h.1⟩

def localMate (i : Port) : Port := if i = 2 then 3 else if i = 3 then 2 else 0

private theorem internalAdj_iff (i j : Port) :
    internalAdj i j ↔ if i = 0 then j = 1 ∨ j = 4 else j = localMate i := by
  revert i j
  decide

theorem saturatedFactor_neighborFinset (x : B × Port) :
    (saturatedFactor τ hinv hcross hzero).neighborFinset x =
      if x.2 = 0 then {(x.1,1),(x.1,4)} else {(x.1,localMate x.2),τ x} := by
  classical
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  rcases x with ⟨b,i⟩
  rcases y with ⟨d,j⟩
  by_cases h : i = 0
  · simp [saturatedFactor, internalGraph,
      keptMatching, internalAdj_iff, h, Prod.mk.injEq, eq_comm]
    tauto
  · simp [saturatedFactor, internalGraph,
      keptMatching, internalAdj_iff, h, Prod.mk.injEq, eq_comm]

theorem saturatedFactor_degree (x : B × Port) :
    (saturatedFactor τ hinv hcross hzero).degree x = 2 := by
  classical
  change ((saturatedFactor τ hinv hcross hzero).neighborFinset x).card = 2
  rw [saturatedFactor_neighborFinset]
  by_cases h : x.2 = 0
  · simp [h, Prod.mk.injEq]
  · have hn : (x.1,localMate x.2) ≠ τ x := by
      intro he
      exact hcross x (congrArg Prod.fst he).symm
    simp [h,hn]

theorem keptMatching_degree (x : B × Port) :
    (keptMatching τ hinv hcross hzero).degree x = if x.2 = 0 then 0 else 1 := by
  classical
  have he : (keptMatching τ hinv hcross hzero).neighborFinset x =
      if x.2 = 0 then ∅ else {τ x} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    by_cases hx : x.2 = 0 <;>
      simp [keptMatching, hx, eq_comm]
  change ((keptMatching τ hinv hcross hzero).neighborFinset x).card = _
  rw [he]
  split_ifs <;> simp

theorem keptMatching_card_edges :
    (keptMatching τ hinv hcross hzero).edgeFinset.card = 2 * Fintype.card B := by
  classical
  have hh := (keptMatching τ hinv hcross hzero).sum_degrees_eq_twice_card_edges
  simp_rw [keptMatching_degree] at hh
  rw [Fintype.sum_prod_type] at hh
  have hp : (∑ r : Port, if r = 0 then 0 else 1 : ℕ) = 4 := by decide
  simp_rw [hp] at hh
  simp at hh
  omega

theorem saturatedFactor_card_edges :
    (saturatedFactor τ hinv hcross hzero).edgeFinset.card = 5 * Fintype.card B := by
  classical
  have hh := (saturatedFactor τ hinv hcross hzero).sum_degrees_eq_twice_card_edges
  simp_rw [saturatedFactor_degree] at hh
  simp at hh
  omega

/-- The explicit construction is a spanning degree-two subgraph, and its
intersection with the external matching has exactly two edges per block. -/
theorem saturatedFactor_spec :
    saturatedFactor τ hinv hcross hzero ≤ ambientGraph τ hinv hcross ∧
    (∀ x, (saturatedFactor τ hinv hcross hzero).degree x = 2) ∧
    (saturatedFactor τ hinv hcross hzero ⊓ externalGraph τ hinv hcross).edgeFinset.card =
      2 * Fintype.card B := by
  refine ⟨saturatedFactor_le_ambient τ hinv hcross hzero,
    saturatedFactor_degree τ hinv hcross hzero, ?_⟩
  have he : (saturatedFactor τ hinv hcross hzero ⊓ externalGraph τ hinv hcross).edgeFinset =
      (keptMatching τ hinv hcross hzero).edgeFinset := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    rw [saturatedFactor_inf_external]
  rw [he]
  exact keptMatching_card_edges τ hinv hcross hzero

def omittedBlockMate (b : B) : B := (τ (b,0)).1

omit [Fintype B] [DecidableEq B] in
include hinv hzero in
theorem omittedBlockMate_involutive : Function.Involutive (omittedBlockMate τ) := by
  intro b
  have hz : (τ (b,0)).2 = 0 := (hzero (b,0)).mpr rfl
  have he : τ (b,0) = (omittedBlockMate τ b,0) := Prod.ext rfl hz
  have hi : τ (omittedBlockMate τ b,0) = (b,0) := by
    rw [← he]
    exact hinv (b,0)
  exact congrArg Prod.fst hi

omit [Fintype B] [DecidableEq B] in
include hcross in
theorem omittedBlockMate_ne (b : B) : omittedBlockMate τ b ≠ b := hcross (b,0)

#print axioms saturatedFactor_degree
#print axioms keptMatching_card_edges
#print axioms saturatedFactor_spec
#print axioms omittedBlockMate_involutive
end GillibertFairTraversal.C5Saturated
