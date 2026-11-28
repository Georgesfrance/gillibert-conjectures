import TwoValueWeightedFreeGain
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Locally certified with Lean 4.33.1; see the paired successful check log.
Intrinsic two-value local gain: the statement supplies only real edge
weights and their common row sum, not an auxiliary graph or its degree.
Previously certified dependencies are read-only.
-/

namespace GillibertFairTraversal.IntrinsicTwoValueGain

open SimpleGraph TwoValueFreeGain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real sum over all distinct neighbours in the ambient complete graph. -/
def rowWeight (w : Sym2 V → ℝ) (a : V) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, w s(a,b)

/-- Intrinsically recover the graph consisting of the high-weight edges. -/
def highGraph (w : Sym2 V → ℝ) (hi : ℝ) : SimpleGraph V where
  Adj a b := a ≠ b ∧ w s(a,b) = hi
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    exact (congrArg w (Sym2.eq_swap : s(b,a) = s(a,b))).trans h.2⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

noncomputable instance highGraphAdjDecidable (w : Sym2 V → ℝ) (hi : ℝ) :
    DecidableRel (highGraph w hi).Adj := Classical.decRel _

omit [Fintype V] [DecidableEq V] in
theorem weight_highGraph_representation (w : Sym2 V → ℝ) (lo hi : ℝ)
    (hvalues : ∀ a b, a ≠ b → w s(a,b) = lo ∨ w s(a,b) = hi) :
    ∀ a b, a ≠ b → w s(a,b) = if (highGraph w hi).Adj a b then hi else lo := by
  intro a b hab
  by_cases h : (highGraph w hi).Adj a b
  · simpa only [if_pos h] using h.2
  · rw [if_neg h]
    rcases hvalues a b hab with hlo | hhi
    · exact hlo
    · exact (h ⟨hab, hhi⟩).elim

/-- The intrinsic row sum determines the degree of the high graph. -/
theorem rowWeight_eq_degree (w : Sym2 V → ℝ) (lo hi : ℝ)
    (hvalues : ∀ a b, a ≠ b → w s(a,b) = lo ∨ w s(a,b) = hi)
    (a : V) :
    rowWeight w a = ((Fintype.card V - 1 : ℕ) : ℝ) * lo +
      ((highGraph w hi).degree a : ℝ) * (hi - lo) := by
  classical
  let H := highGraph w hi
  let S : Finset V := Finset.univ.erase a
  have hfilter : S.filter (fun b => H.Adj a b) = H.neighborFinset a := by
    ext b
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  have hindicator :
      (∑ b ∈ S, if H.Adj a b then (1 : ℝ) else 0) = (H.degree a : ℝ) := by
    calc
      (∑ b ∈ S, if H.Adj a b then (1 : ℝ) else 0) =
          ∑ b ∈ S.filter (fun b => H.Adj a b), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = (H.degree a : ℝ) := by simp [hfilter]
  have hpoint : ∀ b ∈ S, w s(a,b) =
      lo + (hi - lo) * (if H.Adj a b then (1 : ℝ) else 0) := by
    intro b hb
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [weight_highGraph_representation w lo hi hvalues a b hab]
    by_cases h : H.Adj a b <;> simp [H, h]
  calc
    rowWeight w a = ∑ b ∈ S,
        (lo + (hi - lo) * (if H.Adj a b then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl hpoint
    _ = (S.card : ℝ) * lo + (hi - lo) *
        (∑ b ∈ S, if H.Adj a b then (1 : ℝ) else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ = ((Fintype.card V - 1 : ℕ) : ℝ) * lo +
        (H.degree a : ℝ) * (hi - lo) := by
      rw [hindicator]
      simp only [S, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      ring

/-- Exactly two actual edge values and equal real rows imply regularity
of the intrinsically recovered high graph. -/
theorem highGraph_degree_eq (w : Sym2 V → ℝ) (lo hi D : ℝ)
    (hlohi : lo < hi)
    (hvalues : ∀ a b, a ≠ b → w s(a,b) = lo ∨ w s(a,b) = hi)
    (hrows : ∀ a, rowWeight w a = D) (a b : V) :
    (highGraph w hi).degree a = (highGraph w hi).degree b := by
  have ha := rowWeight_eq_degree w lo hi hvalues a
  have hb := rowWeight_eq_degree w lo hi hvalues b
  rw [hrows a] at ha
  rw [hrows b] at hb
  have hmul : ((highGraph w hi).degree a : ℝ) * (hi - lo) =
      ((highGraph w hi).degree b : ℝ) * (hi - lo) := by
    linarith
  have hcast : ((highGraph w hi).degree a : ℝ) =
      ((highGraph w hi).degree b : ℝ) :=
    mul_right_cancel₀ (ne_of_gt (sub_pos.mpr hlohi)) hmul
  exact_mod_cast hcast

/-- Intrinsic free-end gain: no auxiliary graph, regular degree, or orbit
description is an input. Both real values must occur on nonloop edges. -/
theorem exists_intrinsic_two_value_hamiltonian_gain
    (w : Sym2 V → ℝ) (lo hi D : ℝ) (hlohi : lo < hi)
    (hvalues : ∀ a b, a ≠ b → w s(a,b) = lo ∨ w s(a,b) = hi)
    (hrows : ∀ a, rowWeight w a = D)
    (hexhi : ∃ a b, a ≠ b ∧ w s(a,b) = hi)
    (hexlo : ∃ a b, a ≠ b ∧ w s(a,b) = lo) (u : V) :
    ∃ (v : V) (p : (⊤ : SimpleGraph V).Walk u v), p.IsHamiltonian ∧
      D + (hi - lo) ≤ walkWeight w p := by
  classical
  obtain ⟨a₀, b₀, hab₀, hhi⟩ := hexhi
  obtain ⟨a₁, b₁, hab₁, hlo⟩ := hexlo
  let H := highGraph w hi
  let k := H.degree a₀
  have hreg : ∀ a, H.degree a = k := fun a =>
    highGraph_degree_eq w lo hi D hlohi hvalues hrows a a₀
  have hk : 1 ≤ k := by
    have hpos : 0 < H.degree a₀ :=
      (H.degree_pos_iff_exists_adj a₀).mpr ⟨b₀, hab₀, hhi⟩
    exact hpos
  have hnotadj : ¬H.Adj a₁ b₁ := by
    intro h
    have heq : lo = hi := hlo.symm.trans h.2
    exact (ne_of_lt hlohi) heq
  have hnotuniversal : ¬H.IsUniversal a₁ := fun h => hnotadj (h hab₁)
  have hproper : k + 1 < Fintype.card V := by
    have hlt := (H.degree_lt_card_sub_one a₁).mpr hnotuniversal
    rw [hreg a₁] at hlt
    omega
  obtain ⟨v, p, hp, hgain⟩ := exists_weighted_hamiltonian_gain H hreg hk hproper
    w lo hi hlohi (weight_highGraph_representation w lo hi hvalues) u
  have hD : D = ((Fintype.card V - 1 : ℕ) : ℝ) * lo + (k : ℝ) * (hi - lo) := by
    rw [← hrows a₀, rowWeight_eq_degree w lo hi hvalues a₀]
  refine ⟨v, p, hp, ?_⟩
  rwa [← hD] at hgain

end GillibertFairTraversal.IntrinsicTwoValueGain

#print axioms GillibertFairTraversal.IntrinsicTwoValueGain.exists_intrinsic_two_value_hamiltonian_gain
