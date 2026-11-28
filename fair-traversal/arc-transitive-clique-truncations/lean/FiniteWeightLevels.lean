import InvariantThresholdRegularity
import Mathlib.Data.Finset.Sort

/-!
Locally certified ordered distinct values and intrinsic threshold layers.
See the paired clean Lean 4.33.1 check log.
-/

namespace GillibertFairTraversal.FiniteWeightLevels

open SimpleGraph InvariantThresholds

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgeValues (w : Sym2 V → ℝ) : Finset ℝ := by
  classical
  exact (⊤ : SimpleGraph V).edgeFinset.image w

theorem mem_edgeValues_iff (w : Sym2 V → ℝ) (t : ℝ) :
    t ∈ edgeValues w ↔ ∃ a b, a ≠ b ∧ w s(a,b) = t := by
  classical
  constructor
  · intro ht
    obtain ⟨e, he, hw⟩ := Finset.mem_image.mp ht
    revert he hw
    refine Sym2.inductionOn e ?_
    intro a b he hw
    exact ⟨a, b, by simpa using he, hw⟩
  · rintro ⟨a, b, hab, hw⟩
    apply Finset.mem_image.mpr
    exact ⟨s(a,b), by simpa using hab, hw⟩

/-- Exactly the distinct attained nonloop weights, in decreasing order. -/
structure DescendingValues (w : Sym2 V → ℝ) where
  n : ℕ
  value : ℕ → ℝ
  strict : ∀ i j, i < j → j ≤ n → value j < value i
  attained : ∀ i ≤ n, ∃ a b, a ≠ b ∧ w s(a,b) = value i
  covers : ∀ a b, a ≠ b → ∃ i ≤ n, w s(a,b) = value i

theorem exists_descending_values (w : Sym2 V → ℝ) (u v : V) (huv : u ≠ v) :
    Nonempty (DescendingValues w) := by
  classical
  let S := edgeValues w
  have hmem : w s(u,v) ∈ S := (mem_edgeValues_iff w _).mpr ⟨u, v, huv, rfl⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, hmem⟩
  let A : ℕ → ℝ := fun i =>
    if hi : i < S.card then
      S.orderEmbOfFin rfl ⟨S.card - 1 - i, by omega⟩
    else 0
  refine ⟨⟨S.card - 1, A, ?_, ?_, ?_⟩⟩
  · intro i j hij hj
    have hi' : i < S.card := by omega
    have hj' : j < S.card := by omega
    simp only [A, dif_pos hi', dif_pos hj']
    apply (S.orderEmbOfFin rfl).strictMono
    change S.card - 1 - j < S.card - 1 - i
    omega
  · intro i hi
    have hi' : i < S.card := by omega
    apply (mem_edgeValues_iff w _).mp
    change A i ∈ S
    simp only [A, dif_pos hi']
    exact S.orderEmbOfFin_mem rfl _
  · intro a b hab
    have ht : w s(a,b) ∈ S := (mem_edgeValues_iff w _).mpr ⟨a, b, hab, rfl⟩
    let k : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨w s(a,b), ht⟩
    have hk : S.orderEmbOfFin rfl k = w s(a,b) := by
      change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨w s(a,b), ht⟩) : ℝ) = _
      simp
    let i := S.card - 1 - k.val
    have hi : i < S.card := by dsimp [i]; omega
    refine ⟨i, by dsimp [i]; omega, ?_⟩
    have hind : (⟨S.card - 1 - i, by omega⟩ : Fin S.card) = k := by
      apply Fin.ext
      dsimp [i]
      omega
    simpa only [A, dif_pos hi, hind] using hk.symm

namespace DescendingValues

variable {w : Sym2 V → ℝ} (L : DescendingValues w)

def graph (i : ℕ) : SimpleGraph V := thresholdGraph w (L.value i)

noncomputable instance graphAdjDecidable (i : ℕ) : DecidableRel (L.graph i).Adj :=
  Classical.decRel _

def increment (i : ℕ) : ℝ := L.value i - L.value (i + 1)

omit [Fintype V] [DecidableEq V] in
theorem graph_adj_iff_level {a b : V} (hab : a ≠ b)
    {r : ℕ} (hr : r ≤ L.n) (hw : w s(a,b) = L.value r)
    (i : ℕ) (hi : i ≤ L.n) : (L.graph i).Adj a b ↔ r ≤ i := by
  constructor
  · intro h
    by_contra hri
    have hlt := L.strict i r (by omega) hr
    rw [← hw] at hlt
    exact (not_le_of_gt hlt) h.2
  · intro hri
    refine ⟨hab, ?_⟩
    rw [hw]
    by_cases heq : r = i
    · subst r
      exact le_rfl
    · exact le_of_lt (L.strict r i (by omega) hi)

omit [Fintype V] [DecidableEq V] in
theorem increment_pos (i : ℕ) (hi : i < L.n) : 0 < L.increment i := by
  apply sub_pos.mpr
  exact L.strict i (i + 1) (by omega) (by omega)

omit [Fintype V] [DecidableEq V] in
theorem graph_mono (i : ℕ) (hi : i < L.n) : L.graph i ≤ L.graph (i + 1) := by
  intro a b hab
  exact ⟨hab.1, (le_of_lt (L.strict i (i + 1) (by omega) (by omega))).trans hab.2⟩

omit [Fintype V] [DecidableEq V] in
theorem graph_top : L.graph L.n = ⊤ := by
  ext a b
  simp only [SimpleGraph.top_adj]
  constructor
  · exact fun h => h.1
  · intro hab
    obtain ⟨i, hi, hwi⟩ := L.covers a b hab
    refine ⟨hab, ?_⟩
    rw [hwi]
    by_cases hin : i = L.n
    · subst i
      exact le_rfl
    · exact le_of_lt (L.strict i L.n (by omega) le_rfl)

theorem graph_regular (htrans : WeightTransitive w) (u : V) (i : ℕ) :
    ∀ v, (L.graph i).degree v = (L.graph i).degree u := by
  intro v
  exact invariant_threshold_degree_eq w htrans (L.value i) v u

theorem graph_degree_strict (htrans : WeightTransitive w) (u : V)
    (i : ℕ) (hi : i < L.n) :
    (L.graph i).degree u < (L.graph (i + 1)).degree u := by
  obtain ⟨a, b, hab, hw⟩ := L.attained (i + 1) (by omega)
  apply invariant_threshold_degree_strict w htrans (L.value (i + 1)) (L.value i)
  refine ⟨a, b, hab, ?_, ?_⟩
  · exact hw.ge
  · rw [hw]
    exact L.strict i (i + 1) (by omega) (by omega)

theorem graph_degree_pos (htrans : WeightTransitive w) (u : V)
    (i : ℕ) (hi : i ≤ L.n) : 1 ≤ (L.graph i).degree u := by
  obtain ⟨a, b, hab, hw⟩ := L.attained i hi
  have hpos : 0 < (L.graph i).degree a :=
    ((L.graph i).degree_pos_iff_exists_adj a).mpr ⟨b, hab, hw.ge⟩
  rw [L.graph_regular htrans u i a] at hpos
  exact hpos

end DescendingValues

/-- A tail of consecutive differences telescopes without any positivity assumption. -/
theorem tail_increment_sum (a : ℕ → ℝ) (n : ℕ) :
    ∀ r ≤ n, (∑ i ∈ Finset.range n,
      (a i - a (i + 1)) * (if r ≤ i then 1 else 0)) = a r - a n := by
  induction n with
  | zero =>
      intro r hr
      have : r = 0 := by omega
      subst r
      simp
  | succ n ih =>
      intro r hr
      by_cases hrn : r ≤ n
      · rw [Finset.sum_range_succ, ih r hrn]
        simp only [if_pos hrn, mul_one]
        ring
      · have heq : r = n + 1 := by omega
        subst r
        have hzero : (∑ i ∈ Finset.range n,
            (a i - a (i + 1)) * (if n + 1 ≤ i then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hnot : ¬n + 1 ≤ i := by have := Finset.mem_range.mp hi; omega
          simp [hnot]
        rw [Finset.sum_range_succ, hzero]
        simp

namespace DescendingValues

variable {w : Sym2 V → ℝ} (L : DescendingValues w)

omit [Fintype V] [DecidableEq V] in
theorem sum_increments : (∑ i ∈ Finset.range L.n, L.increment i) =
    L.value 0 - L.value L.n := by
  simpa only [increment, Nat.zero_le, if_true, mul_one] using
    tail_increment_sum L.value L.n 0 (Nat.zero_le _)

omit [Fintype V] [DecidableEq V] in
/-- Intrinsic threshold decomposition of EVERY actual nonloop edge weight. -/
theorem weight_representation (a b : V) (hab : a ≠ b) :
    w s(a,b) = L.value L.n + ∑ i ∈ Finset.range L.n,
      L.increment i * (if (L.graph i).Adj a b then 1 else 0) := by
  obtain ⟨r, hr, hw⟩ := L.covers a b hab
  have hsum : (∑ i ∈ Finset.range L.n,
      L.increment i * (if (L.graph i).Adj a b then 1 else 0)) =
      L.value r - L.value L.n := by
    calc
      _ = ∑ i ∈ Finset.range L.n,
          (L.value i - L.value (i + 1)) * (if r ≤ i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [increment, L.graph_adj_iff_level hab hr hw i
          (Nat.le_of_lt (Finset.mem_range.mp hi))]
      _ = L.value r - L.value L.n := tail_increment_sum L.value L.n r hr
  rw [hsum, hw]
  ring

end DescendingValues
end GillibertFairTraversal.FiniteWeightLevels

#print axioms GillibertFairTraversal.FiniteWeightLevels.exists_descending_values
#print axioms GillibertFairTraversal.FiniteWeightLevels.DescendingValues.weight_representation
