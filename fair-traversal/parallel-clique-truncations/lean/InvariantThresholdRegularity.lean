import IntrinsicTwoValueFreeGain

namespace GillibertFairTraversal.InvariantThresholds
open SimpleGraph

def thresholdGraph {V : Type*} (w : Sym2 V → ℝ) (t : ℝ) : SimpleGraph V where
  Adj a b := a ≠ b ∧ t ≤ w s(a,b)
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

noncomputable instance thresholdGraphAdjDecidable {V : Type*}
    (w : Sym2 V → ℝ) (t : ℝ) : DecidableRel (thresholdGraph w t).Adj :=
  Classical.decRel _

/-- The transitivity actually used by the local weighted argument;
no finite acting group or weights on diagonal loops are required. -/
def WeightTransitive {V : Type*} (w : Sym2 V → ℝ) : Prop :=
  ∀ x y, ∃ e : V ≃ V,e x = y ∧
    ∀ a b,a ≠ b → w s(e a,e b) = w s(a,b)

def thresholdIso {V : Type*} (w : Sym2 V → ℝ) (t : ℝ) (e : V ≃ V)
    (he : ∀ a b,a ≠ b → w s(e a,e b) = w s(a,b)) :
    thresholdGraph w t ≃g thresholdGraph w t where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have hab : a ≠ b := fun hh => h.1 (congrArg e hh)
      refine ⟨hab,?_⟩
      have hw := h.2
      change t ≤ w s(e a,e b) at hw
      rwa [he a b hab] at hw
    · intro h
      refine ⟨fun hh => h.1 (e.injective hh),?_⟩
      rw [he a b h.1]
      exact h.2

/-- Every attained threshold layer of a transitive invariant weighting
is genuinely regular. -/
theorem invariant_threshold_degree_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (htrans : WeightTransitive w) (t : ℝ) (u v : V) :
    (thresholdGraph w t).degree u = (thresholdGraph w t).degree v := by
  obtain ⟨e,heu,he⟩ := htrans u v
  let φ := thresholdIso w t e he
  have hdeg := φ.degree_eq u
  change (thresholdGraph w t).degree (e u) = (thresholdGraph w t).degree u at hdeg
  rw [heu] at hdeg
  exact hdeg.symm

/-- Adding an actually attained nonloop value strictly raises the
common layer degree. This supplies the strict inequalities needed by
the finite regular-layer lifting induction. -/
theorem invariant_threshold_degree_strict
    {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (htrans : WeightTransitive w) (lo hi : ℝ)
    (hex : ∃ a b,a ≠ b ∧ lo ≤ w s(a,b) ∧ w s(a,b) < hi) (u : V) :
    (thresholdGraph w hi).degree u < (thresholdGraph w lo).degree u := by
  classical
  obtain ⟨a,b,hab,hlo,hhi⟩ := hex
  let L := thresholdGraph w lo
  let H := thresholdGraph w hi
  have hthreshold : lo < hi := lt_of_le_of_lt hlo hhi
  have hs : H.neighborFinset a ⊆ L.neighborFinset a := by
    intro z hz
    have hh := (H.mem_neighborFinset a z).mp hz
    apply (L.mem_neighborFinset a z).mpr
    exact ⟨hh.1,(le_of_lt hthreshold).trans hh.2⟩
  have hbL : b ∈ L.neighborFinset a :=
    (L.mem_neighborFinset a b).mpr ⟨hab,hlo⟩
  have hbH : b ∉ H.neighborFinset a := by
    intro hb
    exact (not_le_of_gt hhi) ((H.mem_neighborFinset a b).mp hb).2
  have hproper : H.neighborFinset a ⊂ L.neighborFinset a :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hs,by
      intro heq
      apply hbH
      rw [heq]
      exact hbL⟩
  have hc := Finset.card_lt_card hproper
  rw [H.card_neighborFinset_eq_degree,L.card_neighborFinset_eq_degree] at hc
  change (thresholdGraph w hi).degree a < (thresholdGraph w lo).degree a at hc
  rw [invariant_threshold_degree_eq w htrans hi u a,
    invariant_threshold_degree_eq w htrans lo u a]
  exact hc

#print axioms invariant_threshold_degree_eq
#print axioms invariant_threshold_degree_strict
end GillibertFairTraversal.InvariantThresholds
