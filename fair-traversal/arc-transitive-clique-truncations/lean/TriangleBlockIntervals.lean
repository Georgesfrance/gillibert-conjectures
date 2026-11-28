import Mathlib

namespace GillibertFairTraversal.TriangleTraceability

/-- A colour occurring at most three times cannot form two separate runs
if every occurrence has an immediately adjacent occurrence of that colour. -/
theorem triangle_colour_interval {V : Type*} [DecidableEq V]
    (f : ℕ → V) (n : ℕ)
    (hcap : ∀ v, ((Finset.range n).filter (fun t => f t = v)).card ≤ 3)
    (hnext : ∀ t < n,
      (0 < t ∧ f (t - 1) = f t) ∨ (t + 1 < n ∧ f (t + 1) = f t))
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n)
    (heq : f i = f k) : f j = f i := by
  classical
  by_contra hbad
  have hij' : i < j := by
    by_contra h; have : i = j := by omega
    subst j; exact hbad rfl
  have hjk' : j < k := by
    by_contra h; have : j = k := by omega
    subst k; exact hbad heq.symm
  let L := (Finset.range j).filter (fun t => f t = f i)
  let R := (Finset.Ico (j+1) n).filter (fun t => f t = f i)
  have hL : L.Nonempty := ⟨i, by simp [L, hij']⟩
  have hR : R.Nonempty := ⟨k, by simp [R, hk, hjk', heq.symm]⟩
  let a := L.max' hL
  let b := R.min' hR
  have ha : a < j ∧ f a = f i := by
    have := L.max'_mem hL
    simpa [L, a] using this
  have hb : (j+1 ≤ b ∧ b < n) ∧ f b = f i := by
    have := R.min'_mem hR
    simpa [R, b] using this
  have hleft : 0 < a ∧ f (a-1) = f i := by
    rcases hnext a (by omega) with h | h
    · exact ⟨h.1, h.2.trans ha.2⟩
    · have hac : f (a+1) = f i := h.2.trans ha.2
      by_cases hal : a+1 < j
      · have hm : a+1 ∈ L := by simp [L, hal, hac]
        have := Finset.le_max' L (a+1) hm
        change a+1 ≤ a at this
        omega
      · have : a+1 = j := by omega
        exact (hbad (this ▸ hac)).elim
  have hright : b+1 < n ∧ f (b+1) = f i := by
    rcases hnext b hb.1.2 with h | h
    · have hbc : f (b-1) = f i := h.2.trans hb.2
      by_cases hbl : j+1 ≤ b-1
      · have hm : b-1 ∈ R := by simp [R, hbl, hbc]; omega
        have := Finset.min'_le R (b-1) hm
        change b ≤ b-1 at this
        omega
      · have : b-1 = j := by omega
        exact (hbad (this ▸ hbc)).elim
    · exact ⟨h.1, h.2.trans hb.2⟩
  let T : Finset ℕ := {a-1,a,b,b+1}
  have hT : T ⊆ (Finset.range n).filter (fun t => f t = f i) := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · simp [hleft.2]; omega
    · simp [ha.2]; omega
    · simp [hb.2, hb.1.2]
    · simp [hright.1, hright.2]
  have hcard : T.card = 4 := by
    have h1 : a-1 ≠ a := by omega
    have h2 : a-1 ≠ b := by omega
    have h3 : a-1 ≠ b+1 := by omega
    have h4 : a ≠ b := by omega
    have h5 : a ≠ b+1 := by omega
    simp [T, h1,h2,h3,h4,h5]
  have hc := Finset.card_le_card hT
  have hv := hcap (f i)
  omega

#print axioms triangle_colour_interval
end GillibertFairTraversal.TriangleTraceability
