import Mathlib

/-! Auxiliary finite-index bookkeeping for actual concatenated paths.
No graph, path, or desired coverage profile is asserted in this module. -/
namespace GillibertFairTraversal.OddGPCRT

def stepBlockEquiv (A D q : ℕ) (hA : 0 < A) :
    (Fin (A-1) ⊕ (Fin q × Fin D)) ≃ Fin (A+q*D-1) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega : A-1+q*D=A+q*D-1)))

theorem stepBlockEquiv_inl_val (A D q : ℕ) (hA : 0 < A) (i : Fin (A-1)) :
    (stepBlockEquiv A D q hA (Sum.inl i)).val=i.val := rfl

theorem stepBlockEquiv_inr_val (A D q : ℕ) (hA : 0 < A) (j : Fin q) (i : Fin D) :
    (stepBlockEquiv A D q hA (Sum.inr (j,i))).val=A-1+(i.val+D*j.val) := rfl

theorem card_filter_step_blocks (A D q : ℕ) (hA : 0 < A)
    (P : Fin (A+q*D-1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card=
      (Finset.univ.filter fun i : Fin (A-1) =>
        P (stepBlockEquiv A D q hA (Sum.inl i))).card+
      ∑ j : Fin q,(Finset.univ.filter fun i : Fin D =>
        P (stepBlockEquiv A D q hA (Sum.inr (j,i)))).card := by
  classical
  have he : (Finset.univ.filter fun x : Fin (A-1) ⊕ (Fin q × Fin D) =>
      P (stepBlockEquiv A D q hA x)).card=(Finset.univ.filter P).card := by
    apply Finset.card_equiv (stepBlockEquiv A D q hA)
    intro x
    simp
  rw [← he]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]

def shiftStep (D : ℕ) (i : Fin (D-1)) : Fin D := ⟨i.val+1,by have := i.isLt; omega⟩

theorem card_filter_skip_zero (D : ℕ) (hD : 0 < D)
    (P : Fin D → Prop) [DecidablePred P] (h0 : ¬P ⟨0,hD⟩) :
    (Finset.univ.filter P).card=
      (Finset.univ.filter fun i : Fin (D-1) => P (shiftStep D i)).card := by
  classical
  symm
  apply Finset.card_bij (fun i _ => shiftStep D i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change i.val+1=j.val+1 at hv
    omega
  · intro i hi
    have hP := (Finset.mem_filter.mp hi).2
    have hpos : 0 < i.val := by
      by_contra h
      have hi0 : i=⟨0,hD⟩ := by apply Fin.ext; change i.val=0; omega
      exact h0 (hi0 ▸ hP)
    let j : Fin (D-1) := ⟨i.val-1,by have := i.isLt; omega⟩
    have he : shiftStep D j=i := by
      apply Fin.ext
      change i.val-1+1=i.val
      omega
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he]; exact hP⟩,he⟩

#print axioms card_filter_step_blocks
#print axioms card_filter_skip_zero
end GillibertFairTraversal.OddGPCRT
