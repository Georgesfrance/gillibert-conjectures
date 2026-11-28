import FairCyclicTwoChoiceLowCoordinates

/-! SOURCE ONLY. Exact omitted initial bridge and unique remaining bridges. -/
namespace GillibertFairTraversal.CyclicTwoChoice

theorem lowBlockAt_injective (c : ℕ) [NeZero c] (branch : ZMod c) :
    Function.Injective (fun i : Fin c => blockAt branch i.val) := by
  intro i j he
  apply (lowBlockEquiv c branch).injective
  simpa only [lowBlockEquiv_apply] using he

theorem low_bridge_not_initial (c : ℕ) [NeZero c] (branch : ZMod c)
    (i : Fin (c-1)) : blockAt branch (i.val+1)≠branch+1 := by
  intro he
  let j : Fin c := ⟨i.val+1,by have := i.isLt; omega⟩
  have hj : blockAt branch j.val=blockAt branch (0 : Fin c).val := by
    simpa [j,blockAt] using he
  have hh := congrArg Fin.val (lowBlockAt_injective c branch hj)
  change i.val+1=0 at hh
  omega

theorem exists_unique_low_bridge_index (c : ℕ) [NeZero c] (branch v : ZMod c)
    (hv : v≠branch+1) : ∃! i : Fin (c-1),blockAt branch (i.val+1)=v := by
  let j := (lowBlockEquiv c branch).symm v
  have hj : blockAt branch j.val=v := by
    simpa only [lowBlockEquiv_apply] using (lowBlockEquiv c branch).apply_symm_apply v
  have hj0 : 0 < j.val := by
    by_contra hh
    have hz : j.val=0 := by omega
    apply hv
    simpa [hz,blockAt] using hj.symm
  let i : Fin (c-1) := ⟨j.val-1,by have := j.isLt; omega⟩
  have hi : i.val+1=j.val := by dsimp [i]; omega
  refine ⟨i,?_,?_⟩
  · change blockAt branch (i.val+1)=v
    rw [hi]
    exact hj
  · intro k hk
    have hkj : blockAt branch (k.val+1)=blockAt branch j.val := hk.trans hj.symm
    have he : (⟨k.val+1,by have := k.isLt; omega⟩ : Fin c)=j :=
      lowBlockAt_injective c branch hkj
    apply Fin.ext
    have he' := congrArg (fun z : Fin c => z.val) he
    change k.val+1=j.val at he'
    change k.val=j.val-1
    omega

#print axioms lowBlockAt_injective
#print axioms low_bridge_not_initial
#print axioms exists_unique_low_bridge_index
end GillibertFairTraversal.CyclicTwoChoice
