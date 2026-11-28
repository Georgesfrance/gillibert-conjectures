import FairCyclicTwoChoiceLowBlockFibers

/-! SOURCE ONLY, NOT CHECKED. Prefix block indices for the HIGH omit
exactly the final branch block. These are derived index properties. -/
namespace GillibertFairTraversal.CyclicTwoChoice

theorem highPrefixBlock_injective (c : ℕ) [NeZero c] (branch : ZMod c) :
    Function.Injective (fun i : Fin (c-1) => blockAt branch i.val) := by
  intro i j hij
  have he : (⟨i.val,by have := i.isLt; omega⟩ : Fin c)=
      (⟨j.val,by have := j.isLt; omega⟩ : Fin c) :=
    lowBlockAt_injective c branch hij
  apply Fin.ext
  exact congrArg (fun z : Fin c => z.val) he

theorem highPrefixBlock_ne_branch (c : ℕ) [NeZero c] (branch : ZMod c)
    (i : Fin (c-1)) : blockAt branch i.val≠branch := by
  intro hi
  have he : (⟨i.val,by have := i.isLt; omega⟩ : Fin c)=
      (⟨c-1,by have := NeZero.pos c; omega⟩ : Fin c) :=
    lowBlockAt_injective c branch (hi.trans (blockAt_last c branch).symm)
  have hv := congrArg Fin.val he
  have hib := i.isLt
  change i.val=c-1 at hv
  omega

theorem exists_unique_high_prefix_index (c : ℕ) [NeZero c]
    (branch v : ZMod c) (hv : v≠branch) :
    ∃! i : Fin (c-1), blockAt branch i.val=v := by
  let j := (lowBlockEquiv c branch).symm v
  have hj : blockAt branch j.val=v := by
    simpa only [lowBlockEquiv_apply] using (lowBlockEquiv c branch).apply_symm_apply v
  have hlast : j.val≠c-1 := by
    intro h
    apply hv
    calc
      v = blockAt branch j.val := hj.symm
      _ = blockAt branch (c-1) := congrArg (blockAt branch) h
      _ = branch := blockAt_last c branch
  have hjbound : j.val<c-1 := by
    have hh := j.isLt
    omega
  let i : Fin (c-1) := ⟨j.val,hjbound⟩
  refine ⟨i,?_,?_⟩
  · exact hj
  · intro k hk
    exact highPrefixBlock_injective c branch (hk.trans hj.symm)

#print axioms highPrefixBlock_injective
#print axioms highPrefixBlock_ne_branch
#print axioms exists_unique_high_prefix_index
end GillibertFairTraversal.CyclicTwoChoice
