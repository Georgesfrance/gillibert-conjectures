import FairCyclicVoltagePathChart

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- Source-only actual deck automorphisms. They preserve the same fixed
voltage assignment; no automorphism of the base is required. -/
def deckEquiv {V : Type*} {p : ℕ} (k : ZMod p) :
    (V × ZMod p) ≃ (V × ZMod p) where
  toFun x := (x.1,x.2+k)
  invFun x := (x.1,x.2-k)
  left_inv x := by
    apply Prod.ext
    · rfl
    · exact add_sub_cancel_right x.2 k
  right_inv x := by
    apply Prod.ext
    · rfl
    · exact sub_add_cancel x.2 k

theorem deck_shift_preserves_adjacency {V : Type*} (H : SimpleGraph V) (p : ℕ)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    (k : ZMod p) {x y : V × ZMod p} (h : (bundle H p α hα).Adj x y) :
    (bundle H p α hα).Adj (deckEquiv k x) (deckEquiv k y) := by
  refine ⟨(deckEquiv k).injective.ne h.1,?_⟩
  rcases h.2 with ⟨heq,hphase⟩ | ⟨he,hphase⟩
  · apply Or.inl
    refine ⟨heq,?_⟩
    rcases hphase with hphase | hphase
    · apply Or.inl
      have hh := congrArg (fun z : ZMod p => z+k) hphase
      simpa only [deckEquiv,Equiv.coe_fn_mk,add_assoc,add_comm,add_left_comm] using hh
    · apply Or.inr
      have hh := congrArg (fun z : ZMod p => z+k) hphase
      simpa only [deckEquiv,Equiv.coe_fn_mk,add_assoc,add_comm,add_left_comm] using hh
  · apply Or.inr
    refine ⟨he,?_⟩
    have hh := congrArg (fun z : ZMod p => z+k) hphase
    simpa only [deckEquiv,Equiv.coe_fn_mk,add_assoc,add_comm,add_left_comm] using hh

def deckRotation {V : Type*} (H : SimpleGraph V) (p : ℕ)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    (k : ZMod p) : bundle H p α hα ≃g bundle H p α hα where
  toEquiv := deckEquiv k
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      have hh := deck_shift_preserves_adjacency H p α hα (-k) h
      simpa only [deckEquiv,Equiv.coe_fn_mk,add_neg_cancel_right] using hh
    · exact deck_shift_preserves_adjacency H p α hα k

#print axioms deck_shift_preserves_adjacency
#print axioms deckRotation
end GillibertFairTraversal.CyclicVoltage
