import FairCyclicTwoChoiceGraph
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.End

/-! SOURCE ONLY. Genuine simultaneous phase translations of the fixed
two-choice graph. No symmetry of its block parameters is assumed. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph

def deckEquiv {c mu : ℕ} (t : ZMod mu) : Vertex c mu ≃ Vertex c mu where
  toFun x := (x.1,x.2+t)
  invFun x := (x.1,x.2-t)
  left_inv x := Prod.ext rfl (add_sub_cancel_right x.2 t)
  right_inv x := Prod.ext rfl (sub_add_cancel x.2 t)

theorem deck_preserves_direction (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (t : ZMod mu) {x y : Vertex c mu} (h : direction alpha beta x y) :
    direction alpha beta (deckEquiv t x) (deckEquiv t y) := by
  rcases h with ⟨hx,hy,hi,hphase⟩ | ⟨hx,hy,hi,hphase⟩
  · refine Or.inl ⟨hx,hy,hi,?_⟩
    change y.2+t=x.2+t
    exact congrArg (fun z : ZMod mu => z+t) hphase
  · refine Or.inr ⟨hx,hy,hi,?_⟩
    rcases hphase with hphase | hphase
    · apply Or.inl
      change y.2+t=(x.2+t)+alpha x.1.1
      rw [hphase]
      abel
    · apply Or.inr
      change y.2+t=(x.2+t)+beta x.1.1
      rw [hphase]
      abel

theorem deck_preserves_adjacency (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (t : ZMod mu) {x y : Vertex c mu} (h : (graph c mu alpha beta).Adj x y) :
    (graph c mu alpha beta).Adj (deckEquiv t x) (deckEquiv t y) := by
  rcases h with h | h
  · exact Or.inl (deck_preserves_direction c mu alpha beta t h)
  · exact Or.inr (deck_preserves_direction c mu alpha beta t h)

def deckAut (c mu : ℕ) (alpha beta : ZMod c → ZMod mu) (t : ZMod mu) :
    graph c mu alpha beta ≃g graph c mu alpha beta where
  toEquiv := deckEquiv t
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      have hh := deck_preserves_adjacency c mu alpha beta (-t) h
      simpa only [deckEquiv,Equiv.coe_fn_mk,add_neg_cancel_right] using hh
    · exact deck_preserves_adjacency c mu alpha beta t

@[simp] theorem deckAut_leftPort (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (t : ZMod mu) (i : ZMod c) (x : ZMod mu) :
    deckAut c mu alpha beta t (leftPort i x)=leftPort i (x+t) := rfl

@[simp] theorem deckAut_rightPort (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (t : ZMod mu) (i : ZMod c) (x : ZMod mu) :
    deckAut c mu alpha beta t (rightPort i x)=rightPort i (x+t) := rfl

def deckHom (c mu : ℕ) (alpha beta : ZMod c → ZMod mu) :
    Multiplicative (ZMod mu) →* (graph c mu alpha beta ≃g graph c mu alpha beta) where
  toFun g := deckAut c mu alpha beta g.toAdd
  map_one' := by
    apply DFunLike.ext
    intro x
    change (x.1,x.2+0)=x
    exact Prod.ext rfl (add_zero _)
  map_mul' g h := by
    apply DFunLike.ext
    intro x
    change (x.1,x.2+(g.toAdd+h.toAdd))=(x.1,(x.2+h.toAdd)+g.toAdd)
    exact Prod.ext rfl (by abel)

theorem deck_phase_transitive (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c × Bool) (x y : ZMod mu) :
    ∃ g : Multiplicative (ZMod mu), deckHom c mu alpha beta g (i,x)=(i,y) := by
  refine ⟨Multiplicative.ofAdd (y-x),?_⟩
  change (i,x+(y-x))=(i,y)
  exact Prod.ext rfl (by abel)

#print axioms deck_preserves_adjacency
#print axioms deckAut
#print axioms deckHom
#print axioms deck_phase_transitive
end GillibertFairTraversal.CyclicTwoChoice
