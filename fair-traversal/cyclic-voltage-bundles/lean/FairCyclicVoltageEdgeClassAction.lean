import FairCyclicVoltageEdgeClasses
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.End

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℕ) [NeZero p]
variable (α : V → V → ZMod p)
variable (hα : ∀ u v, H.Adj u v → α v u = -α u v)

def deckHom : Multiplicative (ZMod p) →* (bundle H p α hα ≃g bundle H p α hα) where
  toFun g := deckRotation H p α hα g.toAdd
  map_one' := by
    apply DFunLike.ext
    intro x
    change (x.1,x.2+0)=x
    exact Prod.ext rfl (add_zero _)
  map_mul' g h := by
    apply DFunLike.ext
    intro x
    change (x.1,x.2+(g.toAdd+h.toAdd))=(x.1,(x.2+h.toAdd)+g.toAdd)
    exact Prod.ext rfl (by abel_nf)

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] [NeZero p] in
theorem deck_map_base (k : ZMod p) (e : (bundle H p α hα).edgeSet) :
    ((deckRotation H p α hα k).mapEdgeSet e).val.map Prod.fst=e.val.map Prod.fst := by
  have hraw (b : Sym2 (V × ZMod p)) :
      (b.map (deckEquiv k)).map Prod.fst=b.map Prod.fst := by
    induction b using Sym2.ind with
    | _ x y => rfl
  change (e.val.map (deckEquiv k)).map Prod.fst=e.val.map Prod.fst
  exact hraw e.val

theorem baseEdgeClass_stable (b : Sym2 V) (k : ZMod p)
    (e : (bundle H p α hα).edgeSet) :
    (deckRotation H p α hα k).mapEdgeSet e ∈ baseEdgeClass H p α hα b ↔
      e ∈ baseEdgeClass H p α hα b := by
  simp only [mem_baseEdgeClass,deck_map_base]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] [NeZero p] in
theorem deck_map_verticalEdge (hp : 3 ≤ p) (k s : ZMod p) (v : V) :
    (deckRotation H p α hα k).mapEdgeSet (verticalEdge H p α hα hp v s)=
      verticalEdge H p α hα hp v (s+k) := by
  apply Subtype.ext
  change s((v,s+k),(v,(s+1)+k))=s((v,s+k),(v,(s+k)+1))
  rw [show (s+1)+k=(s+k)+1 by abel]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] [NeZero p] in
theorem deck_map_externalEdge (k s : ZMod p) (u v : V) (h : H.Adj u v) :
    (deckRotation H p α hα k).mapEdgeSet (externalEdge H p α hα u v h s)=
      externalEdge H p α hα u v h (s+k) := by
  apply Subtype.ext
  change s((u,s+k),(v,(s+α u v)+k))=s((u,s+k),(v,(s+k)+α u v))
  rw [show (s+α u v)+k=(s+k)+α u v by abel]

theorem verticalEdgeClass_transitive (hp : 3 ≤ p) (v : V)
    (x y : (bundle H p α hα).edgeSet)
    (hx : x ∈ verticalEdgeClass H p α hα v)
    (hy : y ∈ verticalEdgeClass H p α hα v) :
    ∃ k : ZMod p,(deckRotation H p α hα k).mapEdgeSet x=y := by
  obtain ⟨s,rfl⟩ := (mem_verticalEdgeClass_iff H p α hα hp v x).mp hx
  obtain ⟨t,rfl⟩ := (mem_verticalEdgeClass_iff H p α hα hp v y).mp hy
  refine ⟨t-s,?_⟩
  rw [deck_map_verticalEdge,show s+(t-s)=t by abel]

theorem externalEdgeClass_transitive (u v : V) (h : H.Adj u v)
    (x y : (bundle H p α hα).edgeSet)
    (hx : x ∈ externalEdgeClass H p α hα ⟨s(u,v),h⟩)
    (hy : y ∈ externalEdgeClass H p α hα ⟨s(u,v),h⟩) :
    ∃ k : ZMod p,(deckRotation H p α hα k).mapEdgeSet x=y := by
  obtain ⟨s,rfl⟩ := (mem_externalEdgeClass_iff H p α hα u v h x).mp hx
  obtain ⟨t,rfl⟩ := (mem_externalEdgeClass_iff H p α hα u v h y).mp hy
  refine ⟨t-s,?_⟩
  rw [deck_map_externalEdge,show s+(t-s)=t by abel]

theorem externalEdgeClass_card_any (b : H.edgeSet) :
    (externalEdgeClass H p α hα b).card=p := by
  rcases b with ⟨b,hb⟩
  induction b using Sym2.ind with
  | _ u v => exact externalEdgeClass_card H p α hα u v hb

theorem externalEdgeClass_transitive_any (b : H.edgeSet)
    (x y : (bundle H p α hα).edgeSet)
    (hx : x ∈ externalEdgeClass H p α hα b)
    (hy : y ∈ externalEdgeClass H p α hα b) :
    ∃ k : ZMod p,(deckRotation H p α hα k).mapEdgeSet x=y := by
  rcases b with ⟨b,hb⟩
  induction b using Sym2.ind with
  | _ u v => exact externalEdgeClass_transitive H p α hα u v hb x y hx hy

#print axioms deckHom
#print axioms baseEdgeClass_stable
#print axioms verticalEdgeClass_transitive
#print axioms externalEdgeClass_transitive_any
#print axioms externalEdgeClass_card_any
end
end GillibertFairTraversal.CyclicVoltage
