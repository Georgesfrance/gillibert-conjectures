import FairCyclicVoltageDeckRotation
import FairCyclicVoltageResidueStep
import Mathlib.Tactic.LinearCombination

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℕ) [NeZero p]
variable (α : V → V → ZMod p)
variable (hα : ∀ u v, H.Adj u v → α v u = -α u v)

def baseEdgeClass (b : Sym2 V) : Finset (bundle H p α hα).edgeSet := by
  classical
  exact Finset.univ.filter fun e => e.val.map Prod.fst=b

def verticalEdgeClass (v : V) : Finset (bundle H p α hα).edgeSet :=
  baseEdgeClass H p α hα s(v,v)

def externalEdgeClass (b : H.edgeSet) : Finset (bundle H p α hα).edgeSet :=
  baseEdgeClass H p α hα b.val

@[simp] theorem mem_baseEdgeClass (b : Sym2 V) (e : (bundle H p α hα).edgeSet) :
    e ∈ baseEdgeClass H p α hα b ↔ e.val.map Prod.fst=b := by
  classical
  simp [baseEdgeClass]

def verticalEdge (hp : 3 ≤ p) (v : V) (s : ZMod p) : (bundle H p α hα).edgeSet :=
  ⟨s((v,s),(v,s+1)),vertical_edge_of_three_le H p α hα hp v s⟩

def externalEdge (u v : V) (h : H.Adj u v) (s : ZMod p) :
    (bundle H p α hα).edgeSet :=
  ⟨s((u,s),(v,s+α u v)),external_edge H p α hα h s⟩

omit [NeZero p] in
theorem cyclic_two_ne_zero (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hh := congrArg ZMod.val h
  rw [ZMod.val_two_eq_two_mod,ZMod.val_zero,Nat.mod_eq_of_lt (by omega : 2 < p)] at hh
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] [NeZero p] in
theorem verticalEdge_injective (hp : 3 ≤ p) (v : V) :
    Function.Injective (verticalEdge H p α hα hp v) := by
  intro s t h
  have he := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with he | he
  · exact congrArg Prod.snd he.1
  · have hs : s=t+1 := congrArg Prod.snd he.1
    have ht : s+1=t := congrArg Prod.snd he.2
    have hz : (2 : ZMod p)=0 := by linear_combination ht-hs
    exact (cyclic_two_ne_zero p hp hz).elim

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] [NeZero p] in
theorem externalEdge_injective (u v : V) (h : H.Adj u v) :
    Function.Injective (externalEdge H p α hα u v h) := by
  intro s t he
  have hh := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hh with hh | hh
  · exact congrArg Prod.snd hh.1
  · exact (h.ne (congrArg Prod.fst hh.1)).elim

theorem mem_verticalEdgeClass_iff (hp : 3 ≤ p) (v : V)
    (e : (bundle H p α hα).edgeSet) :
    e ∈ verticalEdgeClass H p α hα v ↔
      ∃ s : ZMod p, e=verticalEdge H p α hα hp v s := by
  constructor
  · intro he
    have hproj : e.val.map Prod.fst=s(v,v) := (mem_baseEdgeClass H p α hα _ e).mp he
    let x := e.val.out.1
    let y := e.val.out.2
    have hrepr : s(x,y)=e.val := e.val.out_eq
    have hadj : (bundle H p α hα).Adj x y := by
      apply (bundle H p α hα).mem_edgeSet.mp
      rw [hrepr]
      exact e.property
    have hxy : s(x.1,y.1)=s(v,v) := by
      change (s(x,y).map Prod.fst)=s(v,v)
      rw [hrepr]
      exact hproj
    have hb : x.1=v ∧ y.1=v := by
      rcases Sym2.eq_iff.mp hxy with h | h <;> exact h
    rcases hadj.2 with ⟨_,hphase⟩ | ⟨hbase,_⟩
    · rcases hphase with hphase | hphase
      · refine ⟨x.2,Subtype.ext ?_⟩
        change e.val=s((v,x.2),(v,x.2+1))
        rw [← hrepr]
        exact congrArg₂ (fun a b => s(a,b)) (Prod.ext hb.1 rfl) (Prod.ext hb.2 hphase)
      · refine ⟨y.2,Subtype.ext ?_⟩
        change e.val=s((v,y.2),(v,y.2+1))
        rw [← hrepr,Sym2.eq_swap]
        exact congrArg₂ (fun a b => s(a,b)) (Prod.ext hb.2 rfl) (Prod.ext hb.1 hphase)
    · exact (hbase.ne (hb.1.trans hb.2.symm)).elim
  · rintro ⟨s,rfl⟩
    exact (mem_baseEdgeClass H p α hα _ _).mpr rfl

theorem mem_externalEdgeClass_iff (u v : V) (h : H.Adj u v)
    (e : (bundle H p α hα).edgeSet) :
    e ∈ externalEdgeClass H p α hα ⟨s(u,v),h⟩ ↔
      ∃ s : ZMod p, e=externalEdge H p α hα u v h s := by
  constructor
  · intro he
    have hproj : e.val.map Prod.fst=s(u,v) := (mem_baseEdgeClass H p α hα _ e).mp he
    let x := e.val.out.1
    let y := e.val.out.2
    have hrepr : s(x,y)=e.val := e.val.out_eq
    have hadj : (bundle H p α hα).Adj x y := by
      apply (bundle H p α hα).mem_edgeSet.mp
      rw [hrepr]
      exact e.property
    have hxy : s(x.1,y.1)=s(u,v) := by
      change (s(x,y).map Prod.fst)=s(u,v)
      rw [hrepr]
      exact hproj
    have make (a b : V × ZMod p) (hab : (bundle H p α hα).Adj a b)
        (ha : a.1=u) (hb : b.1=v) (hre : s(a,b)=e.val) :
        ∃ s : ZMod p, e=externalEdge H p α hα u v h s := by
      rcases hab.2 with ⟨hab,_⟩ | ⟨_,hphase⟩
      · exact (h.ne (ha.symm.trans (hab.trans hb))).elim
      · refine ⟨a.2,Subtype.ext ?_⟩
        change e.val=s((u,a.2),(v,a.2+α u v))
        rw [← hre]
        have ha' : a=(u,a.2) := Prod.ext ha rfl
        have hb' : b=(v,a.2+α u v) := Prod.ext hb (by simpa only [ha,hb] using hphase)
        exact congrArg₂ (fun a b => s(a,b)) ha' hb'
    rcases Sym2.eq_iff.mp hxy with hb | hb
    · exact make x y hadj hb.1 hb.2 hrepr
    · exact make y x hadj.symm hb.2 hb.1 (by rw [Sym2.eq_swap]; exact hrepr)
  · rintro ⟨s,rfl⟩
    exact (mem_baseEdgeClass H p α hα _ _).mpr rfl

theorem verticalEdgeClass_card (hp : 3 ≤ p) (v : V) :
    (verticalEdgeClass H p α hα v).card=p := by
  classical
  have heq : verticalEdgeClass H p α hα v=
      Finset.univ.image (verticalEdge H p α hα hp v) := by
    ext e
    simp only [mem_verticalEdgeClass_iff H p α hα hp v,Finset.mem_image,
      Finset.mem_univ,true_and]
    exact exists_congr (fun _ => eq_comm)
  rw [heq,Finset.card_image_of_injective _ (verticalEdge_injective H p α hα hp v),
    Finset.card_univ,ZMod.card]

theorem externalEdgeClass_card (u v : V) (h : H.Adj u v) :
    (externalEdgeClass H p α hα ⟨s(u,v),h⟩).card=p := by
  classical
  have heq : externalEdgeClass H p α hα ⟨s(u,v),h⟩=
      Finset.univ.image (externalEdge H p α hα u v h) := by
    ext e
    simp only [mem_externalEdgeClass_iff H p α hα u v h,Finset.mem_image,
      Finset.mem_univ,true_and]
    exact exists_congr (fun _ => eq_comm)
  rw [heq,Finset.card_image_of_injective _ (externalEdge_injective H p α hα u v h),
    Finset.card_univ,ZMod.card]

theorem bundle_edge_classification (e : (bundle H p α hα).edgeSet) :
    (∃ v : V,e ∈ verticalEdgeClass H p α hα v) ∨
      ∃ b : H.edgeSet,e ∈ externalEdgeClass H p α hα b := by
  let x := e.val.out.1
  let y := e.val.out.2
  have hrepr : s(x,y)=e.val := e.val.out_eq
  have hadj : (bundle H p α hα).Adj x y := by
    apply (bundle H p α hα).mem_edgeSet.mp
    rw [hrepr]
    exact e.property
  rcases hadj.2 with ⟨hbase,_⟩ | ⟨hbase,_⟩
  · refine Or.inl ⟨x.1,?_⟩
    apply (mem_baseEdgeClass H p α hα _ e).mpr
    rw [← hrepr]
    change s(x.1,y.1)=s(x.1,x.1)
    rw [← hbase]
  · refine Or.inr ⟨⟨s(x.1,y.1),hbase⟩,?_⟩
    apply (mem_baseEdgeClass H p α hα _ e).mpr
    rw [← hrepr]
    rfl

#print axioms mem_verticalEdgeClass_iff
#print axioms mem_externalEdgeClass_iff
#print axioms verticalEdgeClass_card
#print axioms externalEdgeClass_card
#print axioms bundle_edge_classification
end
end GillibertFairTraversal.CyclicVoltage
