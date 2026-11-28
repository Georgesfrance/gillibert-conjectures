import FairCyclicTwoChoiceDeckAction
import AutEdgeAction

/-! SOURCE ONLY. Actual typed edge classes. Index (i,0) is M_i,
(i,1) is alpha_i and (i,2) is beta_i. Their elements are constructed
from phases, not supplied as an orbit or partition hypothesis. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph
noncomputable section

abbrev ClassIndex (c : ℕ) := ZMod c × Fin 3

def indexedRight {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (j : ClassIndex c) (x : ZMod mu) : Vertex c mu :=
  if j.2=0 then rightPort (j.1-1) x
  else rightPort j.1 (x+if j.2=1 then alpha j.1 else beta j.1)

@[simp] theorem indexedRight_side {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (j : ClassIndex c) (x : ZMod mu) :
    (indexedRight alpha beta j x).1.2=true := by
  unfold indexedRight
  split_ifs <;> rfl

def indexedEdge (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (j : ClassIndex c) (x : ZMod mu) : (graph c mu alpha beta).edgeSet :=
  ⟨s(leftPort j.1 x,indexedRight alpha beta j x),by
    apply (graph c mu alpha beta).mem_edgeSet.mpr
    rcases j with ⟨i,k⟩
    fin_cases k
    · simpa [indexedRight] using (matching_adj c mu alpha beta i x).symm
    · simpa [indexedRight] using alpha_adj c mu alpha beta i x
    · simpa [indexedRight] using beta_adj c mu alpha beta i x⟩

def alphaEdge (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) : (graph c mu alpha beta).edgeSet :=
  indexedEdge c mu alpha beta (i,1) x

def betaEdge (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) : (graph c mu alpha beta).edgeSet :=
  indexedEdge c mu alpha beta (i,2) x

@[simp] theorem alphaEdge_val (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) :
    (alphaEdge c mu alpha beta i x).val=s(leftPort i x,rightPort i (x+alpha i)) := rfl

@[simp] theorem betaEdge_val (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) :
    (betaEdge c mu alpha beta i x).val=s(leftPort i x,rightPort i (x+beta i)) := rfl

theorem indexedEdge_zero (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) :
    indexedEdge c mu alpha beta (i,0) x=matchingEdge c mu alpha beta i x := by
  apply Subtype.ext
  exact Sym2.eq_swap

theorem indexedEdge_phase_injective (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (j : ClassIndex c) : Function.Injective (indexedEdge c mu alpha beta j) := by
  intro x y h
  have he := congrArg Subtype.val h
  change s(leftPort j.1 x,indexedRight alpha beta j x)=
    s(leftPort j.1 y,indexedRight alpha beta j y) at he
  rcases Sym2.eq_iff.mp he with he | he
  · exact congrArg Prod.snd he.1
  · have hb := congrArg (fun z : Vertex c mu => z.1.2) he.1
    change false=(indexedRight alpha beta j y).1.2 at hb
    rw [indexedRight_side] at hb
    exact Bool.noConfusion hb

theorem indexedEdge_injective (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (hunits : ∀ i,IsUnit (beta i-alpha i)) :
    Function.Injective (fun z : ClassIndex c × ZMod mu =>
      indexedEdge c mu alpha beta z.1 z.2) := by
  letI : Fact (1 < c) := ⟨by omega⟩
  letI : Fact (1 < mu) := ⟨by omega⟩
  rintro ⟨⟨i,k⟩,x⟩ ⟨⟨j,l⟩,y⟩ h
  have he := congrArg Subtype.val h
  change s(leftPort i x,indexedRight alpha beta (i,k) x)=
    s(leftPort j y,indexedRight alpha beta (j,l) y) at he
  rcases Sym2.eq_iff.mp he with he | he
  · have hi : i=j := congrArg (fun z : Vertex c mu => z.1.1) he.1
    have hx : x=y := congrArg Prod.snd he.1
    subst j
    subst y
    have hsub : i-1 ≠ i := by
      intro hh
      have hz : (1 : ZMod c)=0 := by linear_combination -hh
      exact one_ne_zero hz
    have hab : alpha i ≠ beta i := (sub_ne_zero.mp (hunits i).ne_zero).symm
    have hr := he.2
    have hb := congrArg (fun z : Vertex c mu => z.1.1) hr
    have hp := congrArg Prod.snd hr
    clear h he hr
    fin_cases k <;> fin_cases l
    · rfl
    · exact (hsub (by simpa [indexedRight,rightPort] using hb)).elim
    · exact (hsub (by simpa [indexedRight,rightPort] using hb)).elim
    · exact (hsub (by simpa [indexedRight,rightPort] using hb.symm)).elim
    · rfl
    · have hphase : x+alpha i=x+beta i := by simpa [indexedRight,rightPort] using hp
      exact (hab (add_left_cancel hphase)).elim
    · exact (hsub (by simpa [indexedRight,rightPort] using hb.symm)).elim
    · have hphase : x+beta i=x+alpha i := by simpa [indexedRight,rightPort] using hp
      exact (hab (add_left_cancel hphase).symm).elim
    · rfl
  · have hb := congrArg (fun z : Vertex c mu => z.1.2) he.1
    change false=(indexedRight alpha beta (j,l) y).1.2 at hb
    rw [indexedRight_side] at hb
    exact Bool.noConfusion hb

theorem indexedEdge_of_direction (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (u v : Vertex c mu) (h : direction alpha beta u v) :
    ∃ (j : ClassIndex c) (x : ZMod mu),(indexedEdge c mu alpha beta j x).val=s(u,v) := by
  rcases h with ⟨hu,hv,hi,hx⟩ | ⟨hu,hv,hi,hx⟩
  · refine ⟨(v.1.1,0),v.2,?_⟩
    change s(leftPort v.1.1 v.2,rightPort (v.1.1-1) v.2)=s(u,v)
    have hleft : leftPort v.1.1 v.2=v :=
      Prod.ext (Prod.ext rfl hv.symm) rfl
    have hblock : v.1.1-1=u.1.1 := by rw [hi]; abel
    have hright : rightPort (v.1.1-1) v.2=u :=
      Prod.ext (Prod.ext hblock hu.symm) hx
    rw [hleft,hright]
    exact Sym2.eq_swap
  · rcases hx with hx | hx
    · refine ⟨(u.1.1,1),u.2,?_⟩
      change s(leftPort u.1.1 u.2,rightPort u.1.1 (u.2+alpha u.1.1))=s(u,v)
      exact congrArg₂ (fun a b => s(a,b))
        (Prod.ext (Prod.ext rfl hu.symm) rfl)
        (Prod.ext (Prod.ext hi hv.symm) hx.symm)
    · refine ⟨(u.1.1,2),u.2,?_⟩
      change s(leftPort u.1.1 u.2,rightPort u.1.1 (u.2+beta u.1.1))=s(u,v)
      exact congrArg₂ (fun a b => s(a,b))
        (Prod.ext (Prod.ext rfl hu.symm) rfl)
        (Prod.ext (Prod.ext hi hv.symm) hx.symm)

theorem indexedEdge_surjective (c mu : ℕ) (alpha beta : ZMod c → ZMod mu) :
    Function.Surjective (fun z : ClassIndex c × ZMod mu =>
      indexedEdge c mu alpha beta z.1 z.2) := by
  intro e
  let u := e.val.out.1
  let v := e.val.out.2
  have hre : s(u,v)=e.val := e.val.out_eq
  have hadj : (graph c mu alpha beta).Adj u v := by
    apply (graph c mu alpha beta).mem_edgeSet.mp
    rw [hre]
    exact e.property
  rcases hadj with h | h
  · obtain ⟨j,x,hx⟩ := indexedEdge_of_direction c mu alpha beta u v h
    exact ⟨(j,x),Subtype.ext (hx.trans hre)⟩
  · obtain ⟨j,x,hx⟩ := indexedEdge_of_direction c mu alpha beta v u h
    exact ⟨(j,x),Subtype.ext (hx.trans (Sym2.eq_swap.trans hre))⟩

def edgeClass (c mu : ℕ) [NeZero mu] (alpha beta : ZMod c → ZMod mu)
    (j : ClassIndex c) : Finset (graph c mu alpha beta).edgeSet := by
  classical
  exact Finset.univ.image (indexedEdge c mu alpha beta j)

theorem mem_edgeClass_iff (c mu : ℕ) [NeZero mu] (alpha beta : ZMod c → ZMod mu)
    (j : ClassIndex c) (e : (graph c mu alpha beta).edgeSet) :
    e ∈ edgeClass c mu alpha beta j ↔ ∃ x,e=indexedEdge c mu alpha beta j x := by
  classical
  simp only [edgeClass,Finset.mem_image,Finset.mem_univ,true_and]
  exact exists_congr (fun _ => eq_comm)

theorem edgeClass_card (c mu : ℕ) [NeZero mu] (alpha beta : ZMod c → ZMod mu)
    (j : ClassIndex c) : (edgeClass c mu alpha beta j).card=mu := by
  classical
  rw [edgeClass,Finset.card_image_of_injective _
    (indexedEdge_phase_injective c mu alpha beta j),Finset.card_univ,ZMod.card]

theorem indexedEdge_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (j k : ClassIndex c) (x : ZMod mu) :
    indexedEdge c mu alpha beta j x ∈ edgeClass c mu alpha beta k ↔ k=j := by
  rw [mem_edgeClass_iff]
  constructor
  · rintro ⟨y,h⟩
    have hh := @indexedEdge_injective c mu alpha beta hc hmu hunits (j,x) (k,y) h
    exact (congrArg Prod.fst hh).symm
  · rintro rfl
    exact ⟨x,rfl⟩

theorem matchingEdge_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    matchingEdge c mu alpha beta i x ∈ edgeClass c mu alpha beta j ↔ j=(i,0) := by
  rw [← indexedEdge_zero]
  exact indexedEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits _ _ _

theorem alphaEdge_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    alphaEdge c mu alpha beta i x ∈ edgeClass c mu alpha beta j ↔ j=(i,1) :=
  indexedEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits _ _ _

theorem betaEdge_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    betaEdge c mu alpha beta i x ∈ edgeClass c mu alpha beta j ↔ j=(i,2) :=
  indexedEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits _ _ _

theorem mk_alpha_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    (⟨s(leftPort i x,rightPort i (x+alpha i)),alpha_adj c mu alpha beta i x⟩ :
      (graph c mu alpha beta).edgeSet) ∈ edgeClass c mu alpha beta j ↔ j=(i,1) :=
  alphaEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits i x j

theorem mk_beta_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    (⟨s(leftPort i x,rightPort i (x+beta i)),beta_adj c mu alpha beta i x⟩ :
      (graph c mu alpha beta).edgeSet) ∈ edgeClass c mu alpha beta j ↔ j=(i,2) :=
  betaEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits i x j

theorem edgeClass_exists_unique (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (e : (graph c mu alpha beta).edgeSet) :
    ∃! j : ClassIndex c,e ∈ edgeClass c mu alpha beta j := by
  obtain ⟨⟨j,x⟩,rfl⟩ := indexedEdge_surjective c mu alpha beta e
  refine ⟨j,(indexedEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits j j x).mpr rfl,?_⟩
  intro k hk
  exact (indexedEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits j k x).mp hk

theorem deck_map_indexedEdge (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (t : ZMod mu) (j : ClassIndex c) (x : ZMod mu) :
    (deckAut c mu alpha beta t).mapEdgeSet (indexedEdge c mu alpha beta j x)=
      indexedEdge c mu alpha beta j (x+t) := by
  apply Subtype.ext
  change s(deckEquiv t (leftPort j.1 x),deckEquiv t (indexedRight alpha beta j x))=
    s(leftPort j.1 (x+t),indexedRight alpha beta j (x+t))
  apply congrArg₂ (fun a b => s(a,b))
  · rfl
  · rcases j with ⟨i,k⟩
    fin_cases k <;> simp [deckEquiv,indexedRight,rightPort,add_assoc,add_comm,add_left_comm]

theorem edgeClass_stable (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (g : Multiplicative (ZMod mu))
    (j : ClassIndex c) (e : (graph c mu alpha beta).edgeSet) :
    (deckHom c mu alpha beta g).mapEdgeSet e ∈ edgeClass c mu alpha beta j ↔
      e ∈ edgeClass c mu alpha beta j := by
  obtain ⟨⟨k,x⟩,rfl⟩ := indexedEdge_surjective c mu alpha beta e
  change (deckAut c mu alpha beta g.toAdd).mapEdgeSet _ ∈ _ ↔ _
  rw [deck_map_indexedEdge,indexedEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits,
    indexedEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits]

theorem edgeClass_transitive (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (j : ClassIndex c)
    (e f : (graph c mu alpha beta).edgeSet)
    (he : e ∈ edgeClass c mu alpha beta j) (hf : f ∈ edgeClass c mu alpha beta j) :
    ∃ g : Multiplicative (ZMod mu),(deckHom c mu alpha beta g).mapEdgeSet e=f := by
  obtain ⟨x,rfl⟩ := (mem_edgeClass_iff c mu alpha beta j e).mp he
  obtain ⟨y,rfl⟩ := (mem_edgeClass_iff c mu alpha beta j f).mp hf
  refine ⟨Multiplicative.ofAdd (y-x),?_⟩
  change (deckAut c mu alpha beta (y-x)).mapEdgeSet _ = _
  rw [deck_map_indexedEdge,show x+(y-x)=y by abel]

#print axioms indexedEdge_injective
#print axioms indexedEdge_surjective
#print axioms edgeClass_card
#print axioms edgeClass_exists_unique
#print axioms edgeClass_stable
#print axioms edgeClass_transitive
end
end GillibertFairTraversal.CyclicTwoChoice
