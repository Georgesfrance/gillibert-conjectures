import FairDihedralTwoCycleGraph
import AutEdgeAction

/-! SOURCE ONLY, NOT COMPILED. Five genuine edge classes for the actual
left-dihedral action. No orbit, action, HP, or seed-profile hypotheses.
Only m≥2 and IsUnit(B-A) are used to separate the two rim colors. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph
noncomputable section

abbrev ClassIndex := Option (Bool × Bool)

variable (m : ℕ) [NeZero m] (A B : ZMod m)

def edgeClass : ClassIndex → Finset (graph m A B).edgeSet
  | none => spokes m A B
  | some (b,c) => rimClass m A B b c

omit [NeZero m] in
theorem reflectionIndex_injective (hm : 2 ≤ m) (hunit : IsUnit (B-A)) (b : Bool) :
    Function.Injective (reflectionIndex A B b) := by
  let : Fact (1 < m) := ⟨lt_of_lt_of_le (by decide : 1 < 2) hm⟩
  have hBA : B≠A := sub_ne_zero.mp hunit.ne_zero
  have hAB : A≠B := hBA.symm
  intro c d h
  cases b <;> cases c <;> cases d <;> simp_all [reflectionIndex]

omit [NeZero m] in
theorem rimGenerator_injective (hm : 2 ≤ m) (hunit : IsUnit (B-A)) (b : Bool) :
    Function.Injective (rimGenerator A B b) := by
  intro c d h
  exact reflectionIndex_injective m A B hm hunit b (DihedralGroup.sr.inj h)

theorem mk_mem_spokes_iff (x y : Vertex m) (hxy : (graph m A B).Adj x y) :
    (⟨s(x,y),hxy⟩ : (graph m A B).edgeSet) ∈ spokes m A B ↔ x.1≠y.1 := by
  constructor
  · intro he
    obtain ⟨h,_,hh⟩ := Finset.mem_image.mp he
    have eq := congrArg Subtype.val hh
    change s((false,h),(true,h))=s(x,y) at eq
    rcases Sym2.eq_iff.mp eq with h | h
    · have hx := congrArg Prod.fst h.1
      have hy := congrArg Prod.fst h.2
      simpa only [← hx,← hy] using Bool.false_ne_true
    · have hx := congrArg Prod.fst h.2
      have hy := congrArg Prod.fst h.1
      simpa only [← hx,← hy] using (by decide : true≠false)
  · intro hbc
    have hc : x.2=y.2 := by
      rcases hxy.2 with h | h
      · exact h.2
      · exact (hbc h.1).elim
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    change x=y at hc
    subst y
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,Subtype.ext Sym2.eq_swap⟩
    · exact (hbc rfl).elim

theorem mk_mem_rimClass_iff (b c : Bool) (x y : Vertex m)
    (hxy : (graph m A B).Adj x y) :
    (⟨s(x,y),hxy⟩ : (graph m A B).edgeSet) ∈ rimClass m A B b c ↔
      x.1=b ∧ y.1=b ∧ y.2=x.2*rimGenerator A B b c := by
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hh := congrArg Subtype.val hi
    change s((b,DihedralGroup.r i),(b,DihedralGroup.r i*rimGenerator A B b c))=
      s(x,y) at hh
    rcases Sym2.eq_iff.mp hh with h | h
    · have hx : x=(b,DihedralGroup.r i) := h.1.symm
      have hy : y=(b,DihedralGroup.r i*rimGenerator A B b c) := h.2.symm
      rw [hx,hy]
      exact ⟨rfl,rfl,rfl⟩
    · have hx : x=(b,DihedralGroup.r i*rimGenerator A B b c) := h.2.symm
      have hy : y=(b,DihedralGroup.r i) := h.1.symm
      rw [hx,hy]
      refine ⟨rfl,rfl,?_⟩
      simp only [mul_assoc,rimGenerator_mul_self,mul_one]
  · rintro ⟨hb,hc,hy⟩
    rcases x with ⟨b',x⟩
    rcases y with ⟨c',y⟩
    change b'=b at hb
    change c'=b at hc
    subst b'; subst c'
    change y=x*rimGenerator A B b c at hy
    subst y
    cases x with
    | r i => exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    | sr i =>
      let C : ZMod m := reflectionIndex A B b c
      refine Finset.mem_image.mpr ⟨C-i,Finset.mem_univ _,Subtype.ext ?_⟩
      change s((b,DihedralGroup.r (C-i)),
        (b,DihedralGroup.r (C-i)*DihedralGroup.sr C))=
        s((b,DihedralGroup.sr i),(b,DihedralGroup.sr i*DihedralGroup.sr C))
      simp only [DihedralGroup.r_mul_sr,DihedralGroup.sr_mul_sr]
      rw [show C-(C-i)=i by abel]
      exact Sym2.eq_swap

/-- Ordered endpoint predicate, symmetric on actual graph edges because
all rim generators are involutions. This API supports real seed counts. -/
def edgeColorPredicate (c : ClassIndex) (x y : Vertex m) : Prop :=
  match c with
  | none => x.1≠y.1
  | some (b,q) => x.1=b ∧ y.1=b ∧ y.2=x.2*rimGenerator A B b q

theorem mk_mem_edgeClass_iff (c : ClassIndex) (x y : Vertex m)
    (hxy : (graph m A B).Adj x y) :
    (⟨s(x,y),hxy⟩ : (graph m A B).edgeSet) ∈ edgeClass m A B c ↔
      edgeColorPredicate m A B c x y := by
  cases c with
  | none => exact mk_mem_spokes_iff m A B x y hxy
  | some c =>
    rcases c with ⟨b,q⟩
    exact mk_mem_rimClass_iff m A B b q x y hxy

theorem edgeClass_exists (e : (graph m A B).edgeSet) :
    ∃ c : ClassIndex,e ∈ edgeClass m A B c := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (graph m A B).Adj x y at he
    rcases he.2 with ⟨hb,hcoord⟩ | ⟨hb,c,hcoord⟩
    · exact ⟨none,(mk_mem_spokes_iff m A B x y he).mpr hb⟩
    · exact ⟨some (x.1,c),(mk_mem_rimClass_iff m A B x.1 c x y he).mpr
        ⟨rfl,hb.symm,hcoord⟩⟩

theorem edgeClass_unique (hm : 2 ≤ m) (hunit : IsUnit (B-A))
    {c d : ClassIndex} (e : (graph m A B).edgeSet)
    (hc : e ∈ edgeClass m A B c) (hd : e ∈ edgeClass m A B d) : c=d := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (graph m A B).Adj x y at he
    have hc' := (mk_mem_edgeClass_iff m A B c x y he).mp hc
    have hd' := (mk_mem_edgeClass_iff m A B d x y he).mp hd
    cases c with
    | none =>
      cases d with
      | none => rfl
      | some d =>
        rcases d with ⟨b,q⟩
        exact (hc' (hd'.1.trans hd'.2.1.symm)).elim
    | some c =>
      rcases c with ⟨b,q⟩
      cases d with
      | none => exact (hd' (hc'.1.trans hc'.2.1.symm)).elim
      | some d =>
        rcases d with ⟨b',q'⟩
        have hb : b=b' := hc'.1.symm.trans hd'.1
        subst b'
        have hg : rimGenerator A B b q=rimGenerator A B b q' := by
          apply mul_left_cancel (a := x.2)
          exact hc'.2.2.symm.trans hd'.2.2
        have hq := rimGenerator_injective m A B hm hunit b hg
        subst q'
        rfl

theorem edgeClass_exists_unique (hm : 2 ≤ m) (hunit : IsUnit (B-A))
    (e : (graph m A B).edgeSet) : ∃! c : ClassIndex,e ∈ edgeClass m A B c := by
  obtain ⟨c,hc⟩ := edgeClass_exists m A B e
  exact ⟨c,hc,fun d hd => edgeClass_unique m A B hm hunit e hd hc⟩

theorem edgeClass_pairwise_disjoint (hm : 2 ≤ m) (hunit : IsUnit (B-A))
    (c d : ClassIndex) (hcd : c≠d) :
    Disjoint (edgeClass m A B c) (edgeClass m A B d) := by
  apply Finset.disjoint_left.mpr
  intro e hc hd
  exact hcd (edgeClass_unique m A B hm hunit e hc hd)

theorem rimEdge_mem_rimClass_iff (hm : 2 ≤ m) (hunit : IsUnit (B-A))
    (b q b' q' : Bool) (i : ZMod m) :
    rimEdge m A B b q i ∈ rimClass m A B b' q' ↔ b=b' ∧ q=q' := by
  constructor
  · intro h
    have hself : rimEdge m A B b q i ∈ edgeClass m A B (some (b,q)) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have heq : (some (b,q) : ClassIndex)=some (b',q') :=
      edgeClass_unique m A B hm hunit _ hself h
    exact ⟨congrArg Prod.fst (Option.some.inj heq), congrArg Prod.snd (Option.some.inj heq)⟩
  · rintro ⟨rfl,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem rimClass_pairwise_disjoint (hm : 2 ≤ m) (hunit : IsUnit (B-A))
    (b q b' q' : Bool) (hne : (b,q)≠(b',q')) :
    Disjoint (rimClass m A B b q) (rimClass m A B b' q') := by
  apply edgeClass_pairwise_disjoint m A B hm hunit (some (b,q)) (some (b',q'))
  exact fun h => hne (Option.some.inj h)

theorem rimClass_disjoint (hm : 2 ≤ m) (hunit : IsUnit (B-A)) (b q : Bool) :
    Disjoint (rimClass m A B b q) (rimClass m A B b (!q)) := by
  apply rimClass_pairwise_disjoint m A B hm hunit b q b (!q)
  intro h
  have hc := congrArg Prod.snd h
  cases q <;> simp at hc

theorem spokeEdge_mem_edgeClass_iff (hm : 2 ≤ m) (hunit : IsUnit (B-A))
    (h : DihedralGroup m) (c : ClassIndex) :
    spokeEdge m A B h ∈ edgeClass m A B c ↔ c=none := by
  have hself : spokeEdge m A B h ∈ edgeClass m A B none :=
    Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
  constructor
  · intro hc
    exact edgeClass_unique m A B hm hunit _ hc hself
  · rintro rfl
    exact hself

theorem rimEdge_mem_edgeClass_iff (hm : 2 ≤ m) (hunit : IsUnit (B-A))
    (b q : Bool) (i : ZMod m) (c : ClassIndex) :
    rimEdge m A B b q i ∈ edgeClass m A B c ↔ c=some (b,q) := by
  have hself : rimEdge m A B b q i ∈ edgeClass m A B (some (b,q)) :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  constructor
  · intro hc
    exact edgeClass_unique m A B hm hunit _ hc hself
  · rintro rfl
    exact hself
theorem edgeClass_card (c : ClassIndex) :
    (edgeClass m A B c).card=if c=none then 2*m else m := by
  cases c with
  | none => simpa [edgeClass] using spokes_card m A B
  | some c =>
    rcases c with ⟨b,q⟩
    simpa [edgeClass] using rimClass_card m A B b q

theorem edgeClass_nonempty (c : ClassIndex) : (edgeClass m A B c).Nonempty := by
  cases c with
  | none =>
    exact ⟨spokeEdge m A B 1,Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩⟩
  | some c =>
    rcases c with ⟨b,q⟩
    exact ⟨rimEdge m A B b q 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

theorem spokes_stable (g : DihedralGroup m) (e : (graph m A B).edgeSet) :
    (leftTranslationHom m A B g).mapEdgeSet e ∈ spokes m A B ↔ e ∈ spokes m A B := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (graph m A B).Adj x y at he
    have hmap : (leftTranslationHom m A B g).mapEdgeSet ⟨s(x,y),he⟩=
        ⟨s(leftTranslate m A B g x,leftTranslate m A B g y),
          (leftTranslate m A B g).toHom.map_adj he⟩ := Subtype.ext rfl
    rw [hmap,mk_mem_spokes_iff,mk_mem_spokes_iff]
    rfl

theorem rimClass_stable (g : DihedralGroup m) (b q : Bool)
    (e : (graph m A B).edgeSet) :
    (leftTranslationHom m A B g).mapEdgeSet e ∈ rimClass m A B b q ↔
      e ∈ rimClass m A B b q := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (graph m A B).Adj x y at he
    have hmap : (leftTranslationHom m A B g).mapEdgeSet ⟨s(x,y),he⟩=
        ⟨s(leftTranslate m A B g x,leftTranslate m A B g y),
          (leftTranslate m A B g).toHom.map_adj he⟩ := Subtype.ext rfl
    rw [hmap,mk_mem_rimClass_iff,mk_mem_rimClass_iff]
    simp only [leftTranslate_apply,mul_assoc,mul_left_cancel_iff]

theorem edgeClass_stable (g : DihedralGroup m) (c : ClassIndex)
    (e : (graph m A B).edgeSet) :
    (leftTranslationHom m A B g).mapEdgeSet e ∈ edgeClass m A B c ↔
      e ∈ edgeClass m A B c := by
  cases c with
  | none => exact spokes_stable m A B g e
  | some c =>
    rcases c with ⟨b,q⟩
    exact rimClass_stable m A B g b q e

omit [NeZero m] in
theorem leftTranslate_spokeEdge (g h : DihedralGroup m) :
    (leftTranslationHom m A B g).mapEdgeSet (spokeEdge m A B h)=
      spokeEdge m A B (g*h) := by
  apply Subtype.ext
  rfl

omit [NeZero m] in
theorem leftTranslate_r_rimEdge (g i : ZMod m) (b q : Bool) :
    (leftTranslationHom m A B (DihedralGroup.r g)).mapEdgeSet (rimEdge m A B b q i)=
      rimEdge m A B b q (g+i) := by
  apply Subtype.ext
  change s((b,DihedralGroup.r g*DihedralGroup.r i),
    (b,DihedralGroup.r g*(DihedralGroup.r i*rimGenerator A B b q)))=
    s((b,DihedralGroup.r (g+i)),(b,DihedralGroup.r (g+i)*rimGenerator A B b q))
  simp only [← mul_assoc,DihedralGroup.r_mul_r]

theorem spokes_transitive (e f : (graph m A B).edgeSet)
    (he : e ∈ spokes m A B) (hf : f ∈ spokes m A B) :
    ∃ g : DihedralGroup m,(leftTranslationHom m A B g).mapEdgeSet e=f := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hf
  refine ⟨y*x⁻¹,?_⟩
  rw [leftTranslate_spokeEdge]
  simp only [mul_assoc,inv_mul_cancel,mul_one]

theorem rimClass_transitive (b q : Bool) (e f : (graph m A B).edgeSet)
    (he : e ∈ rimClass m A B b q) (hf : f ∈ rimClass m A B b q) :
    ∃ g : DihedralGroup m,(leftTranslationHom m A B g).mapEdgeSet e=f := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
  refine ⟨DihedralGroup.r (j-i),?_⟩
  rw [leftTranslate_r_rimEdge,show (j-i)+i=j by abel]

theorem edgeClass_transitive (c : ClassIndex) (e f : (graph m A B).edgeSet)
    (he : e ∈ edgeClass m A B c) (hf : f ∈ edgeClass m A B c) :
    ∃ g : DihedralGroup m,(leftTranslationHom m A B g).mapEdgeSet e=f := by
  cases c with
  | none => exact spokes_transitive m A B e f he hf
  | some c =>
    rcases c with ⟨b,q⟩
    exact rimClass_transitive m A B b q e f he hf

@[instance_reducible] def edgeAction : MulAction (DihedralGroup m) (graph m A B).edgeSet :=
  autEdgeAction (graph m A B) (leftTranslationHom m A B)

#print axioms mk_mem_rimClass_iff
#print axioms edgeClass_exists_unique
#print axioms edgeClass_card
#print axioms edgeClass_stable
#print axioms edgeClass_transitive
end
end GillibertFairTraversal.DihedralTwoCycle
