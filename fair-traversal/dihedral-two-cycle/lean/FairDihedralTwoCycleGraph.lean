import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Abel

/-! SOURCE ONLY, NOT COMPILED.
Two actual dihedral Cayley cycles joined by their identity matching.
Vertices are layer × DihedralGroup m; rim generators act on the RIGHT,
so genuine LEFT translations are graph automorphisms. No Hamiltonian
path, profile, transitivity between layers, or LP premise is assumed.
The future cycle hypotheses are m≥2 and IsUnit(B-A); the graph and its
left action are defined without those hypotheses. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph

abbrev Vertex (m : ℕ) := Bool × DihedralGroup m

def reflectionIndex {m : ℕ} (A B : ZMod m) (layer color : Bool) : ZMod m :=
  if layer then (if color then B else A) else (if color then 1 else 0)

def rimGenerator {m : ℕ} (A B : ZMod m) (layer color : Bool) : DihedralGroup m :=
  DihedralGroup.sr (reflectionIndex A B layer color)

theorem rimGenerator_mul_self {m : ℕ} (A B : ZMod m) (b c : Bool) :
    rimGenerator A B b c * rimGenerator A B b c=1 := by
  exact DihedralGroup.sr_mul_self _

theorem rimGenerator_ne_one {m : ℕ} (A B : ZMod m) (b c : Bool) :
    rimGenerator A B b c ≠ 1 := by
  intro h
  change DihedralGroup.sr (reflectionIndex A B b c)=DihedralGroup.r 0 at h
  cases h

def graph (m : ℕ) (A B : ZMod m) : SimpleGraph (Vertex m) where
  Adj x y := x≠y ∧
    ((x.1≠y.1 ∧ x.2=y.2) ∨
      (x.1=y.1 ∧ ∃ c : Bool,y.2=x.2*rimGenerator A B x.1 c))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with ⟨hb,hg⟩ | ⟨hb,c,hy⟩
    · exact Or.inl ⟨hb.symm,hg.symm⟩
    · refine Or.inr ⟨hb.symm,c,?_⟩
      rw [← hb,hy,mul_assoc,rimGenerator_mul_self,mul_one]⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance (m : ℕ) (A B : ZMod m) : DecidableRel (graph m A B).Adj := fun x y =>
  inferInstanceAs (Decidable (x≠y ∧
    ((x.1≠y.1 ∧ x.2=y.2) ∨
      (x.1=y.1 ∧ ∃ c : Bool,y.2=x.2*rimGenerator A B x.1 c))))

theorem spoke_adj (m : ℕ) (A B : ZMod m) (h : DihedralGroup m) :
    (graph m A B).Adj (false,h) (true,h) :=
  ⟨by simp,Or.inl ⟨by simp,rfl⟩⟩

theorem rim_adj (m : ℕ) (A B : ZMod m) (b c : Bool) (h : DihedralGroup m) :
    (graph m A B).Adj (b,h) (b,h*rimGenerator A B b c) := by
  have hne : (b,h)≠(b,h*rimGenerator A B b c) := by
    intro he
    have hh := congrArg Prod.snd he
    have hg : rimGenerator A B b c=1 := by
      apply mul_left_cancel (a := h)
      calc h*rimGenerator A B b c = h := hh.symm
           _ = h*1 := (mul_one h).symm
    exact rimGenerator_ne_one A B b c hg
  exact ⟨hne,Or.inr ⟨rfl,c,rfl⟩⟩

/-- Concrete coordinates; the Bool here is group kind, not graph layer. -/
def groupCoordEquiv (m : ℕ) : Bool × ZMod m ≃ DihedralGroup m where
  toFun x := if x.1 then DihedralGroup.sr x.2 else DihedralGroup.r x.2
  invFun
    | DihedralGroup.r i => (false,i)
    | DihedralGroup.sr i => (true,i)
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro (i | i) <;> rfl

@[simp] theorem groupCoordEquiv_false (m : ℕ) (i : ZMod m) :
    groupCoordEquiv m (false,i)=DihedralGroup.r i := rfl

@[simp] theorem groupCoordEquiv_true (m : ℕ) (i : ZMod m) :
    groupCoordEquiv m (true,i)=DihedralGroup.sr i := rfl

@[simp] theorem r_mul_rimGenerator {m : ℕ} (A B : ZMod m) (b c : Bool) (i : ZMod m) :
    DihedralGroup.r i * rimGenerator A B b c=
      DihedralGroup.sr (reflectionIndex A B b c-i) := rfl

@[simp] theorem sr_mul_rimGenerator {m : ℕ} (A B : ZMod m) (b c : Bool) (i : ZMod m) :
    DihedralGroup.sr i * rimGenerator A B b c=
      DihedralGroup.r (reflectionIndex A B b c-i) := rfl

theorem rim_adj_r (m : ℕ) (A B : ZMod m) (b c : Bool) (i : ZMod m) :
    (graph m A B).Adj (b,DihedralGroup.r i)
      (b,DihedralGroup.sr (reflectionIndex A B b c-i)) := by
  simpa only [r_mul_rimGenerator] using rim_adj m A B b c (DihedralGroup.r i)

theorem rim_adj_sr (m : ℕ) (A B : ZMod m) (b c : Bool) (i : ZMod m) :
    (graph m A B).Adj (b,DihedralGroup.sr i)
      (b,DihedralGroup.r (reflectionIndex A B b c-i)) := by
  simpa only [sr_mul_rimGenerator] using rim_adj m A B b c (DihedralGroup.sr i)

theorem two_rim_steps {m : ℕ} (A B : ZMod m) (b c d : Bool) (i : ZMod m) :
    (DihedralGroup.r i * rimGenerator A B b c) * rimGenerator A B b d=
      DihedralGroup.r (i+reflectionIndex A B b d-reflectionIndex A B b c) := by
  rw [r_mul_rimGenerator,sr_mul_rimGenerator]
  congr 1
  abel

theorem outer_two_steps {m : ℕ} (A B : ZMod m) (i : ZMod m) :
    (DihedralGroup.r i * rimGenerator A B false false) * rimGenerator A B false true=
      DihedralGroup.r (i+1) := by
  simpa [reflectionIndex] using two_rim_steps A B false false true i

theorem inner_two_steps {m : ℕ} (A B : ZMod m) (i : ZMod m) :
    (DihedralGroup.r i * rimGenerator A B true false) * rimGenerator A B true true=
      DihedralGroup.r (i+(B-A)) := by
  simpa [reflectionIndex,sub_eq_add_neg,add_assoc] using two_rim_steps A B true false true i

def leftTranslateEquiv (m : ℕ) (g : DihedralGroup m) : Equiv.Perm (Vertex m) where
  toFun x := (x.1,g*x.2)
  invFun x := (x.1,g⁻¹*x.2)
  left_inv := by rintro ⟨b,h⟩; simp
  right_inv := by rintro ⟨b,h⟩; simp

def leftTranslate (m : ℕ) (A B : ZMod m) (g : DihedralGroup m) :
    graph m A B ≃g graph m A B where
  toEquiv := leftTranslateEquiv m g
  map_rel_iff' := by
    rintro ⟨b,x⟩ ⟨c,y⟩
    have hne : (b,g*x)≠(c,g*y) ↔ (b,x)≠(c,y) := by
      change (leftTranslateEquiv m g) (b,x)≠(leftTranslateEquiv m g) (c,y) ↔ _
      exact (leftTranslateEquiv m g).injective.ne_iff
    change ((b,g*x)≠(c,g*y) ∧
      ((b≠c ∧ g*x=g*y) ∨
        (b=c ∧ ∃ q : Bool,g*y=(g*x)*rimGenerator A B b q))) ↔
      ((b,x)≠(c,y) ∧ ((b≠c ∧ x=y) ∨
        (b=c ∧ ∃ q : Bool,y=x*rimGenerator A B b q)))
    simp only [hne,mul_assoc,mul_left_cancel_iff]

@[simp] theorem leftTranslate_apply (m : ℕ) (A B : ZMod m)
    (g : DihedralGroup m) (x : Vertex m) :
    leftTranslate m A B g x=(x.1,g*x.2) := rfl

def leftTranslationHom (m : ℕ) (A B : ZMod m) :
    DihedralGroup m →* (graph m A B ≃g graph m A B) where
  toFun := leftTranslate m A B
  map_one' := by
    apply DFunLike.ext
    rintro ⟨b,h⟩
    change (b,1*h)=(b,h)
    exact Prod.ext rfl (one_mul h)
  map_mul' := by
    intro g h
    apply DFunLike.ext
    rintro ⟨b,x⟩
    change (b,(g*h)*x)=(b,g*(h*x))
    exact Prod.ext rfl (mul_assoc g h x)

@[simp] theorem leftTranslate_r_r (m : ℕ) (A B : ZMod m) (b : Bool) (i j : ZMod m) :
    leftTranslate m A B (DihedralGroup.r i) (b,DihedralGroup.r j)=
      (b,DihedralGroup.r (i+j)) := rfl

@[simp] theorem leftTranslate_r_sr (m : ℕ) (A B : ZMod m) (b : Bool) (i j : ZMod m) :
    leftTranslate m A B (DihedralGroup.r i) (b,DihedralGroup.sr j)=
      (b,DihedralGroup.sr (j-i)) := rfl

@[simp] theorem leftTranslate_sr_r (m : ℕ) (A B : ZMod m) (b : Bool) (i j : ZMod m) :
    leftTranslate m A B (DihedralGroup.sr i) (b,DihedralGroup.r j)=
      (b,DihedralGroup.sr (i+j)) := rfl

@[simp] theorem leftTranslate_sr_sr (m : ℕ) (A B : ZMod m) (b : Bool) (i j : ZMod m) :
    leftTranslate m A B (DihedralGroup.sr i) (b,DihedralGroup.sr j)=
      (b,DihedralGroup.r (j-i)) := rfl

theorem leftTranslate_transitive_on_layer (m : ℕ) (A B : ZMod m)
    (b : Bool) (x y : DihedralGroup m) :
    ∃ g : DihedralGroup m,leftTranslate m A B g (b,x)=(b,y) := by
  refine ⟨y*x⁻¹,?_⟩
  simp only [leftTranslate_apply]
  apply Prod.ext
  · rfl
  · simp [mul_assoc]

/-! The five candidate actual classes. Their definitions and separate
image cardinalities require no orbit-profile assumptions. Disjointness
between the two rim classes in each layer will later use m≥2 and A≠B
(which follows from IsUnit(B-A) under m≥2). -/
noncomputable section
variable (m : ℕ) (A B : ZMod m)

def spokeEdge (h : DihedralGroup m) : (graph m A B).edgeSet :=
  ⟨s((false,h),(true,h)),spoke_adj m A B h⟩

def rimEdge (b c : Bool) (i : ZMod m) : (graph m A B).edgeSet :=
  ⟨s((b,DihedralGroup.r i),(b,DihedralGroup.r i*rimGenerator A B b c)),
    rim_adj m A B b c (DihedralGroup.r i)⟩

def spokes [NeZero m] : Finset (graph m A B).edgeSet :=
  Finset.univ.image (spokeEdge m A B)

def rimClass [NeZero m] (b c : Bool) : Finset (graph m A B).edgeSet :=
  Finset.univ.image (rimEdge m A B b c)

theorem spokeEdge_injective : Function.Injective (spokeEdge m A B) := by
  intro x y hxy
  have h := congrArg (fun e : (graph m A B).edgeSet => e.val.map Prod.snd) hxy
  change s(x,x)=s(y,y) at h
  rcases Sym2.eq_iff.mp h with h | h <;> exact h.1

theorem rimEdge_injective (b c : Bool) : Function.Injective (rimEdge m A B b c) := by
  intro i j hij
  have h := congrArg Subtype.val hij
  change s((b,DihedralGroup.r i),(b,DihedralGroup.r i*rimGenerator A B b c))=
    s((b,DihedralGroup.r j),(b,DihedralGroup.r j*rimGenerator A B b c)) at h
  rcases Sym2.eq_iff.mp h with h | h
  · exact DihedralGroup.r.inj (congrArg Prod.snd h.1)
  · have bad := congrArg Prod.snd h.1
    simp only [r_mul_rimGenerator] at bad
    cases bad

theorem spokes_card [NeZero m] : (spokes m A B).card=2*m := by
  rw [spokes,Finset.card_image_of_injective _ (spokeEdge_injective m A B)]
  simpa only [Finset.card_univ] using (DihedralGroup.card (n := m))

theorem rimClass_card [NeZero m] (b c : Bool) : (rimClass m A B b c).card=m := by
  rw [rimClass,Finset.card_image_of_injective _ (rimEdge_injective m A B b c)]
  simp only [Finset.card_univ,ZMod.card]

#print axioms rim_adj
#print axioms inner_two_steps
#print axioms leftTranslationHom
#print axioms leftTranslate_transitive_on_layer
#print axioms spokes_card
#print axioms rimClass_card
end
end GillibertFairTraversal.DihedralTwoCycle
