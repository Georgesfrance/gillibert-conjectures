import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Abel

/-! SOURCE ONLY. Actual cyclic strip with two rim choices per block.
The block/port graph is defined without a vertex-transitivity premise. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph

abbrev Vertex (c mu : ℕ) := (ZMod c × Bool) × ZMod mu
def leftPort {c mu : ℕ} (i : ZMod c) (x : ZMod mu) : Vertex c mu := ((i,false),x)
def rightPort {c mu : ℕ} (i : ZMod c) (x : ZMod mu) : Vertex c mu := ((i,true),x)

def direction {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (u v : Vertex c mu) : Prop :=
  (u.1.2=true ∧ v.1.2=false ∧ v.1.1=u.1.1+1 ∧ v.2=u.2) ∨
  (u.1.2=false ∧ v.1.2=true ∧ u.1.1=v.1.1 ∧
    (v.2=u.2+alpha u.1.1 ∨ v.2=u.2+beta u.1.1))

def graph (c mu : ℕ) (alpha beta : ZMod c → ZMod mu) : SimpleGraph (Vertex c mu) where
  Adj u v := direction alpha beta u v ∨ direction alpha beta v u
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by
    rintro ⟨⟨i,b⟩,x⟩
    cases b <;> simp [direction]⟩

instance (c mu : ℕ) (alpha beta : ZMod c → ZMod mu) :
    DecidableRel (graph c mu alpha beta).Adj := by
  intro u v
  change Decidable (direction alpha beta u v ∨ direction alpha beta v u)
  unfold direction
  infer_instance

theorem matching_adj (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) :
    (graph c mu alpha beta).Adj (rightPort (i-1) x) (leftPort i x) := by
  apply Or.inl
  apply Or.inl
  refine ⟨rfl,rfl,?_,rfl⟩
  dsimp [rightPort,leftPort]
  abel

theorem alpha_adj (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) :
    (graph c mu alpha beta).Adj (leftPort i x) (rightPort i (x+alpha i)) :=
  Or.inl (Or.inr ⟨rfl,rfl,rfl,Or.inl rfl⟩)

theorem beta_adj (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) :
    (graph c mu alpha beta).Adj (leftPort i x) (rightPort i (x+beta i)) :=
  Or.inl (Or.inr ⟨rfl,rfl,rfl,Or.inr rfl⟩)

def fixedChoice {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (i : ZMod c) : ZMod mu :=
  if choice i then beta i else alpha i

theorem fixedChoice_adj (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (i : ZMod c) (x : ZMod mu) :
    (graph c mu alpha beta).Adj (leftPort i x)
      (rightPort i (x+fixedChoice alpha beta choice i)) := by
  cases hi : choice i
  · simpa [fixedChoice,hi] using alpha_adj c mu alpha beta i x
  · simpa [fixedChoice,hi] using beta_adj c mu alpha beta i x

def matchingEdge (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (i : ZMod c) (x : ZMod mu) : (graph c mu alpha beta).edgeSet :=
  ⟨s(rightPort (i-1) x,leftPort i x),matching_adj c mu alpha beta i x⟩

theorem matchingEdge_injective (c mu : ℕ) (alpha beta : ZMod c → ZMod mu) :
    Function.Injective (fun z : ZMod c × ZMod mu => matchingEdge c mu alpha beta z.1 z.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hv := congrArg Subtype.val he
  change s(rightPort (i-1) x,leftPort i x)=s(rightPort (j-1) y,leftPort j y) at hv
  rcases Sym2.eq_iff.mp hv with h | h
  · have hi := congrArg (fun v : Vertex c mu => v.1.1) h.2
    have hx := congrArg (fun v : Vertex c mu => v.2) h.2
    exact Prod.ext hi hx
  · have hb := congrArg (fun v : Vertex c mu => v.1.2) h.1
    exact Bool.noConfusion hb

#print axioms matching_adj
#print axioms fixedChoice_adj
#print axioms matchingEdge_injective
end GillibertFairTraversal.CyclicTwoChoice
