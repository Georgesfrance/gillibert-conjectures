import FairGeneralizedPetersenRimEdges
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Bool

/-! SOURCE ONLY, NOT CHECKED. Genuine translations and swap-scale
for the generic GP(n,k), for square k^2 equal to 1 or negative 1, with no parity restriction.
Adapted from the frozen even-GP action proofs; the generic graph uses
its own step-based adjacency, so this source requires a fresh Lean check.
This supplies graph automorphisms, not Hamiltonian paths or Fairness. -/

namespace GillibertFairTraversal.GeneralizedPetersen.SquareActions
open SimpleGraph
noncomputable section

def shiftEquiv (n : ℕ) (t : ZMod (n)) :
    Equiv.Perm (Bool × ZMod (n)) where
  toFun x := (x.1,x.2+t)
  invFun x := (x.1,x.2-t)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

def shift (n k : ℕ) (t : ZMod (n)) : graph n k ≃g graph n k where
  toEquiv := shiftEquiv n t
  map_rel_iff' := by
    rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c <;>
      simp [graph,step,shiftEquiv,add_assoc,add_comm]

@[simp] theorem shift_apply (n k : ℕ) (t : ZMod (n))
    (x : Bool × ZMod (n)) : shift n k t x=(x.1,x.2+t) := rfl

def squareUnit (n k : ℕ)
    (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) :
    (ZMod (n))ˣ := by
  if h : (k : ZMod (n))^2=1 then
    exact ⟨k,k,by simpa only [pow_two] using h,by simpa only [pow_two] using h⟩
  else
    have hn := hsq.resolve_left h
    exact ⟨k,-(k : ZMod (n)),by simpa [pow_two] using congrArg Neg.neg hn,
      by simpa [pow_two] using congrArg Neg.neg hn⟩

@[simp] theorem squareUnit_val (n k : ℕ) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) :
    ((squareUnit n k hsq : (ZMod (n))ˣ) : ZMod (n))=k := by
  unfold squareUnit
  split_ifs <;> rfl

def swapScaleEquiv (n k : ℕ) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) : Equiv.Perm (Bool × ZMod (n)) :=
  Equiv.prodCongr Equiv.boolNot (squareUnit n k hsq).mulLeft

@[simp] theorem swapScaleEquiv_apply (n k : ℕ) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (x : Bool × ZMod (n)) :
    swapScaleEquiv n k hsq x=(!x.1,(k : ZMod (n))*x.2) := by
  rcases x with ⟨b,z⟩
  change (!b,(squareUnit n k hsq : ZMod (n))*z)=(!b,(k : ZMod (n))*z)
  rw [squareUnit_val]

theorem scale_injective (n k : ℕ) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) :
    Function.Injective (fun x : ZMod (n) => (k : ZMod (n))*x) := by
  intro x y h
  apply (squareUnit n k hsq).mulLeft.injective
  change (squareUnit n k hsq : ZMod (n))*x=(squareUnit n k hsq : ZMod (n))*y
  simpa only [squareUnit_val] using h

theorem outer_adj_iff (n k : ℕ) (hn : 3 ≤ n) (x y : ZMod (n)) :
    (graph n k).Adj (false,x) (false,y) ↔ y=x+1 ∨ x=y+1 := by
  constructor
  · intro h
    simpa only [graph,step,ne_eq,Prod.mk.injEq,true_and,Bool.false_eq_true,
      false_and,or_false,not_true_eq_false,false_or,ite_false] using h.2
  · rintro (rfl | rfl)
    · exact outer_adj n k hn x
    · exact (outer_adj n k hn y).symm

theorem inner_adj_iff (n k : ℕ) (hk : (k : ZMod (n)) ≠ 0)
    (x y : ZMod (n)) :
    (graph n k).Adj (true,x) (true,y) ↔
      y=x+(k : ZMod (n)) ∨ x=y+(k : ZMod (n)) := by
  constructor
  · intro h
    simpa only [graph,step,ne_eq,Prod.mk.injEq,true_and,Bool.true_eq_false,
      false_and,false_or,not_true_eq_false,or_false,ite_true] using h.2
  · rintro (rfl | rfl)
    · exact inner_adj n k hk x
    · exact (inner_adj n k hk y).symm

theorem scale_inner_step_iff (n k : ℕ) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) (x y : ZMod (n)) :
    ((k : ZMod (n))*y=(k : ZMod (n))*x+1 ∨
      (k : ZMod (n))*x=(k : ZMod (n))*y+1) ↔
      y=x+(k : ZMod (n)) ∨ x=y+(k : ZMod (n)) := by
  have hinj := scale_injective n k hsq
  rcases hsq with h | h
  · rw [pow_two] at h
    rw [← h,← mul_add,← mul_add]
    exact or_congr hinj.eq_iff hinj.eq_iff
  · have hh : (k : ZMod (n))*(-(k : ZMod (n)))=1 := by
      simpa [pow_two] using congrArg Neg.neg h
    rw [← hh,← mul_add,← mul_add]
    rw [hinj.eq_iff,hinj.eq_iff]
    constructor <;> rintro (hxy | hyx)
    · right; calc x = (x + -↑k)+↑k := by abel
                  _ = y+↑k := by rw [hxy]
    · left; calc y = (y + -↑k)+↑k := by abel
                 _ = x+↑k := by rw [hyx]
    · right; calc x = (x+↑k)+ -↑k := by abel
                  _ = y+ -↑k := by rw [hxy]
    · left; calc y = (y+↑k)+ -↑k := by abel
                 _ = x+ -↑k := by rw [hyx]

def swapScale (n k : ℕ) (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) : graph n k ≃g graph n k where
  toEquiv := swapScaleEquiv n k hsq
  map_rel_iff' := by
    have hk : (k : ZMod (n)) ≠ 0 := by
      intro hk
      have hh : (k : ZMod (n))*0=(k : ZMod (n))*1 := by rw [hk]; simp
      have h01 := scale_injective n k hsq hh
      exact CyclicVoltage.cyclic_one_ne_zero (n) (by omega) h01.symm
    rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c
    · simpa only [swapScaleEquiv_apply,Bool.not_false,outer_adj_iff n k hn,
        inner_adj_iff n k hk,mul_add,mul_one] using
        (or_congr (scale_injective n k hsq).eq_iff
          (scale_injective n k hsq).eq_iff :
          ((k : ZMod (n)) * y = (k : ZMod (n)) * (x+1) ∨
            (k : ZMod (n))*x=(k : ZMod (n))*(y+1)) ↔
            y=x+1 ∨ x=y+1)
    · simp [graph,step,swapScaleEquiv_apply,(scale_injective n k hsq).eq_iff]
    · simp [graph,step,swapScaleEquiv_apply,(scale_injective n k hsq).eq_iff]
    · simpa only [swapScaleEquiv_apply,Bool.not_true,outer_adj_iff n k hn,
        inner_adj_iff n k hk] using scale_inner_step_iff n k hsq x y

@[simp] theorem swapScale_apply (n k : ℕ) (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (x : Bool × ZMod (n)) :
    swapScale n k hn hsq x=(!x.1,(k : ZMod (n))*x.2) :=
  swapScaleEquiv_apply n k hsq x

/-- This is a concrete subgroup of actual graph automorphisms, finite for n>=3.
It preserves the two edge classes, but can exchange the vertex layers. -/
def layerAut (n k : ℕ) : Subgroup (graph n k ≃g graph n k) where
  carrier φ := ∀ x y, (φ x).1=(φ y).1 ↔ x.1=y.1
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro φ ψ hφ hψ x y
    exact (hφ (ψ x) (ψ y)).trans (hψ x y)
  inv_mem' := by
    intro φ hφ x y
    have hx : φ (φ⁻¹ x)=x :=
      congrArg (fun ψ : graph n k ≃g graph n k => ψ x) (mul_inv_cancel φ)
    have hy : φ (φ⁻¹ y)=y :=
      congrArg (fun ψ : graph n k ≃g graph n k => ψ y) (mul_inv_cancel φ)
    have h := hφ (φ⁻¹ x) (φ⁻¹ y)
    rw [hx,hy] at h
    exact h.symm

theorem shift_mem_layerAut (n k : ℕ) (t : ZMod (n)) :
    shift n k t ∈ layerAut n k := by intro x y; rfl

theorem swapScale_mem_layerAut (n k : ℕ) (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) :
    swapScale n k hn hsq ∈ layerAut n k := by
  intro x y
  simp only [swapScale_apply]
  exact Bool.not_injective.eq_iff

theorem layerAut_vertex_transitive (n k : ℕ) (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (x y : Bool × ZMod (n)) :
    ∃ φ : layerAut n k,φ.val x=y := by
  by_cases hb : x.1=y.1
  · refine ⟨⟨shift n k (y.2-x.2),shift_mem_layerAut n k _⟩,?_⟩
    apply Prod.ext
    · exact hb
    · change x.2+(y.2-x.2)=y.2; abel
  · have hflip : (!x.1)=y.1 := by
      cases hx : x.1 <;> cases hy : y.1 <;> simp_all
    let φ : layerAut n k :=
      ⟨shift n k (y.2-(k : ZMod (n))*x.2),shift_mem_layerAut n k _⟩
    let ψ : layerAut n k :=
      ⟨swapScale n k hn hsq,swapScale_mem_layerAut n k hn hsq⟩
    refine ⟨φ*ψ,?_⟩
    change shift n k (y.2-(k : ZMod (n))*x.2) (swapScale n k hn hsq x)=y
    rw [swapScale_apply,shift_apply]
    apply Prod.ext
    · exact hflip
    · change (k : ZMod (n))*x.2+(y.2-(k : ZMod (n))*x.2)=y.2
      abel

#print axioms shift
#print axioms swapScale
#print axioms layerAut
#print axioms layerAut_vertex_transitive
end
end GillibertFairTraversal.GeneralizedPetersen.SquareActions
