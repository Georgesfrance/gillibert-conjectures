import FairEvenGPGraph
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Bool

namespace GillibertFairTraversal.EvenGP
open SimpleGraph
noncomputable section

def shiftEquiv (m : ℕ) (t : ZMod (2*m)) :
    Equiv.Perm (Bool × ZMod (2*m)) where
  toFun x := (x.1,x.2+t)
  invFun x := (x.1,x.2-t)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

def shift (m k : ℕ) (t : ZMod (2*m)) : graph m k ≃g graph m k where
  toEquiv := shiftEquiv m t
  map_rel_iff' := by
    rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c <;>
      simp [graph,shiftEquiv,add_assoc,add_comm]

@[simp] theorem shift_apply (m k : ℕ) (t : ZMod (2*m))
    (x : Bool × ZMod (2*m)) : shift m k t x=(x.1,x.2+t) := rfl

def squareUnit (m k : ℕ)
    (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    (ZMod (2*m))ˣ := by
  if h : (k : ZMod (2*m))^2=1 then
    exact ⟨k,k,by simpa only [pow_two] using h,by simpa only [pow_two] using h⟩
  else
    have hn := hsq.resolve_left h
    exact ⟨k,-(k : ZMod (2*m)),by simpa [pow_two] using congrArg Neg.neg hn,
      by simpa [pow_two] using congrArg Neg.neg hn⟩

@[simp] theorem squareUnit_val (m k : ℕ) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    ((squareUnit m k hsq : (ZMod (2*m))ˣ) : ZMod (2*m))=k := by
  unfold squareUnit
  split_ifs <;> rfl

def swapScaleEquiv (m k : ℕ) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) : Equiv.Perm (Bool × ZMod (2*m)) :=
  Equiv.prodCongr Equiv.boolNot (squareUnit m k hsq).mulLeft

@[simp] theorem swapScaleEquiv_apply (m k : ℕ) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (x : Bool × ZMod (2*m)) :
    swapScaleEquiv m k hsq x=(!x.1,(k : ZMod (2*m))*x.2) := by
  rcases x with ⟨b,z⟩
  change (!b,(squareUnit m k hsq : ZMod (2*m))*z)=(!b,(k : ZMod (2*m))*z)
  rw [squareUnit_val]

theorem scale_injective (m k : ℕ) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    Function.Injective (fun x : ZMod (2*m) => (k : ZMod (2*m))*x) := by
  intro x y h
  apply (squareUnit m k hsq).mulLeft.injective
  change (squareUnit m k hsq : ZMod (2*m))*x=(squareUnit m k hsq : ZMod (2*m))*y
  simpa only [squareUnit_val] using h

theorem outer_adj_iff (m k : ℕ) (hm : 2 ≤ m) (x y : ZMod (2*m)) :
    (graph m k).Adj (false,x) (false,y) ↔ y=x+1 ∨ x=y+1 := by
  constructor
  · intro h
    simpa only [graph,ne_eq,Prod.mk.injEq,true_and,Bool.false_eq_true,
      false_and,or_false,not_true_eq_false,false_or] using h.2
  · rintro (rfl | rfl)
    · exact outer_adj m k hm x
    · exact (outer_adj m k hm y).symm

theorem inner_adj_iff (m k : ℕ) (hk : (k : ZMod (2*m)) ≠ 0)
    (x y : ZMod (2*m)) :
    (graph m k).Adj (true,x) (true,y) ↔
      y=x+(k : ZMod (2*m)) ∨ x=y+(k : ZMod (2*m)) := by
  constructor
  · intro h
    simpa only [graph,ne_eq,Prod.mk.injEq,true_and,Bool.true_eq_false,
      false_and,false_or,not_true_eq_false,or_false] using h.2
  · rintro (rfl | rfl)
    · exact inner_adj m k hk x
    · exact (inner_adj m k hk y).symm

theorem scale_inner_step_iff (m k : ℕ) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) (x y : ZMod (2*m)) :
    ((k : ZMod (2*m))*y=(k : ZMod (2*m))*x+1 ∨
      (k : ZMod (2*m))*x=(k : ZMod (2*m))*y+1) ↔
      y=x+(k : ZMod (2*m)) ∨ x=y+(k : ZMod (2*m)) := by
  have hinj := scale_injective m k hsq
  rcases hsq with h | h
  · rw [pow_two] at h
    rw [← h,← mul_add,← mul_add]
    exact or_congr hinj.eq_iff hinj.eq_iff
  · have hh : (k : ZMod (2*m))*(-(k : ZMod (2*m)))=1 := by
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

def swapScale (m k : ℕ) (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) : graph m k ≃g graph m k where
  toEquiv := swapScaleEquiv m k hsq
  map_rel_iff' := by
    have hk : (k : ZMod (2*m)) ≠ 0 := by
      intro hk
      have hh : (k : ZMod (2*m))*0=(k : ZMod (2*m))*1 := by rw [hk]; simp
      have h01 := scale_injective m k hsq hh
      exact CyclicVoltage.cyclic_one_ne_zero (2*m) (by omega) h01.symm
    rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c
    · simpa only [swapScaleEquiv_apply,Bool.not_false,outer_adj_iff m k hm,
        inner_adj_iff m k hk,mul_add,mul_one] using
        (or_congr (scale_injective m k hsq).eq_iff
          (scale_injective m k hsq).eq_iff :
          ((k : ZMod (2*m)) * y = (k : ZMod (2*m)) * (x+1) ∨
            (k : ZMod (2*m))*x=(k : ZMod (2*m))*(y+1)) ↔
            y=x+1 ∨ x=y+1)
    · simp [graph,swapScaleEquiv_apply,(scale_injective m k hsq).eq_iff]
    · simp [graph,swapScaleEquiv_apply,(scale_injective m k hsq).eq_iff]
    · simpa only [swapScaleEquiv_apply,Bool.not_true,outer_adj_iff m k hm,
        inner_adj_iff m k hk] using scale_inner_step_iff m k hsq x y

@[simp] theorem swapScale_apply (m k : ℕ) (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (x : Bool × ZMod (2*m)) :
    swapScale m k hm hsq x=(!x.1,(k : ZMod (2*m))*x.2) :=
  swapScaleEquiv_apply m k hsq x

/-- This is a concrete finite subgroup of actual graph automorphisms.
It preserves the two edge classes, but can exchange the vertex layers. -/
def layerAut (m k : ℕ) : Subgroup (graph m k ≃g graph m k) where
  carrier φ := ∀ x y, (φ x).1=(φ y).1 ↔ x.1=y.1
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro φ ψ hφ hψ x y
    exact (hφ (ψ x) (ψ y)).trans (hψ x y)
  inv_mem' := by
    intro φ hφ x y
    have hx : φ (φ⁻¹ x)=x :=
      congrArg (fun ψ : graph m k ≃g graph m k => ψ x) (mul_inv_cancel φ)
    have hy : φ (φ⁻¹ y)=y :=
      congrArg (fun ψ : graph m k ≃g graph m k => ψ y) (mul_inv_cancel φ)
    have h := hφ (φ⁻¹ x) (φ⁻¹ y)
    rw [hx,hy] at h
    exact h.symm

theorem shift_mem_layerAut (m k : ℕ) (t : ZMod (2*m)) :
    shift m k t ∈ layerAut m k := by intro x y; rfl

theorem swapScale_mem_layerAut (m k : ℕ) (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    swapScale m k hm hsq ∈ layerAut m k := by
  intro x y
  simp only [swapScale_apply]
  exact Bool.not_injective.eq_iff

theorem layerAut_vertex_transitive (m k : ℕ) (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (x y : Bool × ZMod (2*m)) :
    ∃ φ : layerAut m k,φ.val x=y := by
  by_cases hb : x.1=y.1
  · refine ⟨⟨shift m k (y.2-x.2),shift_mem_layerAut m k _⟩,?_⟩
    apply Prod.ext
    · exact hb
    · change x.2+(y.2-x.2)=y.2; abel
  · have hn : (!x.1)=y.1 := by
      cases hx : x.1 <;> cases hy : y.1 <;> simp_all
    let φ : layerAut m k :=
      ⟨shift m k (y.2-(k : ZMod (2*m))*x.2),shift_mem_layerAut m k _⟩
    let ψ : layerAut m k :=
      ⟨swapScale m k hm hsq,swapScale_mem_layerAut m k hm hsq⟩
    refine ⟨φ*ψ,?_⟩
    change shift m k (y.2-(k : ZMod (2*m))*x.2) (swapScale m k hm hsq x)=y
    rw [swapScale_apply,shift_apply]
    apply Prod.ext
    · exact hn
    · change (k : ZMod (2*m))*x.2+(y.2-(k : ZMod (2*m))*x.2)=y.2
      abel

#print axioms shift
#print axioms swapScale
#print axioms layerAut
#print axioms layerAut_vertex_transitive
end
end GillibertFairTraversal.EvenGP
