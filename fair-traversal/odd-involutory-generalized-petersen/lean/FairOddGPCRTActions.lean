import FairOddGPCRTGraph
import Mathlib.Logic.Equiv.Bool

namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph

def coordinateGraphIso (r s : ℕ) (π : Equiv.Perm Bool)
    (e : Equiv.Perm (Coord r s))
    (hstep : ∀ b x,e (step b x)=step (π b) (e x)) : graph r s ≃g graph r s where
  toEquiv := Equiv.prodCongr π e
  map_rel_iff' := by
    rintro ⟨b,u⟩ ⟨c,v⟩
    have hne : (π b,e u)≠(π c,e v) ↔ (b,u)≠(c,v) := by
      change (Equiv.prodCongr π e) (b,u)≠(Equiv.prodCongr π e) (c,v) ↔ _
      exact (Equiv.prodCongr π e).injective.ne_iff
    have hb : π b=π c ↔ b=c := π.injective.eq_iff
    have hnb : π b≠π c ↔ b≠c := not_congr hb
    have hnext (d : Bool) (x y : Coord r s) :
        e y=step (π d) (e x) ↔ y=step d x := by
      rw [← hstep]
      exact e.injective.eq_iff
    change ((π b,e u)≠(π c,e v) ∧
      ((π b=π c ∧ (e v=step (π b) (e u) ∨ e u=step (π b) (e v))) ∨
        (π b≠π c ∧ e u=e v))) ↔
      ((b,u)≠(c,v) ∧
        ((b=c ∧ (v=step b u ∨ u=step b v)) ∨ (b≠c ∧ u=v)))
    simp only [hne,hb,hnb,hnext,e.injective.eq_iff]

def coordShiftEquiv (r s : ℕ) (t : Coord r s) : Equiv.Perm (Coord r s) where
  toFun x := x+t
  invFun x := x-t
  left_inv x := by simp
  right_inv x := by simp

def shift (r s : ℕ) (t : Coord r s) : graph r s ≃g graph r s :=
  coordinateGraphIso r s (Equiv.refl _) (coordShiftEquiv r s t) (by
    intro b x
    cases b <;> apply Prod.ext <;> simp [step,coordShiftEquiv] <;> abel)

@[simp] theorem shift_apply (r s : ℕ) (t : Coord r s) (x : Vertex r s) :
    shift r s t x=(x.1,x.2+t) := rfl

def reflectEquiv (r s : ℕ) : Equiv.Perm (Coord r s) where
  toFun x := (x.1,-x.2)
  invFun x := (x.1,-x.2)
  left_inv x := by simp
  right_inv x := by simp

def swapReflect (r s : ℕ) : graph r s ≃g graph r s :=
  coordinateGraphIso r s Equiv.boolNot (reflectEquiv r s) (by
    intro b x
    cases b <;> apply Prod.ext <;> simp [step,reflectEquiv,sub_eq_add_neg] <;> abel)

@[simp] theorem swapReflect_apply (r s : ℕ) (x : Vertex r s) :
    swapReflect r s x=(!x.1,(x.2.1,-x.2.2)) := rfl

/-- Actual automorphisms preserving equality of vertex layers. -/
def layerAut (r s : ℕ) : Subgroup (graph r s ≃g graph r s) where
  carrier φ := ∀ x y,(φ x).1=(φ y).1 ↔ x.1=y.1
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro φ ψ hφ hψ x y
    exact (hφ (ψ x) (ψ y)).trans (hψ x y)
  inv_mem' := by
    intro φ hφ x y
    have hx : φ (φ⁻¹ x)=x :=
      congrArg (fun ψ : graph r s ≃g graph r s => ψ x) (mul_inv_cancel φ)
    have hy : φ (φ⁻¹ y)=y :=
      congrArg (fun ψ : graph r s ≃g graph r s => ψ y) (mul_inv_cancel φ)
    have h := hφ (φ⁻¹ x) (φ⁻¹ y)
    rw [hx,hy] at h
    exact h.symm

theorem shift_mem_layerAut (r s : ℕ) (t : Coord r s) :
    shift r s t ∈ layerAut r s := by intro x y; rfl

theorem swapReflect_mem_layerAut (r s : ℕ) : swapReflect r s ∈ layerAut r s := by
  intro x y
  simp only [swapReflect_apply]
  exact Bool.not_injective.eq_iff

theorem layerAut_vertex_transitive (r s : ℕ) (x y : Vertex r s) :
    ∃ φ : layerAut r s,φ.val x=y := by
  by_cases hb : x.1=y.1
  · refine ⟨⟨shift r s (y.2-x.2),shift_mem_layerAut r s _⟩,?_⟩
    apply Prod.ext
    · exact hb
    · change x.2+(y.2-x.2)=y.2
      abel
  · have hn : (!x.1)=y.1 := by
      cases hx : x.1 <;> cases hy : y.1 <;> simp_all
    let z : Coord r s := (x.2.1,-x.2.2)
    let φ : layerAut r s := ⟨shift r s (y.2-z),shift_mem_layerAut r s _⟩
    let ψ : layerAut r s := ⟨swapReflect r s,swapReflect_mem_layerAut r s⟩
    refine ⟨φ*ψ,?_⟩
    change shift r s (y.2-z) (swapReflect r s x)=y
    rw [swapReflect_apply,shift_apply]
    apply Prod.ext
    · exact hn
    · change z+(y.2-z)=y.2
      abel

#print axioms shift
#print axioms swapReflect
#print axioms layerAut_vertex_transitive
end GillibertFairTraversal.OddGPCRT
