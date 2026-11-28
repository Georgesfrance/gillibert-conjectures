import FairGeneralizedPetersenGraph
import FairOddGPCRTGraph

namespace GillibertFairTraversal.GeneralizedPetersen
open SimpleGraph

def crtVertexEquiv (r s : ℕ) (hcop : r.Coprime s) :
    (Bool × ZMod (r*s)) ≃ OddGPCRT.Vertex r s :=
  Equiv.prodCongr (Equiv.refl _) (ZMod.chineseRemainder hcop).toEquiv

theorem crt_map_step (r s k : ℕ) (hcop : r.Coprime s)
    (hk : ZMod.chineseRemainder hcop (k : ZMod (r*s))=(1,-1))
    (b : Bool) (x : ZMod (r*s)) :
    ZMod.chineseRemainder hcop (step (r*s) k b x)=
      OddGPCRT.step b (ZMod.chineseRemainder hcop x) := by
  cases b <;> simp [step,OddGPCRT.step,map_add,hk,sub_eq_add_neg] <;>
    apply Prod.ext <;> rfl

/-- Genuine graph isomorphism, with the inner step's CRT coordinates explicit. -/
def crtGraphIso (r s k : ℕ) (hcop : r.Coprime s)
    (hk : ZMod.chineseRemainder hcop (k : ZMod (r*s))=(1,-1)) :
    graph (r*s) k ≃g OddGPCRT.graph r s where
  toEquiv := crtVertexEquiv r s hcop
  map_rel_iff' := by
    intro x y
    rcases x with ⟨b,u⟩
    rcases y with ⟨c,v⟩
    let e := ZMod.chineseRemainder hcop
    have hne : (b,e u)≠(c,e v) ↔ (b,u)≠(c,v) := by
      change crtVertexEquiv r s hcop (b,u)≠crtVertexEquiv r s hcop (c,v) ↔
        (b,u)≠(c,v)
      exact (crtVertexEquiv r s hcop).injective.ne_iff
    have hnext (d : Bool) (z w : ZMod (r*s)) :
        e w=OddGPCRT.step d (e z) ↔ w=step (r*s) k d z := by
      rw [← crt_map_step r s k hcop hk d z]
      exact e.injective.eq_iff
    have heq : e u=e v ↔ u=v := e.injective.eq_iff
    change ((b,e u)≠(c,e v) ∧
      ((b=c ∧ (e v=OddGPCRT.step b (e u) ∨ e u=OddGPCRT.step b (e v))) ∨
        (b≠c ∧ e u=e v))) ↔
      ((b,u)≠(c,v) ∧
        ((b=c ∧ (v=step (r*s) k b u ∨ u=step (r*s) k b v)) ∨
          (b≠c ∧ u=v)))
    rw [hne,hnext,hnext,heq]

#print axioms crtVertexEquiv
#print axioms crt_map_step
#print axioms crtGraphIso
end GillibertFairTraversal.GeneralizedPetersen
