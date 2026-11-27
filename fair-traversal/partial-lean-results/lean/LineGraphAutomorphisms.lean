import TruncationReduction

namespace GillibertFairTraversal
open SimpleGraph

/-- The genuine action induced on the line graph by base automorphisms. -/
def lineGraphAutomorphismHom {V : Type*} (B : SimpleGraph V) :
    (B ≃g B) →* (B.lineGraph ≃g B.lineGraph) where
  toFun := fun φ => φ.lineGraph
  map_one' := by
    apply DFunLike.ext
    intro e
    apply Subtype.ext
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v => rfl
  map_mul' φ ψ := by
    apply DFunLike.ext
    intro e
    apply Subtype.ext
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v => rfl

theorem lineGraphAutomorphism_apply {V : Type*} (B : SimpleGraph V)
    (φ : B ≃g B) (e : B.edgeSet) :
    (lineGraphAutomorphismHom B φ e).val = e.val.map φ := rfl

def lineGraphRepresentation {V Γ : Type*} [Group Γ] (B : SimpleGraph V)
    (ρ : Γ →* (B ≃g B)) : Γ →* (B.lineGraph ≃g B.lineGraph) :=
  (lineGraphAutomorphismHom B).comp ρ

theorem lineGraphRepresentation_apply {V Γ : Type*} [Group Γ] (B : SimpleGraph V)
    (ρ : Γ →* (B ≃g B)) (g : Γ) (e : B.edgeSet) :
    lineGraphRepresentation B ρ g e = (ρ g).mapEdgeSet e := rfl

#print axioms lineGraphAutomorphismHom
end GillibertFairTraversal
