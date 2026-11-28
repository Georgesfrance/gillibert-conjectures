import TruncationReduction

namespace GillibertFairTraversal
open SimpleGraph
variable {V : Type} (H : SimpleGraph V)

def dartAutomorphism (φ : H ≃g H) : Equiv.Perm H.Dart where
  toFun := φ.toHom.mapDart
  invFun := φ.symm.toHom.mapDart
  left_inv a := by
    apply Dart.ext
    apply Prod.ext <;> simp [Hom.mapDart]
  right_inv a := by
    apply Dart.ext
    apply Prod.ext <;> simp [Hom.mapDart]

theorem dartAutomorphism_symm (φ : H ≃g H) (a : H.Dart) :
    dartAutomorphism H φ a.symm = (dartAutomorphism H φ a).symm := rfl

/-- Every base automorphism acts on all ports and preserves the truncation. -/
def cliqueTruncationAutomorphism (φ : H ≃g H) : cliqueTruncation H ≃g cliqueTruncation H where
  toEquiv := dartAutomorphism H φ
  map_rel_iff' := by
    intro a b
    change ((φ a.fst = φ b.fst ∧ dartAutomorphism H φ a ≠ dartAutomorphism H φ b) ∨
      dartAutomorphism H φ b = (dartAutomorphism H φ a).symm) ↔
      ((a.fst = b.fst ∧ a ≠ b) ∨ b = a.symm)
    rw [← dartAutomorphism_symm]
    simp only [ne_eq, φ.injective.eq_iff, (dartAutomorphism H φ).injective.eq_iff]

def cliqueTruncationAutomorphismHom : (H ≃g H) →* (cliqueTruncation H ≃g cliqueTruncation H) where
  toFun := cliqueTruncationAutomorphism H
  map_one' := by
    ext a <;> rfl
  map_mul' φ ψ := by
    ext a <;> rfl

/-- The induced automorphisms preserve exactly the external-matching class. -/
theorem cliqueTruncationAutomorphism_crosses_iff [DecidableEq V]
    (φ : H ≃g H) (e : Sym2 H.Dart) :
    crossesBlocks (fun a : H.Dart => a.fst) (e.map (cliqueTruncationAutomorphism H φ)) ↔
      crossesBlocks (fun a : H.Dart => a.fst) e := by
  induction e using Sym2.ind with
  | _ a b =>
    change (¬ φ a.fst = φ b.fst) ↔ ¬ a.fst = b.fst
    simp only [φ.injective.eq_iff]

#print axioms cliqueTruncationAutomorphismHom
#print axioms cliqueTruncationAutomorphism_crosses_iff
end GillibertFairTraversal
