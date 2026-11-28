import ParallelCliqueTruncationBasics

namespace GillibertFairTraversal
open SimpleGraph

def parallelPortPermutation {V : Type} (H : SimpleGraph V) (m : ℕ)
    (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (ParallelPort H m) :=
  (dartAutomorphism H φ).prodCongr σ

theorem parallelPortPermutation_mate {V : Type} (H : SimpleGraph V) (m : ℕ)
    (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (a : ParallelPort H m) :
    parallelPortPermutation H m φ σ (parallelMate H m a) =
      parallelMate H m (parallelPortPermutation H m φ σ a) := rfl

theorem parallelPortPermutation_base {V : Type} (H : SimpleGraph V) (m : ℕ)
    (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (a : ParallelPort H m) :
    (parallelPortPermutation H m φ σ a).1.fst = φ a.1.fst := rfl

def parallelCliqueTruncationAutomorphism {V : Type} (H : SimpleGraph V) (m : ℕ)
    (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) :
    parallelCliqueTruncation H m ≃g parallelCliqueTruncation H m where
  toEquiv := parallelPortPermutation H m φ σ
  map_rel_iff' := by
    intro a b
    change ((φ a.1.fst = φ b.1.fst ∧
      parallelPortPermutation H m φ σ a ≠ parallelPortPermutation H m φ σ b) ∨
      parallelPortPermutation H m φ σ b =
        parallelMate H m (parallelPortPermutation H m φ σ a)) ↔
      ((a.1.fst=b.1.fst ∧ a≠b) ∨ b=parallelMate H m a)
    rw [← parallelPortPermutation_mate]
    simp only [ne_eq,φ.injective.eq_iff,
      (parallelPortPermutation H m φ σ).injective.eq_iff]

def parallelCliqueTruncationAutomorphismHom {V : Type} (H : SimpleGraph V) (m : ℕ) :
    ((H ≃g H) × Equiv.Perm (Fin m)) →*
      (parallelCliqueTruncation H m ≃g parallelCliqueTruncation H m) where
  toFun p := parallelCliqueTruncationAutomorphism H m p.1 p.2
  map_one' := by ext a <;> rfl
  map_mul' p q := by ext a <;> rfl

theorem parallelCliqueTruncation_vertex_transitive {V : Type}
    (H : SimpleGraph V) (m : ℕ)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a=b) :
    ∀ a b : ParallelPort H m, ∃ ψ : parallelCliqueTruncation H m ≃g
      parallelCliqueTruncation H m, ψ a=b := by
  intro a b
  obtain ⟨φ,hφ⟩ := harc a.1 b.1
  refine ⟨parallelCliqueTruncationAutomorphism H m φ (Equiv.swap a.2 b.2),?_⟩
  apply Prod.ext
  · exact hφ
  · change Equiv.swap a.2 b.2 a.2=b.2
    simp

#print axioms parallelCliqueTruncationAutomorphism
#print axioms parallelCliqueTruncationAutomorphismHom
#print axioms parallelCliqueTruncation_vertex_transitive
end GillibertFairTraversal
