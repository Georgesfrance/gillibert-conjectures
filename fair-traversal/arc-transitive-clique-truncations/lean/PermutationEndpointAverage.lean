import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
Locally certified with Lean 4.33.1; see paired clean check log.
First ingredients for the exact fixed-endpoint permutation average.
No factorial formula is required: cardinalities of permutation groups are
kept symbolic, and orbit averaging supplies the incidence coefficients.
-/

namespace GillibertFairTraversal.PermutationEndpointAverage

open scoped BigOperators

section OrbitAverage

variable {Γ E : Type*} [Group Γ] [Fintype Γ] [Fintype E] [MulAction Γ E]

omit [Fintype E] in
theorem orbit_sum_eq (f : E → ℝ) (x y : E) (h : Γ) (hxy : h • x = y) :
    (∑ g : Γ, f (g • x)) = ∑ g : Γ, f (g • y) := by
  apply Fintype.sum_equiv (Equiv.mulRight h⁻¹)
  intro g
  change f (g • x) = f ((g * h⁻¹) • y)
  rw [mul_smul, ← hxy, inv_smul_smul]

/-- Exact finite average over a transitive group, with no division. -/
theorem transitive_orbit_sum (f : E → ℝ)
    (htrans : ∀ x y : E, ∃ g : Γ, g • x = y) (x : E) :
    (Fintype.card E : ℝ) * (∑ g : Γ, f (g • x)) =
      (Fintype.card Γ : ℝ) * (∑ e : E, f e) := by
  have hconst (y : E) : (∑ g : Γ, f (g • y)) = ∑ g : Γ, f (g • x) := by
    obtain ⟨h, hh⟩ := htrans y x
    exact orbit_sum_eq f y x h hh
  calc
    _ = ∑ y : E, ∑ g : Γ, f (g • y) := by simp [hconst]
    _ = ∑ g : Γ, ∑ y : E, f (g • y) := Finset.sum_comm
    _ = ∑ _g : Γ, ∑ y : E, f y := by
      apply Finset.sum_congr rfl
      intro g hg
      apply Fintype.sum_equiv (MulAction.toPerm g)
      intro y
      rfl
    _ = _ := by simp

end OrbitAverage

section Permutations

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem permutation_point_transitive (x y : I) :
    ∃ σ : Equiv.Perm I, σ x = y := by
  exact ⟨Equiv.swap x y, by simp⟩

abbrev DistinctPair (I : Type*) := {p : I × I // p.1 ≠ p.2}

instance : MulAction (Equiv.Perm I) (DistinctPair I) where
  smul σ p := ⟨(σ p.1.1, σ p.1.2), fun h => p.2 (σ.injective h)⟩
  one_smul p := by apply Subtype.ext; rfl
  mul_smul σ τ p := by apply Subtype.ext; rfl

omit [Fintype I] in
theorem permutation_two_points (a b c d : I) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm I, σ a = c ∧ σ b = d := by
  let α := Equiv.swap a c
  have hα : α a = c := by simp [α]
  have hc : c ≠ α b := by
    intro he
    exact hab (α.injective (hα.trans he))
  let β := Equiv.swap (α b) d
  refine ⟨β * α, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, hα]
    exact Equiv.swap_apply_of_ne_of_ne hc hcd
  · simp [β, Equiv.Perm.mul_apply]

omit [Fintype I] in
theorem permutation_pair_transitive (p q : DistinctPair I) :
    ∃ σ : Equiv.Perm I, σ • p = q := by
  obtain ⟨σ, h₁, h₂⟩ := permutation_two_points p.1.1 p.1.2 q.1.1 q.1.2 p.2 q.2
  refine ⟨σ, ?_⟩
  apply Subtype.ext
  exact Prod.ext h₁ h₂

theorem card_distinctPair : Fintype.card (DistinctPair I) =
    Fintype.card I * (Fintype.card I - 1) := by
  classical
  have hdiag : Fintype.card {p : I × I // p.1 = p.2} = Fintype.card I := by
    apply Fintype.card_congr
    exact {
      toFun := fun p => p.1.1
      invFun := fun i => ⟨(i, i), rfl⟩
      left_inv := by intro p; apply Subtype.ext; exact Prod.ext rfl p.2
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl (fun p : I × I => p.1 = p.2),
    Fintype.card_prod, hdiag, Nat.mul_sub_left_distrib, mul_one]

theorem permutation_point_sum (f : I → ℝ) (x : I) :
    (Fintype.card I : ℝ) * (∑ σ : Equiv.Perm I, f (σ x)) =
      (Fintype.card (Equiv.Perm I) : ℝ) * ∑ i : I, f i := by
  exact transitive_orbit_sum f permutation_point_transitive x

theorem permutation_pair_sum (f : I → I → ℝ) (a b : I) (hab : a ≠ b) :
    ((Fintype.card I * (Fintype.card I - 1) : ℕ) : ℝ) *
        (∑ σ : Equiv.Perm I, f (σ a) (σ b)) =
      (Fintype.card (Equiv.Perm I) : ℝ) *
        ∑ p : DistinctPair I, f p.1.1 p.1.2 := by
  have h := transitive_orbit_sum (Γ := Equiv.Perm I)
    (fun p : DistinctPair I => f p.1.1 p.1.2)
    permutation_pair_transitive (⟨(a,b),hab⟩ : DistinctPair I)
  change (Fintype.card (DistinctPair I) : ℝ) * (∑ σ : Equiv.Perm I, f (σ a) (σ b)) =
    (Fintype.card (Equiv.Perm I) : ℝ) * ∑ p : DistinctPair I, f p.1.1 p.1.2 at h
  simpa only [card_distinctPair] using h

/-- Cost of the actual endpoint-fixed sequence indexed by a permutation.
There are m+1 middle ports, and m=0 is exactly the d=4 unique-middle case. -/
def permutationCost (m : ℕ) (e : Fin (m + 1) ≃ I)
    (wr wt : I → ℝ) (wi : I → I → ℝ) (σ : Equiv.Perm I) : ℝ :=
  wr (σ (e 0)) + wt (σ (e (Fin.last m))) +
    ∑ j : Fin m, wi (σ (e j.castSucc)) (σ (e j.succ))

theorem permutation_pair_sum_eq (f : I → I → ℝ)
    (a b c d : I) (hab : a ≠ b) (hcd : c ≠ d) :
    (∑ σ : Equiv.Perm I, f (σ a) (σ b)) =
      ∑ σ : Equiv.Perm I, f (σ c) (σ d) := by
  obtain ⟨τ, h₁, h₂⟩ := permutation_two_points a b c d hab hcd
  apply Fintype.sum_equiv (Equiv.mulRight τ⁻¹)
  intro σ
  change f (σ a) (σ b) = f ((σ * τ⁻¹) c) ((σ * τ⁻¹) d)
  rw [← h₁, ← h₂]
  simp [Equiv.Perm.mul_apply]

/-- Exact internal-edge average; m=0 is handled without choosing two middle ports. -/
theorem internal_permutation_sum (m : ℕ) (e : Fin (m + 1) ≃ I)
    (wi : I → I → ℝ) :
    ((m + 1 : ℕ) : ℝ) *
        (∑ σ : Equiv.Perm I, ∑ j : Fin m,
          wi (σ (e j.castSucc)) (σ (e j.succ))) =
      (Fintype.card (Equiv.Perm I) : ℝ) *
        ∑ p : DistinctPair I, wi p.1.1 p.1.2 := by
  have hcard : Fintype.card I = m + 1 := by
    simpa using Fintype.card_congr e.symm
  by_cases hm : m = 0
  · subst m
    let : IsEmpty (DistinctPair I) := ⟨fun p => p.2 (e.symm.injective (by
      apply Fin.ext
      have h₁ := (e.symm p.1.1).isLt
      have h₂ := (e.symm p.1.2).isLt
      omega))⟩
    simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let a := e ⟨0, by omega⟩
    let b := e ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val (e.injective h)
      change (0 : ℕ) = 1 at hv
      omega
    have hsame (j : Fin m) :
        (∑ σ : Equiv.Perm I, wi (σ (e j.castSucc)) (σ (e j.succ))) =
          ∑ σ : Equiv.Perm I, wi (σ a) (σ b) := by
      apply permutation_pair_sum_eq wi _ _ a b _ hab
      intro h
      have hv := congrArg Fin.val (e.injective h)
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have hsum : (∑ σ : Equiv.Perm I, ∑ j : Fin m,
        wi (σ (e j.castSucc)) (σ (e j.succ))) =
        (m : ℝ) * ∑ σ : Equiv.Perm I, wi (σ a) (σ b) := by
      rw [Finset.sum_comm]
      simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp := permutation_pair_sum wi a b hab
    simp only [hcard, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hp
    rw [hsum]
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using hp

/-- Exact mean of fixed-endpoint sequence weights, including the unique
middle port case m=0 (the original clique has d=4 vertices). -/
theorem permutationCost_sum (m : ℕ) (e : Fin (m + 1) ≃ I)
    (wr wt : I → ℝ) (wi : I → I → ℝ) :
    ((m + 1 : ℕ) : ℝ) * (∑ σ : Equiv.Perm I, permutationCost m e wr wt wi σ) =
      (Fintype.card (Equiv.Perm I) : ℝ) *
        ((∑ i : I, wr i) + (∑ i : I, wt i) + ∑ p : DistinctPair I, wi p.1.1 p.1.2) := by
  have hcard : Fintype.card I = m + 1 := by simpa using Fintype.card_congr e.symm
  have hr := permutation_point_sum wr (e 0)
  have ht := permutation_point_sum wt (e (Fin.last m))
  rw [hcard] at hr ht
  have hi := internal_permutation_sum m e wi
  simp only [permutationCost, Finset.sum_add_distrib]
  rw [mul_add, mul_add, hr, ht, hi]
  ring

end Permutations
end GillibertFairTraversal.PermutationEndpointAverage

#print axioms GillibertFairTraversal.PermutationEndpointAverage.permutationCost_sum
#print axioms GillibertFairTraversal.PermutationEndpointAverage.internal_permutation_sum
