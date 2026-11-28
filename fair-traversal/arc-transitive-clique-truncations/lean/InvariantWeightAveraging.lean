import GraphWalkWeight
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! SOURCE ONLY until checked. Reduce arbitrary real edge weights to
automorphism-invariant weights while retaining an actual translated
Hamiltonian walk. This is a weighted reduction, not the Fair conjecture. -/

namespace GillibertFairTraversal
open SimpleGraph

noncomputable def averagedEdgeWeight {V Γ : Type*} [Group Γ] [Fintype Γ]
    {G : SimpleGraph V} (ρ : Γ →* (G ≃g G)) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  (∑ g : Γ, w (e.map (ρ g))) / (Fintype.card Γ : ℝ)

theorem averagedEdgeWeight_invariant {V Γ : Type*} [Group Γ] [Fintype Γ]
    {G : SimpleGraph V} (ρ : Γ →* (G ≃g G)) (w : Sym2 V → ℝ)
    (e : Sym2 V) (h : Γ) :
    averagedEdgeWeight ρ w (e.map (ρ h)) = averagedEdgeWeight ρ w e := by
  unfold averagedEdgeWeight
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight h)
  intro g
  induction e using Sym2.ind with
  | _ u v => simp [Sym2.map_mk, map_mul]

theorem graphWalkWeight_averaged {V Γ : Type*} [Group Γ] [Fintype Γ]
    {G : SimpleGraph V} (ρ : Γ →* (G ≃g G)) (w : Sym2 V → ℝ)
    {a b : V} (p : G.Walk a b) :
    graphWalkWeight (averagedEdgeWeight ρ w) p =
      (∑ g : Γ, graphWalkWeight w (p.map (ρ g).toHom)) / (Fintype.card Γ : ℝ) := by
  induction p with
  | nil => simp [graphWalkWeight]
  | cons hab p ih =>
    rw [graphWalkWeight_cons, ih]
    simp only [Walk.map_cons, graphWalkWeight_cons]
    rw [Finset.sum_add_distrib, add_div]
    simp only [averagedEdgeWeight, Sym2.map_mk]
    rfl

/-- An invariant-weight witness yields a genuine translate reaching the
same target for the ORIGINAL weights. No averaged/fractional path is used. -/
theorem exists_hamiltonian_translate_ge_of_averaged
    {V Γ : Type*} [DecidableEq V] [Group Γ] [Fintype Γ]
    {G : SimpleGraph V} (ρ : Γ →* (G ≃g G)) (w : Sym2 V → ℝ)
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) (T : ℝ)
    (hT : T ≤ graphWalkWeight (averagedEdgeWeight ρ w) p) :
    ∃ g : Γ, (p.map (ρ g).toHom).IsHamiltonian ∧
      T ≤ graphWalkWeight w (p.map (ρ g).toHom) := by
  classical
  have hc : 0 < (Fintype.card Γ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Γ)
  by_contra hnone
  have hlt (g : Γ) : graphWalkWeight w (p.map (ρ g).toHom) < T := by
    by_contra h
    exact hnone ⟨g,hp.map (ρ g).toHom (ρ g).bijective,le_of_not_gt h⟩
  have hs : (∑ g : Γ, graphWalkWeight w (p.map (ρ g).toHom)) <
      ∑ _g : Γ, T := by
    apply Finset.sum_lt_sum
    · intro g _; exact (hlt g).le
    · exact ⟨1,Finset.mem_univ _,hlt 1⟩
  have hs' : (∑ g : Γ, graphWalkWeight w (p.map (ρ g).toHom)) <
      T * (Fintype.card Γ : ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using hs
  have hbad : graphWalkWeight (averagedEdgeWeight ρ w) p < T := by
    rw [graphWalkWeight_averaged]
    exact (div_lt_iff₀ hc).mpr hs'
  exact (not_lt_of_ge hT) hbad

#print axioms averagedEdgeWeight_invariant
#print axioms graphWalkWeight_averaged
#print axioms exists_hamiltonian_translate_ge_of_averaged
end GillibertFairTraversal
