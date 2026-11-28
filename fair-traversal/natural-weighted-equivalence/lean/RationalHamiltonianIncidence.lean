import FairUniformWeightedEquivalence

namespace GillibertFairTraversal.HamiltonianIncidence
open SimpleGraph

/- Draft reusable finite incidence model of ACTUAL Hamiltonian paths. -/
abbrev Index {V : Type} [DecidableEq V] (G : SimpleGraph V) :=
  Σ a : V,Σ b : V,{p : G.Path a b // p.val.IsHamiltonian}

def walk {V : Type} [DecidableEq V] (G : SimpleGraph V) (j : Index G) : G.Walk j.1 j.2.1 :=
  j.2.2.val.val

theorem hamiltonian {V : Type} [DecidableEq V] (G : SimpleGraph V) (j : Index G) :
    (walk G j).IsHamiltonian := j.2.2.property

noncomputable def incidence {V : Type} [DecidableEq V] (G : SimpleGraph V) (j : Index G) :
    Sym2 V → ℚ := by
  classical
  exact fun e => if e∈(walk G j).edges then 1 else 0

theorem weighted_incidence
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (j : Index G) :
    (∑ e : Sym2 V,w e*(incidence G j e : ℝ))=graphWalkWeight w (walk G j) := by
  classical
  change (∑ e : Sym2 V,w e*((if e∈(walk G j).edges then 1 else 0 : ℚ) : ℝ))=_
  simp only [apply_ite,Rat.cast_one,Rat.cast_zero,mul_one,mul_zero]
  exact (graphWalkWeight_eq_sum_indicator w (walk G j) (hamiltonian G j).isPath).symm

theorem incidence_mass
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (j : Index G) :
    (∑ e : Sym2 V,incidence G j e)=((Fintype.card V-1 : ℕ) : ℚ) := by
  classical
  have hh := weighted_incidence G (fun _ => 1) j
  simp only [one_mul] at hh
  rw [graphWalkWeight_const,(hamiltonian G j).length_eq,mul_one] at hh
  have hc : ((∑ e : Sym2 V,incidence G j e : ℚ) : ℝ)=
      ((Fintype.card V-1 : ℕ) : ℝ) := by
    rw [Rat.cast_sum]
    exact hh
  exact_mod_cast hc

noncomputable def uniformVector
    {V : Type} (G : SimpleGraph V) (c : ℚ) : Sym2 V → ℚ := by
  classical
  exact fun e => if e∈G.edgeSet then c else 0

theorem uniform_mass
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℚ) :
    (∑ e : Sym2 V,uniformVector G c e)=(Fintype.card G.edgeSet : ℚ)*c := by
  classical
  calc
    _ = ∑ _e : G.edgeSet,c := by
      apply Finset.sum_congr_set G.edgeSet
      · intro e he
        simp [uniformVector,he]
      · intro e he
        simp [uniformVector,he]
    _ = _ := by simp

theorem weighted_uniform
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℚ) (w : Sym2 V → ℝ) :
    (∑ e : Sym2 V,w e*(uniformVector G c e : ℝ))=
      (c : ℝ)*(∑ e : G.edgeSet,w e.val) := by
  classical
  calc
    _ = (c : ℝ)*(∑ e : Sym2 V,if e∈G.edgeSet then w e else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e∈G.edgeSet <;> simp [uniformVector,he,mul_comm]
    _ = _ := by rw [sum_edgeSet_indicator]

#print axioms incidence_mass
#print axioms uniform_mass
#print axioms weighted_uniform
end GillibertFairTraversal.HamiltonianIncidence
