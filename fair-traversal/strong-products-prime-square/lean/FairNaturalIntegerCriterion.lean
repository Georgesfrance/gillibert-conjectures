import FairNaturalWeightedCriterion

namespace GillibertFairTraversal
open SimpleGraph

def graphWalkNaturalWeight {V : Type*} {G : SimpleGraph V}
    (z : Sym2 V → ℕ) {a b : V} (p : G.Walk a b) : ℕ := (p.edges.map z).sum

theorem graphWalkNaturalWeight_cast {V : Type*} {G : SimpleGraph V}
    (z : Sym2 V → ℕ) {a b : V} (p : G.Walk a b) :
    (graphWalkNaturalWeight z p : ℝ)=graphWalkWeight (fun e => (z e : ℝ)) p := by
  simp [graphWalkNaturalWeight,graphWalkWeight,List.map_map,Function.comp_def]

theorem natural_uniform_bound_iff_cross_multiplied
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : 0 < Fintype.card G.edgeSet)
    (z : Sym2 V → ℕ) {a b : V} (p : G.Walk a b) :
    ((((Fintype.card V-1 : ℕ) : ℝ)*(∑ e : G.edgeSet,(z e.val : ℝ)))/
      (Fintype.card G.edgeSet : ℝ)≤graphWalkWeight (fun e => (z e : ℝ)) p) ↔
    (Fintype.card V-1)*(∑ e : G.edgeSet,z e.val)≤
      Fintype.card G.edgeSet*graphWalkNaturalWeight z p := by
  have hEr : (0 : ℝ)<Fintype.card G.edgeSet := by exact_mod_cast hE
  rw [← graphWalkNaturalWeight_cast,div_le_iff₀ hEr]
  rw [mul_comm (graphWalkNaturalWeight z p : ℝ) (Fintype.card G.edgeSet : ℝ)]
  norm_cast

theorem fair_iff_natural_cross_multiplied_hamiltonian_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hN : 2≤Fintype.card V) (hE : 0 < Fintype.card G.edgeSet) :
    Fair G ↔ ∀ z : Sym2 V → ℕ,∃ a b : V,∃ p : G.Walk a b,p.IsHamiltonian ∧
      (Fintype.card V-1)*(∑ e : G.edgeSet,z e.val)≤
        Fintype.card G.edgeSet*graphWalkNaturalWeight z p := by
  rw [fair_iff_natural_weighted_hamiltonian_bound G hN hE]
  constructor
  · intro h z
    obtain ⟨a,b,p,hp,hbound⟩ := h z
    exact ⟨a,b,p,hp,(natural_uniform_bound_iff_cross_multiplied G hE z p).mp hbound⟩
  · intro h z
    obtain ⟨a,b,p,hp,hbound⟩ := h z
    exact ⟨a,b,p,hp,(natural_uniform_bound_iff_cross_multiplied G hE z p).mpr hbound⟩

theorem not_fair_iff_natural_strict_separator
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hN : 2≤Fintype.card V) (hE : 0 < Fintype.card G.edgeSet) :
    ¬Fair G ↔ ∃ z : Sym2 V → ℕ,∀ (a b : V) (p : G.Walk a b),p.IsHamiltonian →
      Fintype.card G.edgeSet*graphWalkNaturalWeight z p <
        (Fintype.card V-1)*(∑ e : G.edgeSet,z e.val) := by
  classical
  rw [fair_iff_natural_cross_multiplied_hamiltonian_bound G hN hE]
  push Not
  rfl

#print axioms graphWalkNaturalWeight_cast
#print axioms natural_uniform_bound_iff_cross_multiplied
#print axioms fair_iff_natural_cross_multiplied_hamiltonian_bound
#print axioms not_fair_iff_natural_strict_separator
end GillibertFairTraversal
