import FiniteNaturalWeightedCriterion
import RationalHamiltonianIncidence

namespace GillibertFairTraversal
open SimpleGraph HamiltonianIncidence

/- Draft graph-level adapter. Only natural edge weights and ACTUAL HPs
are supplied; finite incidence vectors and their equal mass are derived. -/
theorem fair_of_natural_weighted_hamiltonian_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hN : 2≤Fintype.card V) (hE : 0 < Fintype.card G.edgeSet)
    (hnat : ∀ z : Sym2 V → ℕ,∃ a b : V,∃ p : G.Walk a b,p.IsHamiltonian ∧
      (((Fintype.card V-1 : ℕ) : ℝ)*(∑ e : G.edgeSet,(z e.val : ℝ)))/
        (Fintype.card G.edgeSet : ℝ)≤graphWalkWeight (fun e => (z e : ℝ)) p) :
    Fair G := by
  classical
  let J := Index G
  let : Fintype J := by dsimp [J,Index]; infer_instance
  let c : ℚ := ((Fintype.card V-1 : ℕ) : ℚ)/(Fintype.card G.edgeSet : ℚ)
  have hEq : (0 : ℚ)<Fintype.card G.edgeSet := by exact_mod_cast hE
  have hc : 0 < c := div_pos (by exact_mod_cast (show 0 < Fintype.card V-1 by omega)) hEq
  have hcast : (c : ℝ)=((Fintype.card V-1 : ℕ) : ℝ)/(Fintype.card G.edgeSet : ℝ) := by
    simp only [c,Rat.cast_div,Rat.cast_natCast]
  let x := uniformVector G c
  let y : J → Sym2 V → ℚ := incidence G
  have hmass (j : J) : (∑ e,y j e)=∑ e,x e := by
    change (∑ e,incidence G j e)=∑ e,uniformVector G c e
    rw [incidence_mass,uniform_mass]
    dsimp only [c]
    field_simp [ne_of_gt hEq]
  have hnat' : ∀ z : Sym2 V → ℕ,∃ j : J,
      (∑ e,(z e : ℚ)*x e)≤∑ e,(z e : ℚ)*y j e := by
    intro z
    obtain ⟨a,b,p,hp,hbound⟩ := hnat z
    let j : J := ⟨a,b,⟨⟨p,hp.isPath⟩,hp⟩⟩
    refine ⟨j,?_⟩
    have hzReal : (∑ e : Sym2 V,(z e : ℝ)*(uniformVector G c e : ℝ))≤
        ∑ e : Sym2 V,(z e : ℝ)*(incidence G j e : ℝ) := by
      rw [weighted_uniform,weighted_incidence]
      change (c : ℝ)*(∑ e : G.edgeSet,(z e.val : ℝ))≤
        graphWalkWeight (fun e => (z e : ℝ)) p
      rw [hcast]
      convert hbound using 1
      ring
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast] using hzReal
  have hreal := real_weighted_witnesses_of_natural_weighted_witnesses x y hmass hnat'
  apply fair_of_forall_weighted_hamiltonian_witnesses G c hc
  intro w
  obtain ⟨j,hj⟩ := hreal w
  change (∑ e,w e*(uniformVector G c e : ℝ))≤
    ∑ e,w e*(incidence G j e : ℝ) at hj
  rw [weighted_uniform,weighted_incidence] at hj
  exact ⟨j.1,j.2.1,walk G j,hamiltonian G j,hj⟩

theorem fair_iff_natural_weighted_hamiltonian_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hN : 2≤Fintype.card V) (hE : 0 < Fintype.card G.edgeSet) :
    Fair G ↔ ∀ z : Sym2 V → ℕ,∃ a b : V,∃ p : G.Walk a b,p.IsHamiltonian ∧
      (((Fintype.card V-1 : ℕ) : ℝ)*(∑ e : G.edgeSet,(z e.val : ℝ)))/
        (Fintype.card G.edgeSet : ℝ)≤graphWalkWeight (fun e => (z e : ℝ)) p := by
  constructor
  · intro hf z
    exact (fair_iff_uniform_weighted_hamiltonian_bound G hN hE).mp hf (fun e => (z e : ℝ))
  · exact fair_of_natural_weighted_hamiltonian_bound G hN hE

#print axioms fair_of_natural_weighted_hamiltonian_bound
#print axioms fair_iff_natural_weighted_hamiltonian_bound
end GillibertFairTraversal
