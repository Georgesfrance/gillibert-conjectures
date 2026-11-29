import FairWeightedNecessity
import UniformHamiltonianCriterion

namespace GillibertFairTraversal
open SimpleGraph

/- Draft: calibrate the existential weighted target, then expose the
exact uniform criterion and its separating-weight obstruction. -/
theorem graphWalkWeight_const
    {V : Type*} {G : SimpleGraph V} (t : ℝ)
    {a b : V} (p : G.Walk a b) :
    graphWalkWeight (fun _ => t) p=(p.length : ℝ)*t := by
  simp [graphWalkWeight,Walk.length_edges,nsmul_eq_mul]

theorem weighted_target_calibration
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ)
    (hw : ∀ w : Sym2 V → ℝ,∃ a b : V,∃ p : G.Walk a b,
      p.IsHamiltonian ∧ c*(∑ e : G.edgeSet,w e.val)≤graphWalkWeight w p) :
    c*(Fintype.card G.edgeSet : ℝ)=((Fintype.card V-1 : ℕ) : ℝ) := by
  obtain ⟨a,b,p,hp,hpos⟩ := hw (fun _ => 1)
  obtain ⟨x,y,q,hq,hneg⟩ := hw (fun _ => -1)
  rw [graphWalkWeight_const,hp.length_eq] at hpos
  rw [graphWalkWeight_const,hq.length_eq] at hneg
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hpos hneg
  nlinarith

theorem fair_iff_uniform_weighted_hamiltonian_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hN : 2≤Fintype.card V)
    (hE : 0 < Fintype.card G.edgeSet) :
    Fair G ↔ ∀ w : Sym2 V → ℝ,∃ a b : V,∃ p : G.Walk a b,
      p.IsHamiltonian ∧
      (((Fintype.card V-1 : ℕ) : ℝ)*(∑ e : G.edgeSet,w e.val))/
        (Fintype.card G.edgeSet : ℝ)≤graphWalkWeight w p := by
  constructor
  · intro hfair
    obtain ⟨c,hc,hw⟩ := positive_weighted_target_of_fair G hfair
    have hcal := weighted_target_calibration G (c : ℝ) hw
    have hEr : (0 : ℝ)<Fintype.card G.edgeSet := by exact_mod_cast hE
    have heq : (c : ℝ)=((Fintype.card V-1 : ℕ) : ℝ)/
        (Fintype.card G.edgeSet : ℝ) :=
      (eq_div_iff (ne_of_gt hEr)).mpr hcal
    intro w
    obtain ⟨a,b,p,hp,hbound⟩ := hw w
    refine ⟨a,b,p,hp,?_⟩
    rw [heq] at hbound
    convert hbound using 1
    ring
  · exact fair_of_uniform_weighted_hamiltonian_bound G hN hE

theorem not_fair_of_strict_weighted_separator
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hN : 2≤Fintype.card V)
    (hE : 0 < Fintype.card G.edgeSet) (w : Sym2 V → ℝ) (B : ℝ)
    (hupper : ∀ (a b : V) (p : G.Walk a b),p.IsHamiltonian → graphWalkWeight w p≤B)
    (hgap : B<(((Fintype.card V-1 : ℕ) : ℝ)*(∑ e : G.edgeSet,w e.val))/
      (Fintype.card G.edgeSet : ℝ)) : ¬Fair G := by
  intro hf
  obtain ⟨a,b,p,hp,hbound⟩ :=
    (fair_iff_uniform_weighted_hamiltonian_bound G hN hE).mp hf w
  exact (not_le_of_gt hgap) (hbound.trans (hupper a b p hp))

#print axioms graphWalkWeight_const
#print axioms weighted_target_calibration
#print axioms fair_iff_uniform_weighted_hamiltonian_bound
#print axioms not_fair_of_strict_weighted_separator
end GillibertFairTraversal
