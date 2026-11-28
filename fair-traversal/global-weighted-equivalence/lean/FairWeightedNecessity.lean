import HamiltonianWeightedCriterion

namespace GillibertFairTraversal
open SimpleGraph

/- Draft converse to the global weighted criterion, for arbitrary finite
graphs. No vertex-transitivity or traceability premise is added. -/
theorem fair_family_weight_sum
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r k : ℕ) (a b : Fin r → V)
    (P : ∀ i,G.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (hcover : ∀ e∈G.edgeSet,(Finset.univ.filter fun i => e∈(P i).edges).card=k)
    (w : Sym2 V → ℝ) :
    (∑ i : Fin r,graphWalkWeight w (P i))=(k : ℝ)*(∑ e : G.edgeSet,w e.val) := by
  classical
  calc
    _ = ∑ i : Fin r,∑ e : Sym2 V,if e∈(P i).edges then w e else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact graphWalkWeight_eq_sum_indicator w (P i) (hP i).isPath
    _ = ∑ e : Sym2 V,∑ i : Fin r,if e∈(P i).edges then w e else 0 :=
      Finset.sum_comm
    _ = ∑ e : Sym2 V,if e∈G.edgeSet then (k : ℝ)*w e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e∈G.edgeSet
      · rw [if_pos he,← Finset.sum_filter]
        rw [Finset.sum_const,hcover e he]
        simp only [nsmul_eq_mul]
      · have hn (i : Fin r) : e∉(P i).edges := by
          intro hi
          exact he ((P i).edges_subset_edgeSet hi)
        simp [he,hn]
    _ = ∑ e : G.edgeSet,(k : ℝ)*w e.val := sum_edgeSet_indicator G _
    _ = (k : ℝ)*(∑ e : G.edgeSet,w e.val) := (Finset.mul_sum _ _ _).symm

theorem positive_weighted_target_of_fair
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfair : Fair G) :
    ∃ c : ℚ,0 < c ∧ ∀ w : Sym2 V → ℝ,∃ a b : V,∃ p : G.Walk a b,
      p.IsHamiltonian ∧ (c : ℝ)*(∑ e : G.edgeSet,w e.val)≤graphWalkWeight w p := by
  classical
  obtain ⟨r,k,hr,hk,a,b,P,hP,hcover⟩ := hfair
  let c : ℚ := (k : ℚ)/(r : ℚ)
  have hkr : (0 : ℚ)<k := by exact_mod_cast hk
  have hrr : (0 : ℚ)<r := by exact_mod_cast hr
  refine ⟨c,div_pos hkr hrr,?_⟩
  intro w
  have hrreal : (0 : ℝ)<r := by exact_mod_cast hr
  have hcast : (c : ℝ)=(k : ℝ)/(r : ℝ) := by
    simp only [c,Rat.cast_div,Rat.cast_natCast]
  have hcr : (r : ℝ)*(c : ℝ)=(k : ℝ) := by
    rw [hcast]
    field_simp [ne_of_gt hrreal]
  have htotal := fair_family_weight_sum G r k a b P hP hcover w
  have hex : ∃ i : Fin r,(c : ℝ)*(∑ e : G.edgeSet,w e.val)≤graphWalkWeight w (P i) := by
    by_contra hn
    push Not at hn
    let i₀ : Fin r := ⟨0,hr⟩
    have hlt : (∑ i : Fin r,graphWalkWeight w (P i)) <
        ∑ _i : Fin r,(c : ℝ)*(∑ e : G.edgeSet,w e.val) :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hn i))
        ⟨i₀,Finset.mem_univ _,hn i₀⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
    rw [htotal,← mul_assoc,hcr] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨i,hi⟩ := hex
  exact ⟨a i,b i,P i,hP i,hi⟩

theorem fair_iff_positive_weighted_target
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fair G ↔ ∃ c : ℚ,0 < c ∧ ∀ w : Sym2 V → ℝ,∃ a b : V,∃ p : G.Walk a b,
      p.IsHamiltonian ∧ (c : ℝ)*(∑ e : G.edgeSet,w e.val)≤graphWalkWeight w p := by
  constructor
  · exact positive_weighted_target_of_fair G
  · rintro ⟨c,hc,hw⟩
    exact fair_of_forall_weighted_hamiltonian_witnesses G c hc hw

#print axioms fair_family_weight_sum
#print axioms positive_weighted_target_of_fair
#print axioms fair_iff_positive_weighted_target
end GillibertFairTraversal
