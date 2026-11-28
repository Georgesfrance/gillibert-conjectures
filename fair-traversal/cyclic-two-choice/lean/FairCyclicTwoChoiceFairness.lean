import FairCyclicTwoChoiceLowFiniteFamily
import FairCyclicTwoChoiceHighBalancedFamily
import FairCyclicTwoChoiceNaturalBalancing
import FairCyclicTwoChoiceEqualProfileFairness

/-! SOURCE ONLY. Combine actual LOW and balanced HIGH families. The final
theorem assumes only the explicit graph parameters and unit differences. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open scoped BigOperators
open NaturalBalancing

theorem scaled_weight_sum {J : Type} [Fintype J] (w f : J → ℕ) (K : ℕ) :
    (∑ j,(K*w j)*f j)=K*(∑ j,w j*f j) := by
  simp_rw [mul_assoc]
  rw [Finset.mul_sum]

theorem fair_cyclic_two_choice (c mu : ℕ) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (hunits : ∀v,IsUnit (beta v-alpha v)) :
    letI : NeZero c := ⟨by omega⟩
    letI : NeZero mu := ⟨by omega⟩
    Fair (graph c mu alpha beta) := by
  classical
  letI : NeZero c := ⟨by omega⟩
  letI : NeZero mu := ⟨by omega⟩
  obtain ⟨aL,bL,PL,hPL,hLM,hLA,hLB⟩ :=
    exists_low_finite_family_profiles c mu hc hmu alpha beta hunits
  obtain ⟨I,hI,aH,bH,PH,wH,D,hD,hPH,hW,hHM,hHE,hHT⟩ :=
    exists_high_balanced_finite_family c mu hc hmu alpha beta hunits
  letI : Fintype I := hI
  let r := c-1
  let q := mu-2
  have hc' : c=r+1 := by dsimp [r]; omega
  have hmu' : mu=q+2 := by dsimp [q]; omega
  have hcm : c*mu=matchingCount r q := by rw [hc',hmu']; rfl
  have hR : c*mu-1=highRimTotal r q := by
    rw [hcm,matchingCount_eq_highRimTotal_add_one]
    omega
  have hLR : c*(2*mu-1)=(r+1)*(2*q+3) := by
    rw [hc',hmu']
    congr 1
  let H (v : ZMod c) := ∑ i : I,wH i*
    (walkSeedEdges (graph c mu alpha beta) (PH i) ∩ edgeClass c mu alpha beta (v,1)).card
  have hHv (v : ZMod c) : 2*H v=D*highRimTotal r q := by
    have he := hHE v
    have ht := hHT v
    rw [hR] at ht
    dsimp [H]
    omega
  let a : LowFamilyIndex c ⊕ I → Vertex c mu := Sum.elim aL aH
  let b : LowFamilyIndex c ⊕ I → Vertex c mu := Sum.elim bL bH
  let P : ∀ j,(graph c mu alpha beta).Walk (a j) (b j) :=
    fun j => match j with | .inl i => PL i | .inr i => PH i
  let w : LowFamilyIndex c ⊕ I → ℕ :=
    Sum.elim (fun _ => lowCoefficient r q*D) (fun i => 2*highCoefficient r q*wH i)
  apply fair_of_equal_class_profiles c mu hc hmu alpha beta hunits a b P
    (fun j => by cases j with | inl i => exact hPL i | inr i => exact hPH i)
    w (target r q D) (target_pos r q D hD)
  · refine ⟨Sum.inl (0,false),?_⟩
    exact Nat.mul_pos (coefficients_pos r q).1 hD
  · rintro ⟨v,k⟩
    fin_cases k
    · change (∑ j : LowFamilyIndex c ⊕ I,w j*
        (walkSeedEdges (graph c mu alpha beta) (P j) ∩ edgeClass c mu alpha beta (v,0)).card)=_
      rw [Fintype.sum_sum_type]
      change (∑ j : LowFamilyIndex c,lowCoefficient r q*D*
          (walkSeedEdges (graph c mu alpha beta) (PL j) ∩ edgeClass c mu alpha beta (v,0)).card)+
        (∑ i : I,2*highCoefficient r q*wH i*
          (walkSeedEdges (graph c mu alpha beta) (PH i) ∩ edgeClass c mu alpha beta (v,0)).card)=_
      rw [← Finset.mul_sum,scaled_weight_sum,hLM,hHM]
      have hh : D*c*mu=D*matchingCount r q := by rw [mul_assoc,hcm]
      rw [hh]
      simpa only [r,mul_assoc] using weighted_matching_profile r q D
    · rw [Fintype.sum_sum_type]
      change (∑ j : LowFamilyIndex c,lowCoefficient r q*D*
          (walkSeedEdges (graph c mu alpha beta) (PL j) ∩ edgeClass c mu alpha beta (v,1)).card)+
        (∑ i : I,2*highCoefficient r q*wH i*
          (walkSeedEdges (graph c mu alpha beta) (PH i) ∩ edgeClass c mu alpha beta (v,1)).card)=_
      rw [← Finset.mul_sum,scaled_weight_sum,hLA,hLR]
      change lowCoefficient r q*D*((r+1)*(2*q+3))+
        2*highCoefficient r q*H v=target r q D
      exact weighted_rim_profile r q D (H v) (hHv v)
    · rw [Fintype.sum_sum_type]
      change (∑ j : LowFamilyIndex c,lowCoefficient r q*D*
          (walkSeedEdges (graph c mu alpha beta) (PL j) ∩ edgeClass c mu alpha beta (v,2)).card)+
        (∑ i : I,2*highCoefficient r q*wH i*
          (walkSeedEdges (graph c mu alpha beta) (PH i) ∩ edgeClass c mu alpha beta (v,2)).card)=_
      rw [← Finset.mul_sum,scaled_weight_sum,hLB,hLR,← hHE v]
      change lowCoefficient r q*D*((r+1)*(2*q+3))+
        2*highCoefficient r q*H v=target r q D
      exact weighted_rim_profile r q D (H v) (hHv v)

#print axioms fair_cyclic_two_choice
end GillibertFairTraversal.CyclicTwoChoice
