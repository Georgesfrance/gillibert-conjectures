import FairDihedralSixActualPaths

/-! SOURCE ONLY, NOT VERIFIED. Final graph hypotheses concern only its
parameters. All six walks, their profiles and weights are constructed. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph

theorem fair_dihedral_two_cycle (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (hAB : IsUnit (B-A)) :
    letI : NeZero m := ⟨by omega⟩
    Fair (graph m A B) := by
  classical
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨D,o₀,o₁,i₀,i₁,hD,hL,ht,ho₀,ho₁,hi₀,hi₁,ho,hi,e₀,e₁,e₂,e₃⟩ :=
    exists_actual_six_weights m hm A B hAB
  let Q := sixActualPath m hm A B hAB
  let w := sixSeedWeight m D o₀ o₁ i₀ i₁
  have hcolor₀ : matrixColor (0 : Fin 2)=false := by decide
  have hcolor₁ : matrixColor (1 : Fin 2)=true := by decide
  have hop₀ (b : Bool) :
      ((walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b false).2.2) ∩
        rimClass m A B b true).card=0 := by
    simpa only [Bool.not_false] using actualHighWalk_opposite_count m hm A B hAB b false
  have hop₁ (b : Bool) :
      ((walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b true).2.2) ∩
        rimClass m A B b false).card=0 := by
    simpa only [Bool.not_true] using actualHighWalk_opposite_count m hm A B hAB b true
  have hprofiles : ∀ c : ClassIndex,
      (∑ j,w j*((walkSeedEdges (graph m A B) (Q j).2.2)∩edgeClass m A B c).card)=
        classTarget m D*(edgeClass m A B c).card := by
    intro c
    cases c with
    | none =>
      have hsum : o₀+o₁+i₀+i₁=4*D*highWeightScale m := by
        calc
          _ = (o₀+o₁)+(i₀+i₁) := by ring
          _ = 2*D*highWeightScale m+2*D*highWeightScale m := by rw [ho,hi]
          _ = _ := by ring
      have hscalar := (six_scalar_balances m D hm).2
      simp only [Q,w,sixActualPath,sixSeedWeight,Fintype.sum_sum_type,
        Fintype.sum_prod_type,Fintype.sum_bool,edgeClass,
        lowWalk_spoke_seed_count,actualHighWalk_spoke_count,spokes_card]
      calc
        _ = 2*m*(o₀+o₁+i₀+i₁)+2*lowWeight m D := by ring
        _ = 2*m*(4*D*highWeightScale m)+2*lowWeight m D := by rw [hsum]
        _ = highWeightScale m*(2*m*(4*D))+2*lowWeight m D := by ring
        _ = 2*m*classTarget m D := hscalar
        _ = _ := by ring
    | some z =>
      rcases z with ⟨b,c⟩
      have hcombine {u v R : ℕ} (hpair : u+v=2*m-1)
          (he : R+lowWeight m D*(2*m-1)=m*classTarget m D) :
          R+lowWeight m D*u+lowWeight m D*v=m*classTarget m D := by
        calc
          _ = R+lowWeight m D*(u+v) := by ring
          _ = R+lowWeight m D*(2*m-1) := by rw [hpair]
          _ = _ := he
      cases b <;> cases c <;>
        simp only [Q,w,sixActualPath,sixSeedWeight,Fintype.sum_sum_type,
          Fintype.sum_prod_type,Fintype.sum_bool,edgeClass,rimClass_card,
          actualHighWalk_selected_count,hop₀,hop₁]
      · convert hcombine (lowWalk_rim_count_pair m hm A B hAB false false) e₀ using 1
        all_goals
          try simp only [highMatrixY,hcolor₀,hcolor₁,hop₀,hop₁]
          try ring_nf
          try simp only [hcolor₀,hcolor₁,hop₀,hop₁]
          try rfl
      · convert hcombine (lowWalk_rim_count_pair m hm A B hAB false true) e₁ using 1
        all_goals
          try simp only [highMatrixY,hcolor₀,hcolor₁,hop₀,hop₁]
          try ring_nf
          try simp only [hcolor₀,hcolor₁,hop₀,hop₁]
          try rfl
      · convert hcombine (lowWalk_rim_count_pair m hm A B hAB true false) e₂ using 1
        all_goals
          try simp only [highMatrixX,hcolor₀,hcolor₁,hop₀,hop₁]
          try ring_nf
          try simp only [hcolor₀,hcolor₁,hop₀,hop₁]
          try rfl
      · convert hcombine (lowWalk_rim_count_pair m hm A B hAB true true) e₃ using 1
        all_goals
          try simp only [highMatrixX,hcolor₀,hcolor₁,hop₀,hop₁]
          try ring_nf
          try simp only [hcolor₀,hcolor₁,hop₀,hop₁]
          try rfl
  apply fair_of_weighted_orbit_class_paths (graph m A B) (leftTranslationHom m A B)
    (edgeClass m A B) (fun j => (Q j).1) (fun j => (Q j).2.1)
    (fun j => (Q j).2.2) (sixActualPath_isHamiltonian m hm A B hAB)
    w (classTarget m D) ht
  · exact ⟨Sum.inl false,hL⟩
  · exact edgeClass_exists m A B
  · intro c g e
    exact edgeClass_stable m A B g c e
  · intro c x hx y hy
    exact edgeClass_transitive m A B c x y hx hy
  · exact hprofiles

#print axioms fair_dihedral_two_cycle
end GillibertFairTraversal.DihedralTwoCycle
