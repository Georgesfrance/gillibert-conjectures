import TwoOrbitFairness
import AutEdgeAction
import NaturalWeightedHamiltonianFamily

namespace GillibertFairTraversal
open SimpleGraph

theorem weighted_orbit_class_coverage
    {Γ E I C : Type*} [Group Γ] [Fintype Γ] [Fintype E] [Fintype I]
    [DecidableEq Γ] [DecidableEq E] [MulAction Γ E]
    (F : C → Finset E) (S : I → Finset E) (w : I → ℕ) (t : ℕ)
    (hcover : ∀ e,∃ c,e ∈ F c)
    (hstable : ∀ c (g : Γ) e,g • e ∈ F c ↔ e ∈ F c)
    (htrans : ∀ c,∀ x ∈ F c,∀ y ∈ F c,∃ g : Γ,g • x=y)
    (hprofiles : ∀ c,(∑ i,w i*(S i∩F c).card)=t*(F c).card) :
    ∀ e, (∑ i,w i*averagedCoverage (Γ := Γ) (S i) e)=Fintype.card Γ*t := by
  classical
  intro e
  obtain ⟨c,he⟩ := hcover e
  have hc : 0<(F c).card := Finset.card_pos.mpr ⟨e,he⟩
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    (F c).card*(∑ i,w i*averagedCoverage (Γ := Γ) (S i) e)=
        ∑ i,w i*((F c).card*averagedCoverage (Γ := Γ) (S i) e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i,w i*(Fintype.card Γ*(S i∩F c).card) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [orbit_coverage_equation (F c) (S i) (hstable c) (htrans c) e he]
    _ = Fintype.card Γ*(∑ i,w i*(S i∩F c).card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (F c).card*(Fintype.card Γ*t) := by rw [hprofiles]; ring

/-- Any finite number of actual Hamiltonian seeds and genuine orbit
classes can be assembled once their integer class profiles balance. -/
theorem fair_of_weighted_orbit_class_paths
    {V Γ I C : Type} [Fintype V] [DecidableEq V]
    [Group Γ] [Fintype Γ] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Γ →* (G ≃g G)) (F : C → Finset G.edgeSet)
    (a b : I → V) (P : ∀ i,G.Walk (a i) (b i))
    (hP : ∀ i,(P i).IsHamiltonian) (w : I → ℕ) (t : ℕ) (ht : 0<t)
    (hw : ∃ i,0<w i)
    (hcover : ∀ e,∃ c,e ∈ F c)
    (hstable : ∀ c (g : Γ) e,(ρ g).mapEdgeSet e ∈ F c ↔ e ∈ F c)
    (htrans : ∀ c,∀ x ∈ F c,∀ y ∈ F c,∃ g : Γ,(ρ g).mapEdgeSet x=y)
    (hprofiles : ∀ c,(∑ i,w i*((walkSeedEdges G (P i))∩F c).card)=t*(F c).card) :
    Fair G := by
  classical
  letI := autEdgeAction G ρ
  have hcov := weighted_orbit_class_coverage F (fun i => walkSeedEdges G (P i))
    w t hcover hstable htrans hprofiles
  let A : I×Γ → V := fun j => ρ j.2 (a j.1)
  let B : I×Γ → V := fun j => ρ j.2 (b j.1)
  let Q : ∀ j : I×Γ,G.Walk (A j) (B j) := fun j => (P j.1).map (ρ j.2).toHom
  have hQ : ∀ j,(Q j).IsHamiltonian := by
    intro j
    exact (hP j.1).map (ρ j.2).toHom (ρ j.2).bijective
  have hw' : ∃ j : I×Γ,0<w j.1 := by
    obtain ⟨i,hi⟩ := hw
    exact ⟨(i,1),hi⟩
  apply fair_of_natural_weighted_hamiltonian_family G A B Q hQ
    (fun j => w j.1) hw' (Fintype.card Γ*t)
    (Nat.mul_pos Fintype.card_pos ht)
  intro e he
  let edge : G.edgeSet := ⟨e,he⟩
  calc
    (∑ j : I×Γ,if e ∈ (Q j).edges then w j.1 else 0)=
        ∑ i,w i*averagedCoverage (Γ := Γ) (walkSeedEdges G (P i)) edge := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      unfold averagedCoverage
      rw [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      change (if e ∈ ((P i).map (ρ g).toHom).edges then w i else 0)=_
      have hm : (e ∈ ((P i).map (ρ g).toHom).edges) ↔
          g⁻¹ • edge ∈ walkSeedEdges G (P i) :=
        mem_mapped_walk_edges_iff G ρ (P i) g edge
      by_cases h : e ∈ ((P i).map (ρ g).toHom).edges
      · simp only [if_pos h,if_pos (hm.mp h),mul_one]
      · simp only [if_neg h,if_neg (fun hh => h (hm.mpr hh)),mul_zero]
    _ = _ := hcov edge

#print axioms weighted_orbit_class_coverage
#print axioms fair_of_weighted_orbit_class_paths
end GillibertFairTraversal
