import TwoOrbitFairness
import FiniteFairFamily
import AutEdgeAction

namespace GillibertFairTraversal
open SimpleGraph

/-- Exact Fair conclusion from two genuine Hamiltonian paths and a balanced
average under a finite automorphism group with two invariant edge classes. -/
theorem fair_of_balanced_two_orbit_paths
    {W Γ : Type} [Fintype W] [DecidableEq W] [Group Γ] [Fintype Γ]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (ρ : Γ →* (G ≃g G)) (F : Finset G.edgeSet)
    {a₀ b₀ a₁ b₁ : W} (p₀ : G.Walk a₀ b₀) (p₁ : G.Walk a₁ b₁)
    (hp₀ : p₀.IsHamiltonian) (hp₁ : p₁.IsHamiltonian) (w : ℕ)
    (hF : F.Nonempty) (hC : Fᶜ.Nonempty) (hS : (walkSeedEdges G p₀).Nonempty)
    (hstable : ∀ (g : Γ) e, (ρ g).mapEdgeSet e ∈ F ↔ e ∈ F)
    (htransF : ∀ x ∈ F, ∀ y ∈ F, ∃ g : Γ, (ρ g).mapEdgeSet x = y)
    (htransC : ∀ x ∈ Fᶜ, ∀ y ∈ Fᶜ, ∃ g : Γ, (ρ g).mapEdgeSet x = y)
    (hbalance : Fᶜ.card * (((walkSeedEdges G p₀) ∩ F).card +
        w * ((walkSeedEdges G p₁) ∩ F).card) =
      F.card * (((walkSeedEdges G p₀) ∩ Fᶜ).card +
        w * ((walkSeedEdges G p₁) ∩ Fᶜ).card)) :
    Fair G := by
  classical
  let _ := autEdgeAction G ρ
  obtain ⟨k,hk,hcov⟩ := balanced_two_orbit_coverage F
    (walkSeedEdges G p₀) (walkSeedEdges G p₁) w hF hC hS hstable htransF htransC hbalance
  apply fair_of_two_weighted_families G
    (fun g => ρ g a₀) (fun g => ρ g b₀)
    (fun g => ρ g a₁) (fun g => ρ g b₁)
    (fun g => p₀.map (ρ g).toHom) (fun g => p₁.map (ρ g).toHom)
    (mapped_walk_isHamiltonian G ρ p₀ hp₀) (mapped_walk_isHamiltonian G ρ p₁ hp₁) w k hk
  intro e he
  let edge : G.edgeSet := ⟨e,he⟩
  have coverage {a b : W} (p : G.Walk a b) :
      (Finset.univ.filter fun g : Γ => e ∈ (p.map (ρ g).toHom).edges).card =
      averagedCoverage (Γ := Γ) (walkSeedEdges G p) edge := by
    unfold averagedCoverage
    congr 1
    apply Finset.filter_congr
    intro g _
    exact mem_mapped_walk_edges_iff G ρ p g edge
  rw [coverage p₀, coverage p₁]
  exact hcov edge

#print axioms fair_of_balanced_two_orbit_paths
end GillibertFairTraversal
