import TwoWeightedOrbitFairness
import AutEdgeAction
import FiniteFairDoubleWeightedAssembly

namespace GillibertFairTraversal
open SimpleGraph

/-- Two actual Hamiltonian seeds and a verified finite-action balance
produce the exact indexed Fair family with natural repetitions. -/
theorem fair_of_balanced_two_weighted_orbit_paths
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Γ →* (G ≃g G)) (F : Finset G.edgeSet)
    {a₀ b₀ a₁ b₁ : V} (p₀ : G.Walk a₀ b₀) (p₁ : G.Walk a₁ b₁)
    (hp₀ : p₀.IsHamiltonian) (hp₁ : p₁.IsHamiltonian) (c₀ c₁ : ℕ)
    (hc₀ : 0 < c₀) (hF : F.Nonempty) (hC : Fᶜ.Nonempty)
    (hS : (walkSeedEdges G p₀).Nonempty)
    (hstable : ∀ (g : Γ) e,(ρ g).mapEdgeSet e ∈ F ↔ e ∈ F)
    (htransF : ∀ x ∈ F,∀ y ∈ F,∃ g : Γ,(ρ g).mapEdgeSet x=y)
    (htransC : ∀ x ∈ Fᶜ,∀ y ∈ Fᶜ,∃ g : Γ,(ρ g).mapEdgeSet x=y)
    (hbalance : Fᶜ.card*(c₀*((walkSeedEdges G p₀)∩F).card+
        c₁*((walkSeedEdges G p₁)∩F).card)=
      F.card*(c₀*((walkSeedEdges G p₀)∩Fᶜ).card+
        c₁*((walkSeedEdges G p₁)∩Fᶜ).card)) : Fair G := by
  classical
  let _ := autEdgeAction G ρ
  obtain ⟨k,hk,hcov⟩ := balanced_two_weighted_orbit_coverage F
    (walkSeedEdges G p₀) (walkSeedEdges G p₁) c₀ c₁ hc₀ hF hC hS
    hstable htransF htransC hbalance
  apply fair_of_two_positive_weighted_families G
    (fun g => ρ g a₀) (fun g => ρ g b₀)
    (fun g => ρ g a₁) (fun g => ρ g b₁)
    (fun g => p₀.map (ρ g).toHom) (fun g => p₁.map (ρ g).toHom)
    (mapped_walk_isHamiltonian G ρ p₀ hp₀)
    (mapped_walk_isHamiltonian G ρ p₁ hp₁) c₀ c₁ k hc₀ hk
  intro e he
  let edge : G.edgeSet := ⟨e,he⟩
  have coverage {a b : V} (q : G.Walk a b) :
      (Finset.univ.filter fun g : Γ => e ∈ (q.map (ρ g).toHom).edges).card=
      averagedCoverage (Γ := Γ) (walkSeedEdges G q) edge := by
    unfold averagedCoverage
    congr 1
    apply Finset.filter_congr
    intro g _
    exact mem_mapped_walk_edges_iff G ρ q g edge
  rw [coverage p₀,coverage p₁]
  exact hcov edge

#print axioms fair_of_balanced_two_weighted_orbit_paths
end GillibertFairTraversal
