import AutEdgeAction
import Symmetrization
import FairEdgeDisjointUnion

/-! Lean-verified. Actual automorphism translates of an actual
Hamiltonian path, followed by edge-disjoint union closure. -/
namespace GillibertFairTraversal
open SimpleGraph

theorem fair_of_edge_transitive_hamiltonian
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hN : 2 ≤ Fintype.card V) (ρ : Γ →* (G ≃g G))
    (htrans : ∀ x y : G.edgeSet, ∃ g : Γ, (ρ g).mapEdgeSet x = y)
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) : Fair G := by
  classical
  let _ := autEdgeAction G ρ
  have hS : (walkSeedEdges G p).Nonempty := by
    have hne : p.edges ≠ [] := by
      intro he
      have hzero : p.length = 0 := by
        cases p with
        | nil => rfl
        | cons hab q => simp at he
      have hl := hp.length_eq
      omega
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil p.edges hne
    refine ⟨⟨e,p.edges_subset_edgeSet he⟩,?_⟩
    simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using he
  obtain ⟨k,hk,hcov⟩ := exists_uniform_positive_coverage (Γ := Γ) (walkSeedEdges G p) hS htrans
  apply fair_of_uniform_finite_family G
    (fun g => ρ g a) (fun g => ρ g b)
    (fun g => p.map (ρ g).toHom)
    (mapped_walk_isHamiltonian G ρ p hp) k hk
  intro e he
  let edge : G.edgeSet := ⟨e,he⟩
  calc
    (Finset.univ.filter fun g : Γ => e ∈ (p.map (ρ g).toHom).edges).card =
        averagedCoverage (Γ := Γ) (walkSeedEdges G p) edge := by
      unfold averagedCoverage
      congr 1
      apply Finset.filter_congr
      intro g _
      exact mem_mapped_walk_edges_iff G ρ p g edge
    _ = k := hcov edge

theorem fair_of_edge_transitive_traceable_partition
    {V I Γ : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
    [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) (F : I → SimpleGraph V)
    [∀ i, DecidableRel (F i).Adj]
    (hN : 2 ≤ Fintype.card V) (hsub : ∀ i, F i ≤ G)
    (hpartition : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (F i).edgeSet)
    (ρ : ∀ i, Γ →* (F i ≃g F i))
    (htrans : ∀ i, ∀ x y : (F i).edgeSet, ∃ g : Γ, (ρ i g).mapEdgeSet x = y)
    (htrace : ∀ i, ∃ a b : V, ∃ p : (F i).Walk a b, p.IsHamiltonian) : Fair G := by
  apply fair_of_edge_disjoint_union G F hsub hpartition
  intro i
  obtain ⟨a,b,p,hp⟩ := htrace i
  exact fair_of_edge_transitive_hamiltonian (F i) hN (ρ i) (htrans i) p hp

#print axioms fair_of_edge_transitive_hamiltonian
#print axioms fair_of_edge_transitive_traceable_partition
end GillibertFairTraversal