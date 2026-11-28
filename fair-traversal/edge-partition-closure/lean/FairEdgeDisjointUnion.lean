import NaturalWeightedHamiltonianFamily

/-! Lean-verified. Fair families on an actual finite edge partition
are combined into an actual Fair family on the ambient graph. -/
namespace GillibertFairTraversal
open SimpleGraph

theorem fair_of_edge_disjoint_union
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (F : I → SimpleGraph V)
    (hsub : ∀ j, F j ≤ G)
    (hpartition : ∀ e ∈ G.edgeSet, ∃! j, e ∈ (F j).edgeSet)
    (hfair : ∀ j, Fair (F j)) : Fair G := by
  classical
  choose r k hr hk a b P hp hcov using hfair
  let inc (j : I) : F j →g G := { toFun := id, map_rel' := by intro u v h; exact hsub j h }
  let J := Σ j : I, Fin (r j)
  let A : J → V := fun z => a z.1 z.2
  let B : J → V := fun z => b z.1 z.2
  let Q : ∀ z : J, G.Walk (A z) (B z) := fun z => (P z.1 z.2).map (inc z.1)
  have hQ (z : J) : (Q z).IsHamiltonian :=
    (hp z.1 z.2).map (inc z.1) Function.bijective_id
  have hQE (z : J) : (Q z).edges = (P z.1 z.2).edges := by
    simp [Q,Walk.edges_map,inc]
  let K : ℕ := ∏ j : I, k j
  let c : I → ℕ := fun j => ∏ i ∈ Finset.univ.erase j, k i
  have hK : 0 < K := Finset.prod_pos (fun j _ => hk j)
  have hc (j : I) : 0 < c j := Finset.prod_pos (fun i _ => hk i)
  have hck (j : I) : c j * k j = K := by
    dsimp only [c,K]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  have hnonempty : ∃ z : J, 0 < c z.1 := by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨⟨j,⟨0,hr j⟩⟩,hc j⟩
  apply fair_of_natural_weighted_hamiltonian_family G A B Q hQ
    (fun z => c z.1) hnonempty K hK
  intro e he
  obtain ⟨j₀,hj₀,hunique⟩ := hpartition e he
  rw [Fintype.sum_sigma]
  have hzero (j : I) (hj : j ≠ j₀) :
      (∑ i : Fin (r j), if e ∈ (Q ⟨j,i⟩).edges then c j else 0) = 0 := by
    have heF : e ∉ (F j).edgeSet := by
      intro hjmem
      exact hj (hunique j hjmem)
    have hnone (i : Fin (r j)) : e ∉ (Q ⟨j,i⟩).edges := by
      rw [hQE]
      intro h
      exact heF ((P j i).edges_subset_edgeSet h)
    simp [hnone]
  rw [Finset.sum_eq_single j₀ (fun j _ hj => hzero j hj) (by simp)]
  simp_rw [hQE]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const,hcov j₀ e hj₀]
  change k j₀ * c j₀ = K
  rw [Nat.mul_comm]
  exact hck j₀

#print axioms fair_of_edge_disjoint_union
end GillibertFairTraversal