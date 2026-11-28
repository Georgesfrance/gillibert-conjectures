import SinglePairEvenCayleyReduction

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem neighbour_automorphism_square_of_mutual_selection
    {V : Type*} (G : SimpleGraph V)
    (hfree : ∀ (φ : G ≃g G) (u : V), φ u = u → ∀ x, φ x = x)
    (f : V → V) (hi : Function.Involutive f)
    (heq : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (φ : G ≃g G) (u : V) (hu : φ u = f u) : φ * φ = 1 := by
  have hfix : (φ * φ) u = u := by
    change φ (φ u) = u
    rw [hu, ← heq φ u, hu, hi u]
  ext x
  exact hfree (φ * φ) u hfix x

/-- In the residual branch, every generator of the Cayley presentation on
the FULL automorphism group is an involution. -/
theorem single_pair_even_counterexample_cayley_generators_involutive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (r : ℕ) (hr : 2 ≤ r) (hgirth : G.girth = 2*r)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G) (hbad : ¬ HasGeodesicDeletion G)
    (u : V) (φ : G ≃g G) (hφ : G.Adj u (φ u)) : φ * φ = 1 := by
  classical
  have hfree := single_pair_even_counterexample_has_free_automorphism_action
    G hG hreg r hr hgirth hVT hSingle hbad
  rcases single_pair_even_deletion_or_mutual_factor_selection G hG hreg r hr hgirth hVT hSingle
    with hgood | ⟨f,hf,heqf,hmutf⟩
  · exact (hbad hgood).elim
  · let F := minimumCycleFactor G
    let M := G \ F
    have hdeg : ∀ x, F.degree x = 2 := minimumCycleFactor_degree_two_of_single_pair G hSingle
    obtain ⟨g,hg,hgf,heqg,hmutg⟩ := complementary_equivariant_mutual_selection
      G F hdeg hVT (minimumCycleFactor_invariant G) f hf heqf u (hmutf u)
    have hMdeg : ∀ x, M.degree x = 1 := cubic_two_factor_complement_degree_one
      G F (minimumCycleFactor_le G) hreg hdeg
    have hex : ∀ x, ∃! y, M.Adj x y := fun x => degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    let m : V → V := fun x => Classical.choose (hex x)
    have hm : ∀ x, M.Adj x (m x) := fun x => (Classical.choose_spec (hex x)).1
    have hmunique : ∀ x y, M.Adj x y → y = m x := fun x => (Classical.choose_spec (hex x)).2
    have hmutm : Function.Involutive m := by
      intro x
      exact (hmunique (m x) x (hm x).symm).symm
    have heqm : ∀ (ψ : G ≃g G) x, m (ψ x) = ψ (m x) := by
      intro ψ x
      exact (hmunique (ψ x) (ψ (m x))
        ((two_factor_complement_invariant G F (minimumCycleFactor_invariant G) ψ x (m x)).mpr
          (hm x))).symm
    by_cases hF : F.Adj u (φ u)
    · rcases offset_two_factor_neighbour_eq F hdeg (hf u) (hg u) (hgf u).symm hF with he | he
      · exact neighbour_automorphism_square_of_mutual_selection G hfree f hmutf heqf φ u he
      · exact neighbour_automorphism_square_of_mutual_selection G hfree g hmutg heqg φ u he
    · exact neighbour_automorphism_square_of_mutual_selection G hfree m hmutm heqm φ u
        (hmunique u (φ u) ⟨hφ,hF⟩)

#print axioms neighbour_automorphism_square_of_mutual_selection
#print axioms single_pair_even_counterexample_cayley_generators_involutive
end GillibertGeodesicDeletion
