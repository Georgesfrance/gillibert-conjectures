import SinglePairEvenResidualReduction
import ComplementaryMutualSelection
import TwoFactorCycleOffsetRotation

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem automorphism_fixed_vertex_of_equivariant_neighbour_cover
    {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (f g m : V → V)
    (hf : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hg : ∀ (φ : G ≃g G) x, g (φ x) = φ (g x))
    (hm : ∀ (φ : G ≃g G) x, m (φ x) = φ (m x))
    (hcover : ∀ x y, G.Adj x y → y = f x ∨ y = g x ∨ y = m x)
    (φ : G ≃g G) (u : V) (hu : φ u = u) : ∀ x, φ x = x := by
  have hwalk : ∀ {a b} (p : G.Walk a b), φ a = a → φ b = b := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      rcases hcover a b hab with he | he | he
      · rw [he,← hf φ a,ha]
      · rw [he,← hg φ a,ha]
      · rw [he,← hm φ a,ha]
  intro x
  obtain ⟨p⟩ := hG.preconnected u x
  exact hwalk p hu

/-- Any counterexample in the remaining single-minimum-pair even branch
has trivial vertex stabilizers in its FULL automorphism group. -/
theorem single_pair_even_counterexample_has_free_automorphism_action
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (r : ℕ) (hr : 2 ≤ r) (hgirth : G.girth = 2*r)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G) (hbad : ¬ HasGeodesicDeletion G) :
    ∀ (φ : G ≃g G) (u : V), φ u = u → ∀ x, φ x = x := by
  classical
  rcases single_pair_even_deletion_or_mutual_factor_selection G hG hreg r hr hgirth hVT hSingle
    with hgood | ⟨f,hf,heqf,hmutf⟩
  · exact False.elim (hbad hgood)
  · let F := minimumCycleFactor G
    let M := G \ F
    have hdeg : ∀ x, F.degree x = 2 := minimumCycleFactor_degree_two_of_single_pair G hSingle
    have hFG : F ≤ G := minimumCycleFactor_le G
    have hFInv := minimumCycleFactor_invariant G
    obtain ⟨u⟩ := hG.nonempty
    obtain ⟨g,hg,hgf,heqg,_⟩ := complementary_equivariant_mutual_selection G F hdeg hVT
      hFInv f hf heqf u (hmutf u)
    have hMdeg : ∀ x, M.degree x = 1 := cubic_two_factor_complement_degree_one G F hFG hreg hdeg
    have hMInv := two_factor_complement_invariant G F hFInv
    have hex : ∀ x, ∃! y, M.Adj x y := fun x => degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    let m : V → V := fun x => Classical.choose (hex x)
    have hm : ∀ x, M.Adj x (m x) := fun x => (Classical.choose_spec (hex x)).1
    have hmunique : ∀ x y, M.Adj x y → y = m x := fun x => (Classical.choose_spec (hex x)).2
    have heqm : ∀ (φ : G ≃g G) x, m (φ x) = φ (m x) := by
      intro φ x
      exact (hmunique (φ x) (φ (m x)) ((hMInv φ x (m x)).mpr (hm x))).symm
    have hcover : ∀ x y, G.Adj x y → y = f x ∨ y = g x ∨ y = m x := by
      intro x y hxy
      by_cases hFxy : F.Adj x y
      · rcases offset_two_factor_neighbour_eq F hdeg (hf x) (hg x) (hgf x).symm hFxy
          with he | he
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (hmunique x y ⟨hxy,hFxy⟩))
    exact automorphism_fixed_vertex_of_equivariant_neighbour_cover G hG f g m heqf heqg heqm hcover

/-- A nontrivial vertex stabilizer rules out every remaining
counterexample in the single-pair even branch. -/
theorem hasGeodesicDeletion_of_single_even_pair_nontrivial_vertex_stabilizer
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (r : ℕ) (hr : 2 ≤ r) (hgirth : G.girth = 2*r)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G)
    (φ : G ≃g G) (u x : V) (hu : φ u = u) (hx : φ x ≠ x) :
    HasGeodesicDeletion G := by
  classical
  by_contra hbad
  exact hx (single_pair_even_counterexample_has_free_automorphism_action G hG hreg r hr hgirth
    hVT hSingle hbad φ u hu x)

#print axioms automorphism_fixed_vertex_of_equivariant_neighbour_cover
#print axioms single_pair_even_counterexample_has_free_automorphism_action
#print axioms hasGeodesicDeletion_of_single_even_pair_nontrivial_vertex_stabilizer
end GillibertGeodesicDeletion
