import SinglePairSquareGeodesicDeletion
import TwoPairSquareGeodesicDeletion
import FullSquareLinkDeletion
import MinimumCycleSourceBranches

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Full geodesic deletion for every finite connected simple cubic
vertex-transitive graph of ordinary girth four. The minimum-cycle link
classification and all factor/matching data are derived internally. -/
theorem hasGeodesicDeletion_of_cubic_vertex_transitive_girth_four
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hg : G.girth = 4) : HasGeodesicDeletion G := by
  classical
  have hacyc : ¬ G.IsAcyclic := by
    intro ha
    have hz := ha.girth_eq_zero
    omega
  obtain ⟨u,C,hC,hCl⟩ := G.exists_girth_eq_length.mpr hacyc
  let a := C.snd
  let b := C.penultimate
  have hab : MinimumCyclePair G u a b :=
    ⟨hC.snd_ne_penultimate,C,hC,hCl.symm,hC.neighborSet_toSubgraph_endpoint⟩
  have hadj := minimumCyclePair_adj G u a b hab
  obtain ⟨c,huc,hca,hcb,hall⟩ := even_third_neighbour_of_degree_three
    G u a b (hreg u) hadj.1 hadj.2 hab.1
  intro x y p hpath hp
  by_cases hac : MinimumCyclePair G u a c
  · by_cases hbc : MinimumCyclePair G u b c
    · have hsource := all_minimum_pairs_at_of_three_pairs G u a b c hall hab hac hbc
      have hglobal := all_minimum_pairs_of_vertex_transitive_source G hVT u hsource
      exact hasGeodesicDeletion_of_cubic_full_square_links G hG hg hreg hglobal p hpath hp
    · exact hasGeodesicDeletion_of_cubic_two_pair_square_source G hG hreg hg hVT
        u a b c hcb.symm hall hab hac hbc p hpath hp
  · by_cases hbc : MinimumCyclePair G u b c
    · have hall' : ∀ z, G.Adj u z → z = b ∨ z = a ∨ z = c := by
        intro z hz
        rcases hall z hz with he | he | he
        · exact Or.inr (Or.inl he)
        · exact Or.inl he
        · exact Or.inr (Or.inr he)
      exact hasGeodesicDeletion_of_cubic_two_pair_square_source G hG hreg hg hVT
        u b a c hca.symm hall' ((minimumCyclePair_symm G u a b).mp hab) hbc hac p hpath hp
    · have hSingle := single_minimum_pair_of_one_source_pair G hVT u a b c hall hab hac hbc
      exact hasGeodesicDeletion_of_single_minimum_square_pair G hG hreg hg hVT hSingle p hpath hp

#print axioms hasGeodesicDeletion_of_cubic_vertex_transitive_girth_four
end GillibertGeodesicDeletion
