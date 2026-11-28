import TwoPairEvenNontrivialStabilizerDeletion
import SinglePairEvenFreeActionReduction
import FullLinkEvenNontrivialStabilizerDeletion
import MinimumCycleSourceBranches

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Every finite connected cubic VT graph of positive even girth with
a nontrivial vertex stabilizer has geodesic deletion. -/
theorem hasGeodesicDeletion_of_cubic_even_girth_nontrivial_stabilizer
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x=y)
    (r : ℕ) (hr : 2≤r) (hg : G.girth=2*r)
    (φ : G ≃g G) (v0 w0 : V) (hv : φ v0=v0) (hw : φ w0≠w0) :
    HasGeodesicDeletion G := by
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
  obtain ⟨c,_,hca,hcb,hall⟩ := even_third_neighbour_of_degree_three
    G u a b (hreg u) hadj.1 hadj.2 hab.1
  intro x y p hpath hp
  by_cases hac : MinimumCyclePair G u a c
  · by_cases hbc : MinimumCyclePair G u b c
    · have hsource := all_minimum_pairs_at_of_three_pairs G u a b c hall hab hac hbc
      have hglobal := all_minimum_pairs_of_vertex_transitive_source G hVT u hsource
      exact hasGeodesicDeletion_of_full_even_links_nontrivial_stabilizer
        G hG hreg hVT r hr hg hglobal φ v0 w0 hv hw p hpath hp
    · exact hasGeodesicDeletion_of_cubic_even_two_pair_source_nontrivial_stabilizer
        G hG hreg hVT r hr hg u a b c hcb.symm hall hab hac hbc φ v0 w0 hv hw p hpath hp
  · by_cases hbc : MinimumCyclePair G u b c
    · have hall' : ∀ z, G.Adj u z → z=b ∨ z=a ∨ z=c := by
        intro z hz
        rcases hall z hz with he | he | he
        · exact Or.inr (Or.inl he)
        · exact Or.inl he
        · exact Or.inr (Or.inr he)
      exact hasGeodesicDeletion_of_cubic_even_two_pair_source_nontrivial_stabilizer
        G hG hreg hVT r hr hg u b a c hca.symm hall'
        ((minimumCyclePair_symm G u a b).mp hab) hbc hac φ v0 w0 hv hw p hpath hp
    · have hSingle := single_minimum_pair_of_one_source_pair G hVT u a b c hall hab hac hbc
      exact hasGeodesicDeletion_of_single_even_pair_nontrivial_vertex_stabilizer
        G hG hreg r hr hg hVT hSingle φ v0 w0 hv hw p hpath hp

#print axioms hasGeodesicDeletion_of_cubic_even_girth_nontrivial_stabilizer
end GillibertGeodesicDeletion
