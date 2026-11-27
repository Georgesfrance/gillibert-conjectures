import SingleMinimumPairDeletion
import AllMinimumPairsDeletion
import MinimumCycleSourceBranches
import NoOddTwoPairGlobal

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Every finite connected simple cubic vertex-transitive graph of odd
ordinary girth has the full geodesic-deletion property. No auxiliary
factor, local pair transitivity, or cycle-supply hypothesis is assumed. -/
theorem hasGeodesicDeletion_of_cubic_vertex_transitive_odd_girth
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hodd : Odd G.girth) : HasGeodesicDeletion G := by
  classical
  have hacyc : ¬ G.IsAcyclic := by
    intro ha
    have hz := ha.girth_eq_zero
    obtain ⟨r,hr⟩ := hodd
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
      exact hasGeodesicDeletion_of_all_minimum_cycle_pairs G hG
        (by intro x; rw [hreg x]; omega) hodd hglobal p hpath hp
    · exact False.elim (no_two_pair_minimum_cycle_link_of_vertex_transitive_odd_girth
        G hVT hodd u a b c hcb.symm hall hab hac hbc)
  · by_cases hbc : MinimumCyclePair G u b c
    · have hall' : ∀ x, G.Adj u x → x=b ∨ x=a ∨ x=c := by
        intro x hx
        rcases hall x hx with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      exact False.elim (no_two_pair_minimum_cycle_link_of_vertex_transitive_odd_girth
        G hVT hodd u b a c hca.symm hall'
        ((minimumCyclePair_symm G u a b).mp hab) hbc hac)
    · have hSingle := single_minimum_pair_of_one_source_pair G hVT u a b c hall hab hac hbc
      exact hasGeodesicDeletion_of_single_minimum_cycle_pair G hG hreg hVT hodd
        hSingle p hpath hp

#print axioms hasGeodesicDeletion_of_cubic_vertex_transitive_odd_girth
#check hasGeodesicDeletion_of_cubic_vertex_transitive_odd_girth
end GillibertGeodesicDeletion
