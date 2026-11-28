import MinimumCycleFactor
import EvenNonFullLinkBypass
import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The single-pair branch really has a nonfull local minimum-cycle link.
This is derived from the catalogue-level structural hypothesis. -/
theorem nonfull_minimum_link_of_single_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hSingle : HasSingleMinimumCyclePair G) (u : V) :
    ¬ (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → MinimumCyclePair G u a b) := by
  classical
  intro hfull
  let F := minimumCycleFactor G
  have hdeg : F.degree u = 2 := minimumCycleFactor_degree_two_of_single_pair G hSingle u
  obtain ⟨c,hc⟩ := exists_cycle_at_of_degree_two F
    (minimumCycleFactor_degree_two_of_single_pair G hSingle) u
  obtain ⟨s,t,hus,hut,q,hst,_⟩ := even_cycle_two_arc_decomposition c hc
  have hFG : F ≤ G := minimumCycleFactor_le G
  obtain ⟨m,hum,hms,hmt,_⟩ := even_third_neighbour_of_degree_three G u s t
    (hreg u) (hFG hus) (hFG hut) hst
  obtain ⟨_,d,hd,hdl,hN⟩ := hfull m s hum (hFG hus) hms
  have hmd : d.toSubgraph.Adj u m := by
    have hm : m ∈ d.toSubgraph.neighborSet u := by rw [hN]; simp
    exact hm
  have hmF : F.Adj u m := (minimumCycleFactor_adj_iff_root_cycle G u m).mpr
    ⟨d,hd,hdl,hmd⟩
  have hsub : {s,t,m} ⊆ F.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (F.mem_neighborFinset u z).mpr hus
    · exact (F.mem_neighborFinset u z).mpr hut
    · exact (F.mem_neighborFinset u z).mpr hmF
  have hh := Finset.card_le_card hsub
  have hcard : ({s,t,m} : Finset V).card = 3 := by simp [hst,hms.symm,hmt.symm]
  rw [hcard,F.card_neighborFinset_eq_degree,hdeg] at hh
  omega

/-- In the canonical single-pair branch, surviving minimum-cycle
neighbours admit the even-girth bypass with no extra link assumption. -/
theorem minimum_even_pair_bypass_of_single_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hSingle : HasSingleMinimumCyclePair G)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hpair : MinimumCyclePair G u s t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  exact minimum_even_cycle_pair_bypass_of_nonfull_source_link G (hreg u) r hr hg
    (nonfull_minimum_link_of_single_pair G hreg hSingle u) p hp hus hut hpair hsout htout

#print axioms nonfull_minimum_link_of_single_pair
#print axioms minimum_even_pair_bypass_of_single_pair
end GillibertGeodesicDeletion
