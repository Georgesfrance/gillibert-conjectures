import NoOddTwoPairGlobal

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The canonical common neighbour of a two-pair minimum-cycle link
is an equivariant involutive graph neighbour. All mixed pairs and
minimum-cycle support closure are derived, without an oddness premise. -/
theorem canonical_two_pair_matching_selection
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (u a b c : V) (hbc : b ≠ c)
    (hall : ∀ x, G.Adj u x → x = a ∨ x = b ∨ x = c)
    (hab : MinimumCyclePair G u a b) (hac : MinimumCyclePair G u a c)
    (hnot : ¬ MinimumCyclePair G u b c) :
    ∃ f : V → V,
      (∀ x, G.Adj x (f x)) ∧ Function.Involutive f ∧
      (∀ (φ : G ≃g G) x, f (φ x) = φ (f x)) ∧
      (∀ {x} (d : G.Walk x x), d.IsCycle → d.length = G.girth →
        ∀ y ∈ d.support, f y ∈ d.support) ∧
      (∀ x y, G.Adj x y → y ≠ f x → MinimumCyclePair G x (f x) y) ∧
      (∀ x, ¬ (∀ s t, G.Adj x s → G.Adj x t → s ≠ t → MinimumCyclePair G x s t)) := by
  classical
  have hsource := unique_common_neighbour_of_two_minimum_pairs G u a b c hbc hall hab hac hnot
  obtain ⟨f,hf,heq,hbij⟩ := equivariant_selection_of_unique_invariant_relation
    G (MinimumCycleCommonNeighbour G) hVT (minimumCycleCommonNeighbour_invariant G) u hsource
  obtain ⟨hABne,C,hC,hCl,hCN⟩ := hab
  obtain ⟨hACne,D,hD,hDl,hDN⟩ := hac
  have hfu : f u = a := by
    have hhC := hf u C hC hCl
    have hhD := hf u D hD hDl
    simp only [hCN,hDN,Set.mem_insert_iff,Set.mem_singleton_iff] at hhC hhD
    rcases hhC with he | he
    · exact he
    · rcases hhD with ht | ht
      · exact ht
      · exact False.elim (hbc (he.symm.trans ht))
  have hsel := common_neighbour_selection_used_on_minimum_cycles G f hf
  have hmu : f (f u) = u := by
    apply selected_neighbour_mutual_of_two_cycle_pairs f hbij.1 C D b c hbc
    · simpa only [hfu] using hCN
    · simpa only [hfu] using hDN
    · exact hsel u C hC hCl
    · exact hsel u D hD hDl
  have hmut : Function.Involutive f := by
    intro x
    obtain ⟨φ,hφ⟩ := hVT u x
    rw [← hφ,heq φ u,heq φ (f u),hmu]
  have hGf : ∀ x, G.Adj x (f x) := by
    intro x
    obtain ⟨φ,hφ⟩ := hVT u x
    have hh : G.Adj u (f u) := by
      have hh := hsel u C hC hCl u C.start_mem_support
      exact C.toSubgraph.adj_sub hh
    simpa only [← hφ,heq φ u] using φ.map_rel_iff.mpr hh
  refine ⟨f,hGf,hmut,heq,?_,?_,?_⟩
  · intro x d hd hdl y hy
    exact d.mem_verts_toSubgraph.mp (d.toSubgraph.edge_vert (hsel x d hd hdl y hy).symm)
  · intro x y hxy hy
    obtain ⟨φ,hφ⟩ := hVT u x
    have hback : G.Adj u (φ.symm y) := by
      have hh := φ.symm.map_rel_iff.mpr hxy
      simpa only [← hφ,φ.symm_apply_apply] using hh
    have hfv : f x = φ a := by rw [← hφ,heq φ u,hfu]
    rcases hall (φ.symm y) hback with he | he | he
    · exact False.elim (hy (by rw [hfv,← he]; simp))
    · have hm : MinimumCyclePair G (φ u) (φ a) (φ b) :=
        minimumCyclePair_map G φ ⟨hABne,C,hC,hCl,hCN⟩
      have hey : y = φ b := by rw [← he]; simp
      simpa only [hφ,← hfv,← hey] using hm
    · have hm : MinimumCyclePair G (φ u) (φ a) (φ c) :=
        minimumCyclePair_map G φ ⟨hACne,D,hD,hDl,hDN⟩
      have hey : y = φ c := by rw [← he]; simp
      simpa only [hφ,← hfv,← hey] using hm
  · intro x hfull
    obtain ⟨φ,hφ⟩ := hVT u x
    have hb : G.Adj u b := C.toSubgraph.adj_sub (by change b ∈ C.toSubgraph.neighborSet u; rw [hCN]; simp)
    have hc : G.Adj u c := D.toSubgraph.adj_sub (by change c ∈ D.toSubgraph.neighborSet u; rw [hDN]; simp)
    have hh := hfull (φ b) (φ c) (by simpa only [← hφ] using φ.map_rel_iff.mpr hb)
      (by simpa only [← hφ] using φ.map_rel_iff.mpr hc) (φ.injective.ne hbc)
    apply hnot
    exact (minimumCyclePair_invariant G φ u b c).mp (by simpa only [hφ] using hh)

#print axioms canonical_two_pair_matching_selection
end GillibertGeodesicDeletion
