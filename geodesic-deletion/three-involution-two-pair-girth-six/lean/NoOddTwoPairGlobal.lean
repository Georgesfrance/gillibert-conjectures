import MinimumCyclePairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A common-neighbour selection at every root is used as an actual edge
by every minimum cycle, also at vertices other than that cycle's root. -/
theorem common_neighbour_selection_used_on_minimum_cycles
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : V → V)
    (hf : ∀ x, MinimumCycleCommonNeighbour G x (f x)) :
    ∀ u (c : G.Walk u u), c.IsCycle → c.length=G.girth →
      ∀ x ∈ c.support, c.toSubgraph.Adj x (f x) := by
  intro u c hc hlen x hx
  let d := c.rotate x hx
  have hd : d.IsCycle := by simpa [d] using hc
  have hdl : d.length=G.girth := by simpa [d] using hlen
  have hh := hf x d hd hdl
  change d.toSubgraph.Adj x (f x) at hh
  simpa [d,Walk.toSubgraph_rotate] using hh

/-- The two-edge local minimum-cycle link cannot occur in a finite
vertex-transitive graph of odd ordinary girth with only3 neighbours at
the source. The proof counts no cycles. -/
theorem no_two_pair_minimum_cycle_link_of_vertex_transitive_odd_girth
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y) (hodd : Odd G.girth)
    (u a b c : V) (hbc : b ≠ c)
    (hall : ∀ x, G.Adj u x → x=a ∨ x=b ∨ x=c)
    (hab : MinimumCyclePair G u a b) (hac : MinimumCyclePair G u a c)
    (hnot : ¬ MinimumCyclePair G u b c) : False := by
  classical
  have hsource := unique_common_neighbour_of_two_minimum_pairs G u a b c hbc hall hab hac hnot
  obtain ⟨f,hf,hequiv,hbij⟩ := equivariant_selection_of_unique_invariant_relation
    G (MinimumCycleCommonNeighbour G) hVT (minimumCycleCommonNeighbour_invariant G) u hsource
  obtain ⟨_,C,hC,hCl,hCN⟩ := hab
  obtain ⟨_,D,hD,hDl,hDN⟩ := hac
  have hfu : f u=a := by
    have hhC := hf u C hC hCl
    have hhD := hf u D hD hDl
    simp only [hCN,hDN,Set.mem_insert_iff,Set.mem_singleton_iff] at hhC hhD
    rcases hhC with he | he
    · exact he
    · rcases hhD with ht | ht
      · exact ht
      · exact False.elim (hbc (he.symm.trans ht))
  have hpairs : ∀ v, ∃ (s t : V) (p q : G.Walk v v),
      s ≠ t ∧ p.IsCycle ∧ q.IsCycle ∧ p.length=G.girth ∧ q.length=G.girth ∧
      p.toSubgraph.neighborSet v={f v,s} ∧ q.toSubgraph.neighborSet v={f v,t} := by
    intro v
    obtain ⟨φ,hφ⟩ := hVT u v
    subst v
    have hfv : f (φ u)=φ a := (hequiv φ u).trans (congrArg φ hfu)
    refine ⟨φ b,φ c,C.map φ.toHom,D.map φ.toHom,φ.injective.ne hbc,
      hC.map φ.injective,hD.map φ.injective,by simpa using hCl,by simpa using hDl,?_,?_⟩
    · have hmap := minimum_cycle_neighborSet_map C hC φ
      rw [hCN] at hmap
      simpa only [hfv,Set.image_insert_eq,Set.image_singleton] using hmap
    · have hmap := minimum_cycle_neighborSet_map D hD φ
      rw [hDN] at hmap
      simpa only [hfv,Set.image_insert_eq,Set.image_singleton] using hmap
  have hsel := common_neighbour_selection_used_on_minimum_cycles G f hf
  have hNE : Nonempty V := ⟨u⟩
  exact @no_odd_two_pair_cycle_selection V _ hNE G G.girth hodd f hbij.1 hpairs hsel

#print axioms no_two_pair_minimum_cycle_link_of_vertex_transitive_odd_girth
end GillibertGeodesicDeletion
