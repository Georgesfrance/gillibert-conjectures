import TwoRegularMinimumCycleLength

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The invariant subgraph formed by all edges of ordinary minimum cycles. -/
def minimumCycleFactor {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length=G.girth ∧ s(x,y) ∈ c.edges
  symm := ⟨by
    rintro x y ⟨u,c,hc,hl,he⟩
    exact ⟨u,c,hc,hl,by simpa only [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨by
    rintro x ⟨u,c,hc,hl,he⟩
    exact G.irrefl (c.adj_of_mem_edges he)⟩

noncomputable instance minimumCycleFactorDecidableRel {V : Type*} (G : SimpleGraph V) :
    DecidableRel (minimumCycleFactor G).Adj := Classical.decRel _

theorem minimumCycleFactor_le {V : Type*} (G : SimpleGraph V) : minimumCycleFactor G ≤ G := by
  rintro x y ⟨u,c,hc,hl,he⟩
  exact c.adj_of_mem_edges he

theorem minimumCycleFactor_contains_minimum_cycle
    {V : Type*} (G : SimpleGraph V) {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length=G.girth) :
    ∀ e ∈ c.edges, e ∈ (minimumCycleFactor G).edgeSet := by
  intro e he
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
  exact ⟨u,c,hc,hlen,he⟩

theorem minimumCycleFactor_map {V : Type*} (G : SimpleGraph V)
    (φ : G ≃g G) {x y : V} (hxy : (minimumCycleFactor G).Adj x y) :
    (minimumCycleFactor G).Adj (φ x) (φ y) := by
  obtain ⟨u,c,hc,hlen,he⟩ := hxy
  refine ⟨φ u,c.map φ.toHom,hc.map φ.injective,by simpa using hlen,?_⟩
  rw [Walk.edges_map]
  exact List.mem_map.mpr ⟨s(x,y),he,by simp⟩

theorem minimumCycleFactor_invariant {V : Type*} (G : SimpleGraph V)
    (φ : G ≃g G) (x y : V) :
    (minimumCycleFactor G).Adj (φ x) (φ y) ↔ (minimumCycleFactor G).Adj x y := by
  constructor
  · intro h
    simpa using minimumCycleFactor_map G φ.symm h
  · exact minimumCycleFactor_map G φ

/-- An edge is in the minimum-cycle factor precisely when it occurs at
the root of some minimum cycle after rotating that cycle. -/
theorem minimumCycleFactor_adj_iff_root_cycle
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u y : V) :
    (minimumCycleFactor G).Adj u y ↔
      ∃ c : G.Walk u u, c.IsCycle ∧ c.length=G.girth ∧ c.toSubgraph.Adj u y := by
  constructor
  · rintro ⟨v,c,hc,hlen,he⟩
    have hAdj : c.toSubgraph.Adj u y := Walk.adj_toSubgraph_iff_mem_edges.mpr he
    have hu : u ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hAdj)
    refine ⟨c.rotate u hu,by simpa using hc,by simpa using hlen,?_⟩
    simpa [Walk.toSubgraph_rotate] using hAdj
  · rintro ⟨c,hc,hlen,hAdj⟩
    exact ⟨u,c,hc,hlen,Walk.adj_toSubgraph_iff_mem_edges.mp hAdj⟩

/-- The one-edge local girth link is expressed without counting cycles:
all minimum cycles rooted at a vertex use the same neighbour pair. -/
def HasSingleMinimumCyclePair {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.length=G.girth ∧
    ∀ d : G.Walk u u, d.IsCycle → d.length=G.girth →
      d.toSubgraph.neighborSet u=c.toSubgraph.neighborSet u

theorem minimumCycleFactor_neighborSet_of_single_pair
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hSingle : HasSingleMinimumCyclePair G) (u : V) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length=G.girth ∧
      (minimumCycleFactor G).neighborSet u=c.toSubgraph.neighborSet u := by
  obtain ⟨c,hc,hlen,hall⟩ := hSingle u
  refine ⟨c,hc,hlen,?_⟩
  ext y
  change (minimumCycleFactor G).Adj u y ↔ c.toSubgraph.Adj u y
  rw [minimumCycleFactor_adj_iff_root_cycle]
  constructor
  · rintro ⟨d,hd,hdlen,hdy⟩
    have hy : y ∈ d.toSubgraph.neighborSet u := hdy
    rw [hall d hd hdlen] at hy
    exact hy
  · intro hcy
    exact ⟨c,hc,hlen,hcy⟩

theorem minimumCycleFactor_degree_two_of_single_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hSingle : HasSingleMinimumCyclePair G) :
    ∀ u, (minimumCycleFactor G).degree u=2 := by
  classical
  intro u
  obtain ⟨c,hc,hlen,hN⟩ := minimumCycleFactor_neighborSet_of_single_pair G hSingle u
  have hnc : ((minimumCycleFactor G).neighborSet u).ncard=2 := by
    rw [hN]
    exact hc.ncard_neighborSet_toSubgraph_eq_two c.start_mem_support
  rw [← (minimumCycleFactor G).coe_neighborFinset u,Set.ncard_coe_finset] at hnc
  exact ((minimumCycleFactor G).card_neighborFinset_eq_degree u).symm.trans hnc

#print axioms minimumCycleFactor_invariant
#print axioms minimumCycleFactor_degree_two_of_single_pair
theorem minimumCycleFactor_cycles_have_minimum_length
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hSingle : HasSingleMinimumCyclePair G) :
    ∀ u (c : (minimumCycleFactor G).Walk u u), c.IsCycle → c.length=G.girth := by
  apply two_regular_cycles_minimum_of_local_minimum_cycle_supply G (minimumCycleFactor G)
    (minimumCycleFactor_degree_two_of_single_pair G hSingle)
  intro u
  obtain ⟨c,hc,hlen,_⟩ := hSingle u
  exact ⟨c,hc,hlen,minimumCycleFactor_contains_minimum_cycle G c hc hlen⟩

/-- Vertex transitivity propagates the one-pair local configuration from
one vertex to every vertex. This does not assume pair transitivity. -/
theorem hasSingleMinimumCyclePair_of_vertex_transitive_source
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y)
    (u : V) (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length=G.girth)
    (hroot : ∀ d : G.Walk u u, d.IsCycle → d.length=G.girth →
      d.toSubgraph.neighborSet u=c.toSubgraph.neighborSet u) :
    HasSingleMinimumCyclePair G := by
  classical
  intro v
  obtain ⟨φ,hφ⟩ := hVT u v
  subst v
  have hcmap : (c.map φ.toHom).IsCycle := hc.map φ.injective
  refine ⟨c.map φ.toHom,hcmap,by simpa using hlen,?_⟩
  intro d hd hdlen
  let e : G.Walk u u := (d.map φ.symm.toHom).copy (by simp) (by simp)
  have he : e.IsCycle := by simpa [e] using hd.map φ.symm.injective
  have hel : e.length=G.girth := by simpa [e] using hdlen
  have hsets := hroot e he hel
  rw [he.neighborSet_toSubgraph_endpoint,hc.neighborSet_toSubgraph_endpoint] at hsets
  have himage := congrArg (fun S : Set V => φ '' S) hsets
  rw [hd.neighborSet_toSubgraph_endpoint]
  change {d.snd,d.penultimate} = (c.map φ.toHom).toSubgraph.neighborSet (φ.toHom u)
  rw [hcmap.neighborSet_toSubgraph_endpoint]
  simpa [e,Walk.snd,Walk.penultimate,Walk.getVert_map,Set.image_insert_eq,Set.image_singleton] using himage

#print axioms hasSingleMinimumCyclePair_of_vertex_transitive_source
end GillibertGeodesicDeletion
