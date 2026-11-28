import MinimumCycleFactor

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Two distinct paths whose total length is at most the girth use
only edges of minimum cycles. This includes the equality case. -/
theorem short_distinct_paths_use_minimum_factor
    {V : Type*} (G : SimpleGraph V) {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q)
    (hlen : p.length + q.length ≤ G.girth) :
    ∀ e ∈ p.edges, e ∈ (minimumCycleFactor G).edgeSet := by
  classical
  obtain ⟨x,y,a,b,ha,hb,hc⟩ := hp.exists_isCycle_of_ne hq hne
  have hal := Walk.length_le_of_isSubwalk ha
  have hbl := Walk.length_le_of_isSubwalk hb
  have hgl := G.girth_le_length hc
  have hcl : (a.append b.reverse).length = G.girth := by
    simp only [Walk.length_append,Walk.length_reverse] at hgl ⊢
    omega
  have he : a.edges = p.edges := by
    apply ha.edges_isInfix.sublist.eq_of_length
    simp only [Walk.length_edges]
    simp only [Walk.length_append,Walk.length_reverse] at hcl
    omega
  intro e hep
  apply minimumCycleFactor_contains_minimum_cycle G (a.append b.reverse) hc hcl e
  rw [Walk.edges_append]
  exact List.mem_append.mpr (Or.inl (he ▸ hep))

/-- A short path comparison inside a graph containing all minimum-cycle
edges forces the other path to stay in that graph as well. -/
theorem path_uses_factor_of_short_factor_comparison
    {V : Type*} (G F : SimpleGraph V) (hmin : minimumCycleFactor G ≤ F)
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ G.girth)
    (hFq : ∀ e ∈ q.edges, e ∈ F.edgeSet) :
    ∀ e ∈ p.edges, e ∈ F.edgeSet := by
  classical
  by_cases he : p = q
  · simpa only [he] using hFq
  · intro e hep
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
    exact hmin (short_distinct_paths_use_minimum_factor G p q hp hq he hlen s(x,y) hep)

/-- Comparing a geodesic with a factor path of half-girth length
forces the geodesic itself to use factor edges throughout. -/
theorem geodesic_uses_factor_of_short_factor_route
    {V : Type*} (G F : SimpleGraph V) (hmin : minimumCycleFactor G ≤ F)
    (r : ℕ) (hg : 2*r ≤ G.girth) {u v : V} (p q : G.Walk u v)
    (hp : p.length = G.dist u v) (hq : q.IsPath) (hqr : q.length ≤ r)
    (hFq : ∀ e ∈ q.edges, e ∈ F.edgeSet) :
    ∀ e ∈ p.edges, e ∈ F.edgeSet := by
  have hd := G.dist_le q
  apply path_uses_factor_of_short_factor_comparison G F hmin p q
    (p.isPath_of_length_eq_dist hp) hq ?_ hFq
  omega

#print axioms short_distinct_paths_use_minimum_factor
#print axioms path_uses_factor_of_short_factor_comparison
#print axioms geodesic_uses_factor_of_short_factor_route
end GillibertGeodesicDeletion
