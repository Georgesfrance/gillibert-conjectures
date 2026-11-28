import TwoRegularCycleSupply
import EvenGirthRigidity
import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem walk_endpoint_mem_cycle_support_of_degree_two
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) {u w : V}
    (c : F.Walk u u) (hc : c.IsCycle) (q : F.Walk u w) : w ∈ c.support := by
  have hclosed {x y : V} (hx : x ∈ c.support) (hxy : F.Adj x y) : y ∈ c.support := by
    have hh := (hc.adj_toSubgraph_iff_of_isCycles (isCycles_of_degree_two F hdeg)
      (c.mem_verts_toSubgraph.mpr hx) y).mpr hxy
    exact c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hh.symm)
  have hwalk : ∀ {x y : V} (p : F.Walk x y), x ∈ c.support → y ∈ c.support := by
    intro x y p
    induction p with
    | nil => exact fun h => h
    | cons h p ih => exact fun hx => ih (hclosed hx h)
  exact hwalk q c.start_mem_support

theorem dist_le_half_of_even_cycle_factor
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hFG : F ≤ G) (hdeg : ∀ x, F.degree x = 2) (r : ℕ)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 2*r)
    {u w : V} (q : F.Walk u w) : G.dist u w ≤ r := by
  classical
  obtain ⟨c,hc⟩ := exists_cycle_at_of_degree_two F hdeg u
  have hw := walk_endpoint_mem_cycle_support_of_degree_two F hdeg c hc q
  obtain ⟨a,_,har,_,_⟩ := even_cycle_short_route c hc r (hlen u c hc) hw
  let φ : F →g G := { toFun := id, map_rel' := by intro x y hxy; exact hFG hxy }
  have hd : G.dist u w ≤ (a.map φ).length := G.dist_le (a.map φ)
  simpa only [Walk.length_map] using hd.trans (by simpa using har)

/-- A geodesic prefix inside an even cycle factor cannot pass its
half-cycle radius. No transitivity or ambient girth is assumed. -/
theorem geodesic_even_factor_prefix_length_le_half
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hFG : F ≤ G) (hdeg : ∀ x, F.degree x = 2) (r : ℕ)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 2*r)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (i : ℕ) (hile : i ≤ p.length)
    (hprefix : ∀ e ∈ (p.take i).edges, e ∈ F.edgeSet) : i ≤ r := by
  have hd := dist_le_half_of_even_cycle_factor G F hFG hdeg r hlen
    ((p.take i).transfer F hprefix)
  have he := geodesic_dist_getVert p hp 0 i (by omega) hile
  have he' : G.dist u (p.getVert i) = i := by
    simpa [Nat.dist_eq_sub_of_le (Nat.zero_le i)] using he
  omega

/-- After a full half-cycle prefix, any further geodesic step must use
the complementary graph, and thus the matching in the canonical case. -/
theorem geodesic_after_half_factor_prefix_uses_complement
    {V : Type*} [Fintype V] (G F M : SimpleGraph V) [DecidableRel F.Adj]
    (hdecomp : G = F ⊔ M) (hdeg : ∀ x, F.degree x = 2) (r : ℕ)
    (hlen : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 2*r)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hrlt : r < p.length)
    (hprefix : ∀ e ∈ (p.take r).edges, e ∈ F.edgeSet) :
    M.Adj (p.getVert r) (p.getVert (r+1)) := by
  have hFG : F ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inl hxy
  have hnext := p.adj_getVert_succ hrlt
  have hdec : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y := by
    intro x y hxy
    simpa only [hdecomp,SimpleGraph.sup_adj] using hxy
  rcases hdec _ _ hnext with hF | hM
  · have hd := dist_le_half_of_even_cycle_factor G F hFG hdeg r hlen
      (((p.take r).transfer F hprefix).concat hF)
    have he := geodesic_dist_getVert p hp 0 (r+1) (by omega) (by omega)
    have he' : G.dist u (p.getVert (r+1)) = r+1 := by
      simpa [Nat.dist_eq_sub_of_le (Nat.zero_le (r+1))] using he
    omega
  · exact hM

#print axioms geodesic_even_factor_prefix_length_le_half
#print axioms geodesic_after_half_factor_prefix_uses_complement
end GillibertGeodesicDeletion
