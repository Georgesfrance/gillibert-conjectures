import PreservedComponentBridge
import RotatableHexagonGeodesicGeometry

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem minimum_bad_shared_half_hexagon_long_uncrossing
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ x, G.degree x=3)
    {u v w y z t : V} (p : G.Walk u v) (hp : p.length=G.dist u v) (hL : 4≤p.length)
    (hmin : ∀ {a b} (r : G.Walk a b), r.length=G.dist a b → r.length<p.length →
      (G.induce {s | s∉r.support}).Connected)
    (q : G.Walk (p.getVert 2) w) (hq : q.length=G.dist (p.getVert 2) w)
    (hlen : q.length=p.length) (hq1 : q.getVert 1=p.getVert 3)
    (htail : ∀ j, 2≤j → j≤q.length → q.getVert j∉p.support)
    (hbadQ : ¬ (G.induce {s | s∉q.support}).Connected)
    (hy : y∉p.support) (hz : z∉p.support) (hq2 : q.getVert 2∉p.support)
    (hseparate : ¬ (G.induce {s | s∉p.support}).Reachable ⟨y,hy⟩ ⟨z,hz⟩)
    (hz2 : (G.induce {s | s∉p.support}).Reachable ⟨z,hz⟩ ⟨q.getVert 2,hq2⟩)
    (ht : t∉q.support) (hadjt : G.Adj (p.getVert 2) t) (hneq : p.getVert 1≠t)
    (himage : ∃ h4 : p.getVert 4∉q.support,
      (G.induce {s | s∉q.support}).Reachable ⟨p.getVert 4,h4⟩ ⟨t,ht⟩) : False := by
  classical
  have hsep2 : ¬ (G.induce {s | s∉p.support}).Reachable ⟨y,hy⟩ ⟨q.getVert 2,hq2⟩ :=
    fun h => hseparate (h.trans hz2.symm)
  have hkeep := outside_component_avoids_walk_after_removed_prefix G p hy q 2 (by omega)
    (by
      intro j hj
      have hh : j=0 ∨ j=1 := by omega
      rcases hh with rfl | rfl
      · simpa only [Walk.getVert_zero] using p.getVert_mem_support 2
      · simpa only [hq1] using p.getVert_mem_support 3)
    htail hsep2
  have hprefix : ∀ k, k≤1 → p.getVert k∉q.support := by
    intro k hk
    exact geodesic_vertex_survives_walk_with_only_two_shared_vertices p hp (by omega)
      q hq1 htail k (by omega) (by omega) (by omega)
  have hsuffix : ∀ k, 4≤k → k≤p.length → p.getVert k∉q.support := by
    intro k hk hkl
    exact geodesic_vertex_survives_walk_with_only_two_shared_vertices p hp (by omega)
      q hq1 htail k hkl (by omega) (by omega)
  have h14 := preserved_component_bridges_prefix_and_suffix G p hp (by omega) hmin hy q hkeep
    1 4 (by omega) (by omega) hprefix hsuffix
  have hminQ : ∀ {a b} (r : G.Walk a b), r.length=G.dist a b → r.length<q.length →
      (G.induce {s | s∉r.support}).Connected := by
    intro a b r hr hrl
    exact hmin r hr (by omega)
  have hadj1 : G.Adj (p.getVert 2) (p.getVert 1) :=
    (p.adj_getVert_succ (by omega : 1<p.length)).symm
  have hno := minimal_failed_deletion_neighbours_not_reachable G q hq (by omega)
    (hreg _) hminQ hbadQ hadj1 hadjt hneq (hprefix 1 (by omega)) ht
  obtain ⟨h4,himage⟩ := himage
  exact hno (h14.trans himage)

theorem minimum_bad_shared_half_hexagon_terminal_uncrossing
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ x, G.degree x=3)
    {u v w y z t a : V} (p : G.Walk u v) (hp : p.length=G.dist u v) (hL : 3≤p.length)
    (hmin : ∀ {b c} (r : G.Walk b c), r.length=G.dist b c → r.length<p.length →
      (G.induce {s | s∉r.support}).Connected)
    (q : G.Walk (p.getVert 2) w) (hq : q.length=G.dist (p.getVert 2) w)
    (hlen : q.length=p.length) (hq1 : q.getVert 1=p.getVert 3)
    (htail : ∀ j, 2≤j → j≤q.length → q.getVert j∉p.support)
    (hbadQ : ¬ (G.induce {s | s∉q.support}).Connected)
    (hy : y∉p.support) (hz : z∉p.support) (hq2 : q.getVert 2∉p.support)
    (huy : G.Adj u y)
    (hseparate : ¬ (G.induce {s | s∉p.support}).Reachable ⟨y,hy⟩ ⟨z,hz⟩)
    (hz2 : (G.induce {s | s∉p.support}).Reachable ⟨z,hz⟩ ⟨q.getVert 2,hq2⟩)
    (hallEnd : ∀ s, G.Adj v s → s∈p.support ∨ s=q.getVert 2 ∨ s=a)
    (ht : t∉q.support) (hadjt : G.Adj (p.getVert 2) t) (hneq : p.getVert 1≠t)
    (himage : ∃ ha : a∉q.support,
      (G.induce {s | s∉q.support}).Reachable ⟨a,ha⟩ ⟨t,ht⟩) : False := by
  classical
  have hsep2 : ¬ (G.induce {s | s∉p.support}).Reachable ⟨y,hy⟩ ⟨q.getVert 2,hq2⟩ :=
    fun h => hseparate (h.trans hz2.symm)
  have hkeep := outside_component_avoids_walk_after_removed_prefix G p hy q 2 (by omega)
    (by
      intro j hj
      have hh : j=0 ∨ j=1 := by omega
      rcases hh with rfl | rfl
      · simpa only [Walk.getVert_zero] using p.getVert_mem_support 2
      · simpa only [hq1] using p.getVert_mem_support 3)
    htail hsep2
  have hprefix : ∀ k, k≤1 → p.getVert k∉q.support := by
    intro k hk
    exact geodesic_vertex_survives_walk_with_only_two_shared_vertices p hp hL
      q hq1 htail k (by omega) (by omega) (by omega)
  have haB := outside_component_contains_other_final_neighbour G p hp (by omega) hmin
    hy hq2 hsep2 hallEnd
  have hyB := outsideReachSet_self G p y hy
  have hyQ := hkeep hyB
  have huQ : u∉q.support := by simpa only [Walk.getVert_zero] using hprefix 0 (by omega)
  have h01 := reachable_getVert_interval_in_induce p {s | s∉q.support} 0 1 (by omega) (by omega)
    (fun k _ hk => hprefix k hk)
  have h01' : (G.induce {s | s∉q.support}).Reachable ⟨u,huQ⟩ ⟨p.getVert 1,hprefix 1 (by omega)⟩ := by
    simpa only [Walk.getVert_zero] using h01
  have huyQ : (G.induce {s | s∉q.support}).Adj ⟨u,huQ⟩ ⟨y,hyQ⟩ := huy
  have hya := outsideReachSet_reachable_in_induce_of_subset G p y hy {s | s∉q.support} hkeep haB
  have hminQ : ∀ {b c} (r : G.Walk b c), r.length=G.dist b c → r.length<q.length →
      (G.induce {s | s∉r.support}).Connected := by
    intro b c r hr hrl
    exact hmin r hr (by omega)
  have hadj1 : G.Adj (p.getVert 2) (p.getVert 1) :=
    (p.adj_getVert_succ (by omega : 1<p.length)).symm
  have hno := minimal_failed_deletion_neighbours_not_reachable G q hq (by omega)
    (hreg _) hminQ hbadQ hadj1 hadjt hneq (hprefix 1 (by omega)) ht
  obtain ⟨ha,himage⟩ := himage
  exact hno (h01'.symm.trans (huyQ.reachable.trans (hya.trans himage)))

#print axioms minimum_bad_shared_half_hexagon_long_uncrossing
#print axioms minimum_bad_shared_half_hexagon_terminal_uncrossing
end GillibertGeodesicDeletion
