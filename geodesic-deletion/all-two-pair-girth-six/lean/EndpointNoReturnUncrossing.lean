import PreservedComponentBridge

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A surviving prefix connects to any member of a component preserved
by the second deletion. No group action or cycle structure is assumed. -/
theorem preserved_component_connects_prefix_to_member
    {V : Type*} (G : SimpleGraph V) {u v a b y z : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hpos : 0<p.length)
    (hmin : ∀ {x t} (r : G.Walk x t), r.length=G.dist x t → r.length<p.length →
      (G.induce {s | s∉r.support}).Connected)
    (hy : y∉p.support) (q : G.Walk a b)
    (hkeep : outsideReachSet G p y hy ⊆ {s | s∉q.support})
    (i : ℕ) (hi : i≤p.length)
    (hprefix : ∀ (k : ℕ), k ≤ i → p.getVert k ∉ q.support)
    (hzB : z∈outsideReachSet G p y hy) :
    (G.induce {s | s∉q.support}).Reachable
      ⟨p.getVert i,hprefix i (by omega)⟩ ⟨z,hkeep hzB⟩ := by
  obtain ⟨e,he,hue,hye⟩ := minimal_failed_deletion_component_touches_endpoint p hp hpos hmin hy
  have heB : e∈outsideReachSet G p y hy := ⟨he,hye⟩
  have hyeQ := outsideReachSet_reachable_in_induce_of_subset G p y hy {s | s∉q.support} hkeep heB
  have hyzQ := outsideReachSet_reachable_in_induce_of_subset G p y hy {s | s∉q.support} hkeep hzB
  have huQ : u∉q.support := by simpa only [Walk.getVert_zero] using hprefix 0 (by omega)
  have hedge : (G.induce {s | s∉q.support}).Adj ⟨u,huQ⟩ ⟨e,hkeep heB⟩ := hue
  have hbridge := hedge.reachable.trans (hyeQ.symm.trans hyzQ)
  have hleft := reachable_getVert_interval_in_induce p {s | s∉q.support} 0 i
    (by omega) hi (fun k _ hki => hprefix k hki)
  have hleft' : (G.induce {s | s∉q.support}).Reachable
      ⟨u,huQ⟩ ⟨p.getVert i,hprefix i (by omega)⟩ := by
    simpa only [Walk.getVert_zero] using hleft
  exact hleft'.symm.trans hbridge

/-- A minimum bad geodesic cannot have an equally long bad geodesic
departing from its last endpoint and never returning. -/
theorem minimum_bad_geodesics_cannot_leave_endpoint_without_return
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ x,G.degree x=3)
    {u v w : V} (p : G.Walk u v) (hp : p.length=G.dist u v) (hpos : 0<p.length)
    (hmin : ∀ {x z} (r : G.Walk x z), r.length=G.dist x z → r.length<p.length →
      (G.induce {s | s∉r.support}).Connected)
    (hbadP : ¬ (G.induce {s | s∉p.support}).Connected)
    (q : G.Walk v w) (hq : q.length=G.dist v w) (hlen : q.length=p.length)
    (hout : ∀ j,1≤j → j≤q.length → q.getVert j∉p.support)
    (hbadQ : ¬ (G.induce {s | s∉q.support}).Connected) : False := by
  classical
  have hq1 := hout 1 (by omega) (by omega)
  obtain ⟨y,hy,hno⟩ : ∃ y,∃ hy : y∉p.support,
      ¬ (G.induce {s | s∉p.support}).Reachable ⟨q.getVert 1,hq1⟩ ⟨y,hy⟩ := by
    by_contra hh
    push Not at hh
    apply hbadP
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    exact ⟨⟨q.getVert 1,hq1⟩,fun z => hh z.val z.property⟩
  have hkeep : outsideReachSet G p y hy ⊆ {s | s∉q.support} := by
    have hpre : ∀ j, j < 1 → q.getVert j ∈ p.support := by
      intro j hj
      have hj0 : j=0 := by omega
      simpa only [hj0,Walk.getVert_zero] using p.end_mem_support
    exact outside_component_avoids_walk_after_removed_prefix G p hy q 1 (by omega)
      hpre hout (fun h => hno h.symm)
  have hPout : ∀ (k : ℕ), k < p.length → p.getVert k ∉ q.support := by
    intro k hk hm
    obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    by_cases hj0 : j=0
    · have he : p.getVert k=p.getVert p.length := by
        simpa only [hj0,Walk.getVert_zero,Walk.getVert_length] using hj.symm
      have hidx : k=p.length := (p.isPath_of_length_eq_dist hp).getVert_injOn
        (by omega : k ≤ p.length) (le_refl p.length) he
      omega
    · exact hout j (by omega) hjl (hj ▸ p.getVert_mem_support k)
  obtain ⟨e,heB,hve⟩ := outside_component_touches_final_endpoint G p hp hpos hmin hy
  have hreach := preserved_component_connects_prefix_to_member G p hp hpos hmin hy q hkeep
    (p.length-1) (by omega) (fun k hk => hPout k (by omega)) heB
  have hprev : G.Adj v (p.getVert (p.length-1)) := by
    have hh := (p.adj_getVert_succ (by omega : p.length-1<p.length)).symm
    simpa only [Nat.sub_add_cancel (by omega : 1≤p.length),Walk.getVert_length] using hh
  have hne : p.getVert (p.length-1)≠e := by
    intro he
    exact heB.choose (he ▸ p.getVert_mem_support (p.length-1))
  have hminQ : ∀ {x z} (r : G.Walk x z), r.length=G.dist x z → r.length<q.length →
      (G.induce {s | s∉r.support}).Connected := by
    intro x z r hr hrl
    exact hmin r hr (by omega)
  have hnot := minimal_failed_deletion_neighbours_not_reachable G q hq (by omega)
    (hreg v) hminQ hbadQ hprev hve hne
    (hPout (p.length-1) (by omega)) (hkeep heB)
  exact hnot hreach

#print axioms preserved_component_connects_prefix_to_member
#print axioms minimum_bad_geodesics_cannot_leave_endpoint_without_return
end GillibertGeodesicDeletion
