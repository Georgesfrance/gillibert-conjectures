import ReversedEdgeGeodesics
import ComponentAvoidance
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Reversing a mutual first edge cannot preserve minimal badness if the
other cycle neighbours are joined outside the first path. This isolates
the square argument from any group, factor, or automorphism construction. -/
theorem minimum_bad_geodesics_cannot_reverse_cycle_edge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀x,G.degree x=3)
    {u v z y w : V} (p:G.Walk u v) (hp:p.length=G.dist u v) (hL:2≤p.length)
    (hmin : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < p.length →
      (G.induce {s|s∉r.support}).Connected)
    (hbadP:¬(G.induce {s|s∉p.support}).Connected)
    (q:G.Walk (p.getVert 1) w) (hq:q.length=G.dist (p.getVert 1) w)
    (hqlen:q.length=p.length) (hback:q.getVert 1=u)
    (hbadQ:¬(G.induce {s|s∉q.support}).Connected)
    (hy:y∉p.support) (hz:z∉p.support)
    (huy:G.Adj u y) (hyz:G.Adj y z) (hvz:G.Adj (p.getVert 1) z)
    (hneq:q.getVert 2≠y) : False := by
  classical
  have hQout : ∀j,2≤j→j≤q.length→q.getVert j∉p.support :=
    fun j hj hjq => geodesic_no_return_after_reversed_initial_edge p hp (by omega)
      q hq hback j hj hjq
  have hPout : ∀k,2≤k→k≤p.length→p.getVert k∉q.support := by
    intro k hk hkp hm
    obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    by_cases hj0:j=0
    · have he : p.getVert 1=p.getVert k := by simpa [hj0] using hj
      have hd := geodesic_dist_getVert p hp 1 k (by omega) hkp
      rw [he] at hd
      simp only [SimpleGraph.dist_self] at hd
      rw [Nat.dist_eq_sub_of_le (by omega : 1≤k)] at hd
      omega
    by_cases hj1:j=1
    · have he : u=p.getVert k := by simpa [hj1,hback] using hj
      have hd := geodesic_dist_getVert p hp 0 k (by omega) hkp
      have he' : p.getVert 0=p.getVert k := by simpa using he
      rw [he'] at hd
      simp only [SimpleGraph.dist_self,Nat.dist_zero_left] at hd
      omega
    exact hQout j (by omega) hjle (hj ▸ p.getVert_mem_support k)
  have hq2 := hQout 2 (by omega) (by omega)
  have huq2:G.Adj u (q.getVert 2) := by
    simpa only [hback] using q.adj_getVert_succ (by omega : 1<q.length)
  have hnoP := minimal_failed_deletion_neighbours_not_reachable G p hp (by omega)
    (hreg u) hmin hbadP huy huq2 hneq.symm hy hq2
  let A := outsideReachSet G p y hy
  have hyA : y∈A := outsideReachSet_self G p y hy
  have hzA : z∈A := outsideReachSet_adj_closed G p y hy hyA hz hyz
  have hAT : A⊆{s|s∉q.support} := by
    intro s hs hm
    obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have hsP:s∉p.support := hs.choose
    by_cases hj0:j=0
    · exact hsP (by rw [←hj,hj0,Walk.getVert_zero]; exact p.getVert_mem_support 1)
    by_cases hj1:j=1
    · exact hsP (by rw [←hj,hj1,hback]; exact p.start_mem_support)
    have hreach := reachable_getVert_interval_in_induce q {s|s∉p.support} 2 j
      (by omega) hjle (fun k hk hkj => hQout k hk (by omega))
    obtain ⟨_,hys⟩ := hs
    have hys' : (G.induce {s|s∉p.support}).Reachable ⟨y,hy⟩ ⟨q.getVert j,hQout j (by omega) hjle⟩ := by
      simpa only [hj] using hys
    exact hnoP (hys'.trans hreach.symm)
  have hpr : p.reverse.length=G.dist v u := by simpa [SimpleGraph.dist_comm] using hp
  have hminR : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < p.reverse.length →
      (G.induce {s|s∉r.support}).Connected := by
    intro a b r hr hrl
    exact hmin r hr (by simpa using hrl)
  have hyR : y∉p.reverse.support := by simpa using hy
  obtain ⟨e,heR,hve,hyeR⟩ := minimal_failed_deletion_component_touches_endpoint p.reverse hpr
    (by simpa using (show 0<p.length by omega)) hminR hyR
  have heP : e∉p.support := by simpa using heR
  have hye : (G.induce {s|s∉p.support}).Reachable ⟨y,hy⟩ ⟨e,heP⟩ := by
    let φ : (G.induce {s|s∉p.reverse.support}) →g (G.induce {s|s∉p.support}) :=
      { toFun:=fun s=>⟨s.val,by intro hh; exact s.property (by simpa using hh)⟩,
        map_rel' := by intro a b h; exact h }
    exact hyeR.map φ
  have heA : e∈A := ⟨heP,hye⟩
  have hyeQ := outsideReachSet_reachable_in_induce_of_subset G p y hy {s|s∉q.support} hAT heA
  have hyzQ := outsideReachSet_reachable_in_induce_of_subset G p y hy {s|s∉q.support} hAT hzA
  have htail := reachable_getVert_interval_in_induce p {s|s∉q.support} 2 p.length
    hL (by omega) (fun k hk hkp=>hPout k hk hkp)
  have hvQ : v∉q.support := by
    simpa only [Walk.getVert_length] using hPout p.length hL (by omega)
  have htail' : (G.induce {s|s∉q.support}).Reachable ⟨p.getVert 2,hPout 2 (by omega) hL⟩
      ⟨v,hvQ⟩ := by
    simpa only [Walk.getVert_length] using htail
  have hedge : (G.induce {s|s∉q.support}).Adj ⟨v,hvQ⟩ ⟨e,hAT heA⟩ := hve
  have hP2z := htail'.trans (hedge.reachable.trans (hyeQ.symm.trans hyzQ))
  have hminQ : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < q.length →
      (G.induce {s|s∉r.support}).Connected := by
    intro a b r hr hrl
    exact hmin r hr (by omega)
  have hP2zNe : p.getVert 2≠z := by intro hh; exact hz (hh ▸ p.getVert_mem_support 2)
  have hnoQ := minimal_failed_deletion_neighbours_not_reachable G q hq (by omega)
    (hreg _) hminQ hbadQ (p.adj_getVert_succ (by omega : 1<p.length)) hvz hP2zNe
      (hPout 2 (by omega) hL) (hAT hzA)
  exact hnoQ hP2z

#print axioms minimum_bad_geodesics_cannot_reverse_cycle_edge
end GillibertGeodesicDeletion