import ReversedPrefixGeodesics
import ComponentAvoidance
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Reversing a whole initial arc is incompatible with minimum badness
when the unused source neighbours are joined through the surviving residual
arc and the reflected tail enters the opposite source component. All
residual reachability and exact prefix geometry are exposed as hypotheses. -/
theorem minimum_bad_geodesics_cannot_reverse_initial_arc
    {V : Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (hreg:∀x,G.degree x=3)
    {u v w y z:V} (p:G.Walk u v) (hp:p.length=G.dist u v)
    (n:ℕ) (hn:0<n) (hnL:n<p.length)
    (hmin:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < p.length →
      (G.induce {s|s∉r.support}).Connected)
    (hbadP:¬(G.induce {s|s∉p.support}).Connected)
    (q:G.Walk (p.getVert n) w) (hq:q.length=G.dist (p.getVert n) w)
    (hqlen:q.length=p.length)
    (hrev:∀i,i≤n→q.getVert i=p.getVert (n-i))
    (hbadQ:¬(G.induce {s|s∉q.support}).Connected)
    (hy:y∉p.support) (hz:z∉p.support)
    (huy:G.Adj u y) (hpnz:G.Adj (p.getVert n) z)
    (hyz:(G.induce {s|s∉p.support}).Reachable ⟨y,hy⟩ ⟨z,hz⟩)
    (hneq:q.getVert (n+1)≠y) : False := by
  classical
  have hback:q.getVert n=u:=by simpa only [Nat.sub_self,Walk.getVert_zero] using hrev n (by omega)
  have hQout:∀j,n<j→j≤q.length→q.getVert j∉p.support :=
    fun j hj hjq=>geodesic_no_return_after_reversed_prefix p hp n hn (by omega)
      q hq (by omega) hback j hj hjq
  have hPout:∀k,n<k→k≤p.length→p.getVert k∉q.support :=
    fun k hk hkp=>geodesic_after_prefix_not_mem_reversing_path p hp n hn (by omega)
      q hq (by omega) hrev k hk hkp
  have hqn:=hQout (n+1) (by omega) (by omega)
  have huqn:G.Adj u (q.getVert (n+1)):=by
    simpa only [hback] using q.adj_getVert_succ (by omega : n<q.length)
  have hnoP:=minimal_failed_deletion_neighbours_not_reachable G p hp (by omega)
    (hreg u) hmin hbadP huy huqn hneq.symm hy hqn
  let A:=outsideReachSet G p y hy
  have hyA:y∈A:=outsideReachSet_self G p y hy
  have hzA:z∈A:=⟨hz,hyz⟩
  have hAT:A⊆{s|s∉q.support} := by
    intro s hs hm
    obtain ⟨j,hj,hjle⟩:=Walk.mem_support_iff_exists_getVert.mp hm
    have hsP:s∉p.support:=hs.choose
    by_cases hjn:j≤n
    · apply hsP
      rw [←hj,hrev j hjn]
      exact p.getVert_mem_support (n-j)
    have hreach:=reachable_getVert_interval_in_induce q {s|s∉p.support} (n+1) j
      (by omega) hjle (fun k hnk hkj=>hQout k (by omega) (by omega))
    obtain ⟨_,hys⟩:=hs
    have hys':(G.induce {s|s∉p.support}).Reachable ⟨y,hy⟩ ⟨q.getVert j,hQout j (by omega) hjle⟩ := by
      simpa only [hj] using hys
    exact hnoP (hys'.trans hreach.symm)
  have hpr:p.reverse.length=G.dist v u:=by simpa [SimpleGraph.dist_comm] using hp
  have hminR:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < p.reverse.length →
      (G.induce {s|s∉r.support}).Connected := by
    intro a b r hr hrl
    exact hmin r hr (by simpa using hrl)
  have hyR:y∉p.reverse.support:=by simpa using hy
  obtain ⟨e,heR,hve,hyeR⟩:=minimal_failed_deletion_component_touches_endpoint p.reverse hpr
    (by simp; omega) hminR hyR
  have heP:e∉p.support:=by simpa using heR
  have hye:(G.induce {s|s∉p.support}).Reachable ⟨y,hy⟩ ⟨e,heP⟩ := by
    let φ:(G.induce {s|s∉p.reverse.support}) →g (G.induce {s|s∉p.support}) :=
      { toFun:=fun s=>⟨s.val,by intro hh; exact s.property (by simpa using hh)⟩,
        map_rel' := by intro a b h; exact h }
    exact hyeR.map φ
  have heA:e∈A:=⟨heP,hye⟩
  have hyeQ:=outsideReachSet_reachable_in_induce_of_subset G p y hy {s|s∉q.support} hAT heA
  have hyzQ:=outsideReachSet_reachable_in_induce_of_subset G p y hy {s|s∉q.support} hAT hzA
  have htail:=reachable_getVert_interval_in_induce p {s|s∉q.support} (n+1) p.length
    (by omega) (by omega) (fun k hnk hkp=>hPout k (by omega) hkp)
  have hvQ:v∉q.support:=by simpa only [Walk.getVert_length] using hPout p.length hnL (by omega)
  have htail':(G.induce {s|s∉q.support}).Reachable ⟨p.getVert (n+1),hPout (n+1) (by omega) (by omega)⟩
      ⟨v,hvQ⟩:=by simpa only [Walk.getVert_length] using htail
  have hedge:(G.induce {s|s∉q.support}).Adj ⟨v,hvQ⟩ ⟨e,hAT heA⟩:=hve
  have hPnz:=htail'.trans (hedge.reachable.trans (hyeQ.symm.trans hyzQ))
  have hminQ:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < q.length →
      (G.induce {s|s∉r.support}).Connected := by
    intro a b r hr hrl
    exact hmin r hr (by omega)
  have hPnzNe:p.getVert (n+1)≠z:=by intro hh; exact hz (hh ▸ p.getVert_mem_support (n+1))
  have hnoQ:=minimal_failed_deletion_neighbours_not_reachable G q hq (by omega)
    (hreg _) hminQ hbadQ (p.adj_getVert_succ hnL) hpnz hPnzNe
      (hPout (n+1) (by omega) (by omega)) (hAT hzA)
  exact hnoQ hPnz

#print axioms minimum_bad_geodesics_cannot_reverse_initial_arc
end GillibertGeodesicDeletion