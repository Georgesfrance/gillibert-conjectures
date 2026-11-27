import EndpointReturnCornerTools
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Endpoint-return uncrossing with the three component facts exposed.
These are precisely the facts supplied by minimal badness at the two
endpoints and by connectivity after returning the first endpoint. -/
theorem shorter_bad_geodesic_of_endpoint_return_components
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : 0<a) (haL : a<p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht2 : 2≤t) (ht : t<q.length) (hcontact : q.getVert t=v)
    (hfirst : ∀ j,0<j→j<t→q.getVert j∉p.support)
    (hdeg : G.degree v=3)
    (hq1 : q.getVert 1∉p.support)
    (hqn : q.getVert (t+1)∉p.support)
    (hp0 : p.getVert 0∉q.support)
    (hpn : p.getVert (a+1)∉q.support)
    (hnoP : ¬(G.induce {z|z∉p.support}).Reachable ⟨q.getVert 1,hq1⟩ ⟨q.getVert (t+1),hqn⟩)
    (hnoQ : ¬(G.induce {z|z∉q.support}).Reachable ⟨p.getVert 0,hp0⟩ ⟨p.getVert (a+1),hpn⟩)
    (hA0 : ∃x, ∃hx:x∉p.support, G.Adj u x ∧
      (G.induce {z|z∉p.support}).Reachable ⟨q.getVert 1,hq1⟩ ⟨x,hx⟩) :
    (endpointReturnPrefix p a q t).length<p.length ∧
    (endpointReturnPrefix p a q t).length=G.dist u (q.getVert (t-1)) ∧
    ¬(G.induce {z|z∉(endpointReturnPrefix p a q t).support}).Connected := by
  classical
  let A := outsideReachSet G p (q.getVert 1) hq1
  let C := outsideReachSet G q (p.getVert 0) hp0
  have hAP : ∀x∈A,x∉p.support := fun x hx => hx.choose
  have hCQ : ∀x∈C,x∉q.support := fun x hx => hx.choose
  have hAc : ∀⦃x y⦄,x∈A→y∉p.support→G.Adj x y→y∈A :=
    fun _ _ hx hy he => outsideReachSet_adj_closed G p _ hq1 hx hy he
  have hCc : ∀⦃x y⦄,x∈C→y∉q.support→G.Adj x y→y∈C :=
    fun _ _ hx hy he => outsideReachSet_adj_closed G q _ hp0 hx hy he
  have hPmiddle : ∀k,a<k→k<p.length→p.getVert k∉C := by
    intro k hak hk
    have hkQ := geodesic_first_endpoint_return_intersection p hp a haL q hq t
      (by omega) hcontact hfirst k (by omega) (by omega) (by omega)
    apply not_mem_outsideReachSet_of_reachable_to_forbidden G q _ _ _ hp0 hpn hkQ hnoQ
    exact reachable_getVert_interval_in_induce p {z|z∉q.support} (a+1) k
      (by omega) (by omega) (fun j hj hjk =>
        geodesic_first_endpoint_return_intersection p hp a haL q hq t (by omega)
          hcontact hfirst j (by omega) (by omega) (by omega))
  have hQtail : ∀j,t<j→j≤q.length→q.getVert j∉A := by
    intro j htj hj
    have hjP := geodesic_no_return_after_endpoint_contact p hp a haL q hq t
      (by omega) hcontact j htj hj
    apply not_mem_outsideReachSet_of_reachable_to_forbidden G p _ _ _ hq1 hqn hjP hnoP
    exact reachable_getVert_interval_in_induce q {z|z∉p.support} (t+1) j
      (by omega) hj (fun k htk hkj =>
        geodesic_no_return_after_endpoint_contact p hp a haL q hq t (by omega)
          hcontact k (by omega) (by omega))
  have hne : ∃x,x∈A∩C := by
    obtain ⟨x,hxP,hux,hxA⟩ := hA0
    have hxA' : x∈A := ⟨hxP,hxA⟩
    have hxQ := endpoint_neighbour_avoids_crossing_walk p hp a ha haL q hq t
      (by omega) hcontact A hxA' hxP hux hQtail
    refine ⟨x,hxA',hxQ,?_⟩
    apply Adj.reachable
    change G.Adj (p.getVert 0) x
    simpa only [Walk.getVert_zero] using hux
  have htime := geodesic_endpoint_contact_time p hp a (by omega) q hq t (by omega) hcontact
  have hprevP : G.Adj v (p.getVert (p.length-1)) := by
    have hh := p.adj_getVert_succ (by omega : p.length-1<p.length)
    simpa only [show p.length-1+1=p.length by omega,Walk.getVert_length] using hh.symm
  have hprevQ : G.Adj v (q.getVert (t-1)) := by
    have hh := q.adj_getVert_succ (by omega : t-1<q.length)
    simpa only [show t-1+1=t by omega,hcontact] using hh.symm
  have hnextQ : G.Adj v (q.getVert (t+1)) := by
    simpa only [hcontact] using q.adj_getVert_succ ht
  have hprevOut : q.getVert (t-1)∉p.support := hfirst _ (by omega) (by omega)
  have hneQ : q.getVert (t-1)≠q.getVert (t+1) := by
    intro he
    have hd := geodesic_dist_getVert q hq (t-1) (t+1) (by omega) (by omega)
    rw [he] at hd
    simp only [SimpleGraph.dist_self] at hd
    rw [Nat.dist_eq_sub_of_le (by omega : t-1≤t+1)] at hd
    omega
  obtain ⟨c,hvc,hcp,hcn,hall⟩ := even_third_neighbour_of_degree_three G v _ _ hdeg
    hprevQ hnextQ hneQ
  have hcP : c=p.getVert (p.length-1) := by
    rcases hall _ hprevP with he|he|he
    · exact False.elim (hprevOut (he ▸ p.getVert_mem_support _))
    · exact False.elim (hqn (he ▸ p.getVert_mem_support _))
    · exact he.symm
  have hend : ∀x,x∈A∩C→¬G.Adj x v := by
    intro x hx hxv
    rcases hall x hxv.symm with he|he|he
    · exact hCQ x hx.2 (he ▸ q.getVert_mem_support _)
    · exact hQtail (t+1) (by omega) (by omega) (he ▸ hx.1)
    · have hxP : x=p.getVert (p.length-1) := he.trans hcP
      by_cases heq : p.length-1=a
      · exact hCQ x hx.2 (by rw [hxP,heq]; exact q.start_mem_support)
      · exact hPmiddle (p.length-1) (by omega) (by omega) (hxP ▸ hx.2)
  exact shorter_bad_geodesic_of_endpoint_return_corner p hp a haL q hq t (by omega)
    hcontact hfirst A C hAP hCQ hne hAc hCc hPmiddle hQtail hend

#print axioms shorter_bad_geodesic_of_endpoint_return_components
end GillibertGeodesicDeletion