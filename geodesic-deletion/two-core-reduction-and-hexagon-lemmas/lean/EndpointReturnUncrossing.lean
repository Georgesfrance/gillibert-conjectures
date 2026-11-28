import EndpointReturnComponents
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Two shortest bad geodesics cannot first cross from an interior vertex
of one to its far endpoint. This is an endpoint-return statement only. -/
theorem minimum_bad_geodesics_cannot_first_return_at_endpoint
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (hreg : ∀x,G.degree x=3)
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z|z∉r.support}).Connected)
    (hbadP : ¬(G.induce {z|z∉p.support}).Connected)
    (a : ℕ) (ha : 0<a) (haL : a<p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (hlen : q.length=p.length)
    (hbadQ : ¬(G.induce {z|z∉q.support}).Connected)
    (hq1 : q.getVert 1∉p.support)
    (t : ℕ) (ht : t≤q.length) (hcontact : q.getVert t=v)
    (hfirst : ∀j,0<j→j<t→q.getVert j∉p.support) : False := by
  classical
  have htime := geodesic_endpoint_contact_time p hp a (by omega) q hq t ht hcontact
  have ht2 : 2≤t := by
    by_contra hh
    have he : t=1 := by omega
    exact hq1 (by rw [←he,hcontact]; exact p.end_mem_support)
  have htlt : t<q.length := by omega
  have hpPos : 0<p.length := by omega
  have hqPos : 0<q.length := by omega
  have hqn := geodesic_no_return_after_endpoint_contact p hp a haL q hq t ht
    hcontact (t+1) (by omega) (by omega)
  have hp0 := geodesic_first_endpoint_return_intersection p hp a haL q hq t ht
    hcontact hfirst 0 (by omega) (by omega) (by omega)
  have hpn := geodesic_first_endpoint_return_intersection p hp a haL q hq t ht
    hcontact hfirst (a+1) (by omega) (by omega) (by omega)
  have hpp := geodesic_first_endpoint_return_intersection p hp a haL q hq t ht
    hcontact hfirst (a-1) (by omega) (by omega) (by omega)
  have hqp : q.getVert (t-1)∉p.support := hfirst _ (by omega) (by omega)
  have hminQ : ∀ {x y} (r : G.Walk x y),  r.length=G.dist x y → r.length<q.length →
      (G.induce {z|z∉r.support}).Connected := by
    intro x y r hr hrl
    exact hmin r hr (by omega)
  have hppn : p.getVert (a-1)≠p.getVert (a+1) := by
    intro he
    have hd := geodesic_dist_getVert p hp (a-1) (a+1) (by omega) (by omega)
    rw [he] at hd
    simp only [SimpleGraph.dist_self] at hd
    rw [Nat.dist_eq_sub_of_le (by omega : a-1≤a+1)] at hd
    omega
  have hqpn : q.getVert (t-1)≠q.getVert (t+1) := by
    intro he
    have hd := geodesic_dist_getVert q hq (t-1) (t+1) (by omega) (by omega)
    rw [he] at hd
    simp only [SimpleGraph.dist_self] at hd
    rw [Nat.dist_eq_sub_of_le (by omega : t-1≤t+1)] at hd
    omega
  have hpap : G.Adj (p.getVert a) (p.getVert (a-1)) := by
    have he := p.adj_getVert_succ (by omega : a-1<p.length)
    simpa only [show a-1+1=a by omega] using he.symm
  have hpan : G.Adj (p.getVert a) (p.getVert (a+1)) := p.adj_getVert_succ haL
  have hnoQlocal := minimal_failed_deletion_neighbours_not_reachable G q hq hqPos
    (hreg _) hminQ hbadQ hpap hpan hppn hpp hpn
  have hleft := reachable_getVert_interval_in_induce p {z|z∉q.support} 0 (a-1)
    (by omega) (by omega) (fun k hk hka =>
      geodesic_first_endpoint_return_intersection p hp a haL q hq t ht hcontact hfirst
        k (by omega) (by omega) (by omega))
  have hnoQ : ¬(G.induce {z|z∉q.support}).Reachable ⟨p.getVert 0,hp0⟩ ⟨p.getVert (a+1),hpn⟩ := by
    intro hh
    exact hnoQlocal (hleft.symm.trans hh)
  have hpr : p.reverse.length=G.dist v u := by simpa [SimpleGraph.dist_comm] using hp
  have hminR : ∀ {x y} (r : G.Walk x y),  r.length=G.dist x y → r.length<p.reverse.length →
      (G.induce {z|z∉r.support}).Connected := by
    intro x y r hr hrl
    exact hmin r hr (by simpa using hrl)
  have hrevSet : {z|z∉p.reverse.support}={z|z∉p.support} := by
    ext z
    simp
  have hbadR : ¬(G.induce {z|z∉p.reverse.support}).Connected := by
    rw [hrevSet]
    exact hbadP
  have hqpR : q.getVert (t-1)∉p.reverse.support := by simpa using hqp
  have hqnR : q.getVert (t+1)∉p.reverse.support := by simpa using hqn
  have hvqp : G.Adj v (q.getVert (t-1)) := by
    have he := q.adj_getVert_succ (by omega : t-1<q.length)
    simpa only [show t-1+1=t by omega,hcontact] using he.symm
  have hvqn : G.Adj v (q.getVert (t+1)) := by simpa only [hcontact] using q.adj_getVert_succ htlt
  have hnoPlocal := minimal_failed_deletion_neighbours_not_reachable G p.reverse hpr
    (by simpa using hpPos) (hreg v) hminR hbadR hvqp hvqn hqpn hqpR hqnR
  have hnoPlocal' : ¬(G.induce {z|z∉p.support}).Reachable ⟨q.getVert (t-1),hqp⟩ ⟨q.getVert (t+1),hqn⟩ := by
    intro hh
    let φ : (G.induce {z|z∉p.support}) →g (G.induce {z|z∉p.reverse.support}) :=
      { toFun := fun z => ⟨z.val,by intro hz; exact z.property (by simpa using hz)⟩,
        map_rel' := by intro x y h; exact h }
    exact hnoPlocal (hh.map φ)
  have hprefix := reachable_getVert_interval_in_induce q {z|z∉p.support} 1 (t-1)
    (by omega) (by omega) (fun k hk hkt => hfirst k (by omega) (by omega))
  have hnoP : ¬(G.induce {z|z∉p.support}).Reachable ⟨q.getVert 1,hq1⟩ ⟨q.getVert (t+1),hqn⟩ := by
    intro hh
    exact hnoPlocal' (hprefix.symm.trans hh)
  have hA0 := minimal_failed_deletion_component_touches_endpoint p hp hpPos hmin hq1
  obtain ⟨hshort,hgeo,hbad⟩ := shorter_bad_geodesic_of_endpoint_return_components G p hp a ha haL
    q hq t ht2 htlt hcontact hfirst (hreg v) hq1 hqn hp0 hpn hnoP hnoQ hA0
  exact hbad (hmin _ hgeo hshort)

#print axioms minimum_bad_geodesics_cannot_first_return_at_endpoint
end GillibertGeodesicDeletion