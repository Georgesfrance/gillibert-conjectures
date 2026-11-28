import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A geodesic from an interior point of another geodesic reaches its
endpoint at precisely the remaining path distance. -/
theorem geodesic_endpoint_contact_time
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : a ≤ p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t ≤ q.length) (hcontact : q.getVert t=v) :
    a+t=p.length := by
  have hqdist := geodesic_dist_getVert q hq 0 t (by omega) ht
  have hpdist := geodesic_dist_getVert p hp a p.length ha (by omega)
  have hqd : G.dist (p.getVert a) v=t := by simpa [hcontact,Nat.dist_zero_left] using hqdist
  have hpd : G.dist (p.getVert a) v=p.length-a := by
    simpa only [Walk.getVert_length,Nat.dist_eq_sub_of_le ha] using hpdist
  omega

/-- After a shortest walk from an interior point reaches the far endpoint,
it can never hit the original geodesic again. -/
theorem geodesic_no_return_after_endpoint_contact
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : a < p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t ≤ q.length) (hcontact : q.getVert t=v)
    (j : ℕ) (htj : t < j) (hjq : j ≤ q.length) :
    q.getVert j ∉ p.support := by
  intro hmem
  obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have htime := geodesic_endpoint_contact_time p hp a (by omega) q hq t ht hcontact
  have hqstart := geodesic_dist_getVert q hq 0 j (by omega) hjq
  have hpstart := geodesic_dist_getVert p hp a k (by omega) hkle
  have hqsd : G.dist (p.getVert a) (p.getVert k)=j := by
    simpa only [Walk.getVert_zero,← hk,Nat.dist_zero_left] using hqstart
  have hjdist : j=Nat.dist a k := hqsd.symm.trans hpstart
  have hqafter := geodesic_dist_getVert q hq t j ht hjq
  have hpend := geodesic_dist_getVert p hp p.length k (by omega) hkle
  have hdistlk : Nat.dist p.length k=p.length-k := by rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hkle]
  have hqa : G.dist v (p.getVert k)=j-t := by
    simpa only [hcontact,← hk,Nat.dist_eq_sub_of_le (Nat.le_of_lt htj)] using hqafter
  have hpe : G.dist v (p.getVert k)=p.length-k := by
    simpa only [Walk.getVert_length,hdistlk] using hpend
  have hdiff : j-t=p.length-k := hqa.symm.trans hpe
  by_cases hak : a ≤ k
  · rw [Nat.dist_eq_sub_of_le hak] at hjdist
    omega
  · have hka : k ≤ a := by omega
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hka] at hjdist
    omega

/-- The corner separator used by endpoint-return uncrossing: splice the
initial segment of p to q, stopping one step before its endpoint contact. -/
def endpointReturnPrefix {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (a : ℕ) (q : G.Walk (p.getVert a) w) (t : ℕ) :
    G.Walk u (q.getVert (t-1)) := (p.take a).append (q.take (t-1))

theorem endpointReturnPrefix_geodesic
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : a < p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t ≤ q.length) (hcontact : q.getVert t=v) :
    (endpointReturnPrefix p a q t).length+1=p.length ∧
    (endpointReturnPrefix p a q t).length=G.dist u (q.getVert (t-1)) := by
  have htime := geodesic_endpoint_contact_time p hp a (by omega) q hq t ht hcontact
  have htpos : 0 < t := by omega
  have hlen : (endpointReturnPrefix p a q t).length+1=p.length := by
    simp only [endpointReturnPrefix,Walk.length_append,Walk.take_length,
      Nat.min_eq_left (by omega : a ≤ p.length),Nat.min_eq_left (by omega : t-1 ≤ q.length)]
    omega
  have hedge : G.Adj (q.getVert (t-1)) v := by
    have hh := q.adj_getVert_succ (by omega : t-1 < q.length)
    simpa only [show t-1+1=t by omega,hcontact] using hh
  let R := endpointReturnPrefix p a q t
  have hlong : (R.concat hedge).length=G.dist u v := by
    rw [Walk.length_concat]
    exact hlen.trans hp
  exact ⟨hlen,SimpleGraph.length_eq_dist_of_subwalk hlong (R.isSubwalk_concat hedge)⟩

#print axioms geodesic_no_return_after_endpoint_contact
#print axioms endpointReturnPrefix_geodesic
end GillibertGeodesicDeletion
