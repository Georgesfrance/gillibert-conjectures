import GeodesicEndpointReturnGeometry
namespace GillibertGeodesicDeletion
open SimpleGraph

theorem geodesic_first_endpoint_return_intersection
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : a < p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t ≤ q.length) (hcontact : q.getVert t=v)
    (hfirst : ∀ j, 0<j → j<t → q.getVert j ∉ p.support)
    (k : ℕ) (hk : k ≤ p.length) (hka : k≠a) (hkl : k≠p.length) :
    p.getVert k ∉ q.support := by
  intro hm
  obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hj0 : j=0
  · have he : p.getVert a=p.getVert k := by simpa [hj0] using hj
    have hd := geodesic_dist_getVert p hp a k (by omega) hk
    rw [he] at hd
    have hh : Nat.dist a k=0 := by simpa using hd.symm
    by_cases hak : a ≤ k
    · rw [Nat.dist_eq_sub_of_le hak] at hh; omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : k ≤ a)] at hh; omega
  by_cases hjt : j<t
  · exact hfirst j (by omega) hjt (hj ▸ p.getVert_mem_support k)
  by_cases hje : j=t
  · have he : p.getVert p.length=p.getVert k := by simpa [hje,hcontact] using hj
    have hd := geodesic_dist_getVert p hp p.length k (by omega) hk
    rw [he] at hd
    have hh : Nat.dist p.length k=0 := by simpa using hd.symm
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hk] at hh
    omega
  exact geodesic_no_return_after_endpoint_contact p hp a ha q hq t ht hcontact j
    (by omega) hjle (hj ▸ p.getVert_mem_support k)

/-- Any indexed interval whose vertices survive induces reachability. -/
theorem reachable_getVert_interval_in_induce
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (S : Set V) (l r : ℕ) (hlr : l ≤ r) (hr : r ≤ p.length)
    (hs : ∀ j, l ≤ j → j ≤ r → p.getVert j ∈ S) :
    (G.induce S).Reachable ⟨p.getVert l,hs l (by omega) hlr⟩
      ⟨p.getVert r,hs r hlr (by omega)⟩ := by
  induction r with
  | zero =>
    have hl : l=0 := by omega
    subst l
    exact Reachable.refl _
  | succ r ih =>
    by_cases he : l=r+1
    · subst l
      exact Reachable.refl _
    have hlr' : l≤r := by omega
    have hsub := ih hlr' (by omega) (fun j hj hjr => hs j hj (by omega))
    exact hsub.trans (Adj.reachable (p.adj_getVert_succ (by omega)))
/-- The near-endpoint witness in the first corner survives the crossing walk.
The only component input is that the crossing tail has left that corner. -/
theorem endpoint_neighbour_avoids_crossing_walk
    {V : Type*} {G : SimpleGraph V} {u v w x : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : 0<a) (haL : a<p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t≤q.length) (hcontact : q.getVert t=v)
    (A : Set V) (hxA : x∈A) (hxP : x∉p.support) (hux : G.Adj u x)
    (hafter : ∀ j, t<j → j≤q.length → q.getVert j∉A) : x∉q.support := by
  intro hm
  obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hj0 : j=0
  · apply hxP
    rw [←hj,hj0,Walk.getVert_zero]
    exact p.getVert_mem_support a
  by_cases hjt : j<t
  · have htime := geodesic_endpoint_contact_time p hp a (by omega) q hq t ht hcontact
    have hd := geodesic_dist_getVert q hq j t hjle ht
    have hdist : G.dist x v=t-j := by
      simpa only [hj,hcontact,Nat.dist_eq_sub_of_le (by omega : j≤t)] using hd
    have htri := hux.reachable.dist_triangle_left v
    have hshort : G.dist u x≤1 := by simpa using G.dist_le hux.toWalk
    rw [hdist,←hp] at htri
    omega
  by_cases hje : j=t
  · apply hxP
    rw [←hj,hje,hcontact]
    exact p.end_mem_support
  exact hafter j (by omega) hjle (hj ▸ hxA)
#print axioms endpoint_neighbour_avoids_crossing_walk
#print axioms reachable_getVert_interval_in_induce
#print axioms geodesic_first_endpoint_return_intersection
end GillibertGeodesicDeletion