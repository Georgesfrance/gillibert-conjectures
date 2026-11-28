import RotatedPrefixNoReturn

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A short-distance vertex can only occur in the corresponding short
prefix of an actual geodesic. -/
theorem outside_geodesic_of_distance_bound_and_prefix_inequalities
    {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v) (k : ℕ)
    (hd : G.dist u z≤k)
    (hne : ∀ i, i≤k → i≤p.length → z≠p.getVert i) : z∉p.support := by
  intro hm
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hh := geodesic_dist_getVert p hp 0 i (by omega) hil
  have he : G.dist u z=i := by
    simpa only [Walk.getVert_zero,hi,Nat.dist_zero_left] using hh
  exact hne i (by omega) hil hi.symm

/-- The third vertex shortcut excludes every subsequent return, even
though the first edge of the two walks may be shared. -/
theorem oriented_hexagon_tail_no_return_after_shared_edge
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hp2 : 2≤p.length)
    (q : G.Walk (p.getVert 2) w) (hq : q.length=G.dist (p.getVert 2) w)
    (hq3 : 3≤q.length) (h2 : q.getVert 2∉p.support) (h3 : q.getVert 3∉p.support)
    (hshortcut : G.dist u (q.getVert 3)≤1) :
    ∀ j, 2≤j → j≤q.length → q.getVert j∉p.support := by
  intro j hj hjq
  by_cases hj2 : j=2
  · simpa only [hj2] using h2
  by_cases hj3 : j=3
  · simpa only [hj3] using h3
  intro hm
  obtain ⟨k,hk,hkp⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hq0 := geodesic_dist_getVert q hq 0 j (by omega) hjq
  have hpn := geodesic_dist_getVert p hp 2 k hp2 hkp
  have hkj : Nat.dist 2 k=j := by
    have hh : G.dist (p.getVert 2) (p.getVert k)=j := by
      simpa only [Walk.getVert_zero,hk,Nat.dist_zero_left] using hq0
    exact hpn.symm.trans hh
  have hk2 : 2≤k := by
    by_contra hn
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : k≤2)] at hkj
    omega
  rw [Nat.dist_eq_sub_of_le hk2] at hkj
  have hp0 := geodesic_dist_getVert p hp 0 k (by omega) hkp
  have hpk : G.dist u (p.getVert k)=k := by
    simpa only [Walk.getVert_zero,Nat.dist_zero_left] using hp0
  have hq3j := geodesic_dist_getVert q hq 3 j hq3 (by omega)
  have hqdist : G.dist (q.getVert 3) (p.getVert k)=j-3 := by
    simpa only [hk,Nat.dist_eq_sub_of_le (by omega : 3≤j)] using hq3j
  have hreach : G.Reachable u (q.getVert 3) :=
    (show G.Reachable u (p.getVert 2) from ⟨p.take 2⟩).trans ⟨q.take 3⟩
  have htri := hreach.dist_triangle_left (p.getVert k)
  rw [hpk,hqdist] at htri
  omega

#print axioms outside_geodesic_of_distance_bound_and_prefix_inequalities
#print axioms oriented_hexagon_tail_no_return_after_shared_edge
end GillibertGeodesicDeletion
