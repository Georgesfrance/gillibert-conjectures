import GeodesicNeighbourBound
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- After two geodesics traverse their shared first edge in opposite directions,
none of the later vertices of one belongs to the other. -/
theorem geodesic_no_return_after_reversed_initial_edge
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hpos : 1≤p.length)
    (q : G.Walk (p.getVert 1) w) (hq : q.length=G.dist (p.getVert 1) w)
    (hback : q.getVert 1=u) (j : ℕ) (hj : 2≤j) (hjq : j≤q.length) :
    q.getVert j∉p.support := by
  intro hm
  obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hqa := geodesic_dist_getVert q hq 0 j (by omega) hjq
  have hpa := geodesic_dist_getVert p hp 1 k hpos hkle
  have hdist : Nat.dist 1 k=j := by
    have hh : G.dist (p.getVert 1) (p.getVert k)=j := by
      simpa only [Walk.getVert_zero,hk,Nat.dist_zero_left] using hqa
    exact hpa.symm.trans hh
  have hqb := geodesic_dist_getVert q hq 1 j (by omega) hjq
  have hpb := geodesic_dist_getVert p hp 0 k (by omega) hkle
  have hindex : k=j-1 := by
    have hh : G.dist u (p.getVert k)=j-1 := by
      simpa only [hback,hk,Nat.dist_eq_sub_of_le (by omega : 1≤j)] using hqb
    have hh' : G.dist u (p.getVert k)=k := by simpa [Nat.dist_zero_left] using hpb
    omega
  by_cases hkle1 : k≤1
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hkle1] at hdist
    omega
  · rw [Nat.dist_eq_sub_of_le (by omega : 1≤k)] at hdist
    omega

#print axioms geodesic_no_return_after_reversed_initial_edge
end GillibertGeodesicDeletion