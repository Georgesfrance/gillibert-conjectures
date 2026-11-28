import ReversedEdgeGeodesics
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A geodesic from P_n reaching P_0 at time n cannot meet P again.
No uniqueness of the reversed prefix is needed for this metric fact. -/
theorem geodesic_no_return_after_reversed_prefix
    {V : Type*} {G:SimpleGraph V} {u v w:V}
    (p:G.Walk u v) (hp:p.length=G.dist u v)
    (n:ℕ) (hn:0<n) (hnp:n≤p.length)
    (q:G.Walk (p.getVert n) w) (hq:q.length=G.dist (p.getVert n) w)
    (hnq:n≤q.length) (hback:q.getVert n=u)
    (j:ℕ) (hnj:n<j) (hjq:j≤q.length) : q.getVert j∉p.support := by
  intro hm
  obtain ⟨k,hk,hkle⟩:=Walk.mem_support_iff_exists_getVert.mp hm
  have hqa:=geodesic_dist_getVert q hq 0 j (by omega) hjq
  have hpa:=geodesic_dist_getVert p hp n k hnp hkle
  have hdist:Nat.dist n k=j := by
    have hh:G.dist (p.getVert n) (p.getVert k)=j := by
      simpa only [Walk.getVert_zero,hk,Nat.dist_zero_left] using hqa
    exact hpa.symm.trans hh
  have hqb:=geodesic_dist_getVert q hq n j hnq hjq
  have hpb:=geodesic_dist_getVert p hp 0 k (by omega) hkle
  have hindex:k=j-n := by
    have hh:G.dist u (p.getVert k)=j-n := by
      simpa only [hback,hk,Nat.dist_eq_sub_of_le (by omega : n≤j)] using hqb
    have hh':G.dist u (p.getVert k)=k := by simpa [Nat.dist_zero_left] using hpb
    omega
  by_cases hkn:k≤n
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hkn] at hdist
    omega
  · rw [Nat.dist_eq_sub_of_le (by omega : n≤k)] at hdist
    omega

theorem geodesic_after_prefix_not_mem_reversing_path
    {V : Type*} {G:SimpleGraph V} {u v w:V}
    (p:G.Walk u v) (hp:p.length=G.dist u v)
    (n:ℕ) (hn:0<n) (hnp:n≤p.length)
    (q:G.Walk (p.getVert n) w) (hq:q.length=G.dist (p.getVert n) w)
    (hnq:n≤q.length) (hrev:∀i,i≤n→q.getVert i=p.getVert (n-i))
    (k:ℕ) (hnk:n<k) (hkp:k≤p.length) : p.getVert k∉q.support := by
  have hback:q.getVert n=u:=by simpa only [Nat.sub_self,Walk.getVert_zero] using hrev n (by omega)
  intro hm
  obtain ⟨j,hj,hjle⟩:=Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hjn:j≤n
  · have he:p.getVert (n-j)=p.getVert k:=(hrev j hjn).symm.trans hj
    have hi:=(p.isPath_of_length_eq_dist hp).getVert_injOn
      (by change n-j≤p.length; omega) (by change k≤p.length; omega) he
    omega
  · exact geodesic_no_return_after_reversed_prefix p hp n hn hnp q hq hnq hback
      j (by omega) hjle (hj ▸ p.getVert_mem_support k)

#print axioms geodesic_no_return_after_reversed_prefix
#print axioms geodesic_after_prefix_not_mem_reversing_path
end GillibertGeodesicDeletion