import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A geodesic departing from an internal index cannot return to the
original geodesic if its first n vertices avoid it and its n-th vertex
has a strict shortcut from the original start. -/
theorem geodesic_no_return_of_shortcut_after_disjoint_prefix
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (n : ℕ) (hnp : n ≤ p.length)
    (q : G.Walk (p.getVert n) w) (hq : q.length = G.dist (p.getVert n) w)
    (hnq : n ≤ q.length)
    (havoid : ∀ j, 0 < j → j ≤ n → q.getVert j ∉ p.support)
    (hshortcut : G.dist u (q.getVert n) < 2*n) :
    ∀ j, 0 < j → j ≤ q.length → q.getVert j ∉ p.support := by
  intro j hj hjq
  by_cases hjn : j ≤ n
  · exact havoid j hj hjn
  · intro hm
    obtain ⟨k,hk,hkp⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have hq0 := geodesic_dist_getVert q hq 0 j (by omega) hjq
    have hp0 := geodesic_dist_getVert p hp 0 k (by omega) hkp
    have hpn := geodesic_dist_getVert p hp n k hnp hkp
    have hnj : Nat.dist n k = j := by
      have hh : G.dist (p.getVert n) (p.getVert k) = j := by
        simpa only [Walk.getVert_zero,hk,Nat.dist_zero_left] using hq0
      exact hpn.symm.trans hh
    have hkn : n ≤ k := by
      by_contra hh
      rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : k ≤ n)] at hnj
      omega
    rw [Nat.dist_eq_sub_of_le hkn] at hnj
    have hqnj := geodesic_dist_getVert q hq n j hnq hjq
    have hqdist : G.dist (q.getVert n) (p.getVert k) = j-n := by
      simpa only [hk,Nat.dist_eq_sub_of_le (by omega : n ≤ j)] using hqnj
    have hpdist : G.dist u (p.getVert k) = k := by
      simpa only [Walk.getVert_zero,Nat.dist_zero_left] using hp0
    have hreach : G.Reachable u (q.getVert n) :=
      (show G.Reachable u (p.getVert n) from ⟨p.take n⟩).trans ⟨q.take n⟩
    have htri := hreach.dist_triangle_left (p.getVert k)
    rw [hpdist,hqdist] at htri
    omega

#print axioms geodesic_no_return_of_shortcut_after_disjoint_prefix
end GillibertGeodesicDeletion
