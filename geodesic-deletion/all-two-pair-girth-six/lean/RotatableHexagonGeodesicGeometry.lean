import OrientedHexagonReturnMetric
import NoReturnInteriorUncrossing
import AutomorphismGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem hexagon_getVert_ne {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=6)
    (i j : ℕ) (hi : i<6) (hj : j<6) (hne : i≠j) : c.getVert i≠c.getVert j := by
  intro he
  apply hne
  exact hc.getVert_injOn' (by change i≤c.length-1; omega)
    (by change j≤c.length-1; omega) he

theorem hexagon_fourth_vertex_avoids_aligned_geodesic
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=6)
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (h1 : p.getVert 1=c.getVert 1) (h2 : p.getVert 2=c.getVert 2) :
    c.getVert 4∉p.support := by
  have hd : G.dist u (c.getVert 4)≤2 := by
    simpa [Walk.drop_length,hcl] using G.dist_le (c.drop 4).reverse
  apply outside_geodesic_of_distance_bound_and_prefix_inequalities p hp 2 hd
  intro i hi hil
  have hh : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hh with rfl | rfl | rfl
  · simpa only [Walk.getVert_zero] using hexagon_getVert_ne c hc hcl 4 0 (by omega) (by omega) (by omega)
  · rw [h1]; exact hexagon_getVert_ne c hc hcl 4 1 (by omega) (by omega) (by omega)
  · rw [h2]; exact hexagon_getVert_ne c hc hcl 4 2 (by omega) (by omega) (by omega)

theorem hexagon_fifth_vertex_avoids_aligned_geodesic
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=6)
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (h1 : p.getVert 1=c.getVert 1) : c.getVert 5∉p.support := by
  have hd : G.dist u (c.getVert 5)≤1 := by
    simpa [Walk.drop_length,hcl] using G.dist_le (c.drop 5).reverse
  apply outside_geodesic_of_distance_bound_and_prefix_inequalities p hp 1 hd
  intro i hi hil
  have hh : i=0 ∨ i=1 := by omega
  rcases hh with rfl | rfl
  · simpa only [Walk.getVert_zero] using hexagon_getVert_ne c hc hcl 5 0 (by omega) (by omega) (by omega)
  · rw [h1]; exact hexagon_getVert_ne c hc hcl 5 1 (by omega) (by omega) (by omega)

theorem hexagon_third_vertex_avoids_short_aligned_geodesic
    {V : Type*} {G : SimpleGraph V} {u v : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=6)
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hshort : p.length≤2)
    (h1 : p.getVert 1=c.getVert 1) (h2 : p.getVert 2=c.getVert 2) :
    c.getVert 3∉p.support := by
  have hd : G.dist u (c.getVert 3)≤3 := by
    simpa [Walk.take_length,hcl] using G.dist_le (c.take 3)
  apply outside_geodesic_of_distance_bound_and_prefix_inequalities p hp 3 hd
  intro i hi hil
  have hh : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hh with rfl | rfl | rfl
  · simpa only [Walk.getVert_zero] using hexagon_getVert_ne c hc hcl 3 0 (by omega) (by omega) (by omega)
  · rw [h1]; exact hexagon_getVert_ne c hc hcl 3 1 (by omega) (by omega) (by omega)
  · rw [h2]; exact hexagon_getVert_ne c hc hcl 3 2 (by omega) (by omega) (by omega)

/-- A minimum bad geodesic following two edges of a globally rotatable
hexagon must reach its opposite vertex at the third step. -/
theorem minimum_bad_geodesic_must_follow_rotatable_hexagon_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ x, G.degree x=3)
    {u v : V} (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=6)
    (φ : G ≃g G) (hφ0 : φ u=c.getVert 2)
    (hφ1 : φ (c.getVert 1)=c.getVert 3) (hφ2 : φ (c.getVert 2)=c.getVert 4)
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hL : 3≤p.length)
    (h1 : p.getVert 1=c.getVert 1) (h2 : p.getVert 2=c.getVert 2)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length=G.dist x y → r.length<p.length →
      (G.induce {s | s∉r.support}).Connected)
    (hbad : ¬ (G.induce {s | s∉p.support}).Connected) : p.getVert 3=c.getVert 3 := by
  by_contra hskip
  have hd3 : G.dist u (c.getVert 3)≤3 := by
    simpa [Walk.take_length,hcl] using G.dist_le (c.take 3)
  have h3out : c.getVert 3∉p.support := by
    apply outside_geodesic_of_distance_bound_and_prefix_inequalities p hp 3 hd3
    intro i hi hil
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl | rfl | rfl | rfl
    · simpa only [Walk.getVert_zero] using hexagon_getVert_ne c hc hcl 3 0 (by omega) (by omega) (by omega)
    · rw [h1]; exact hexagon_getVert_ne c hc hcl 3 1 (by omega) (by omega) (by omega)
    · rw [h2]; exact hexagon_getVert_ne c hc hcl 3 2 (by omega) (by omega) (by omega)
    · intro he; exact hskip he.symm
  have h4out := hexagon_fourth_vertex_avoids_aligned_geodesic c hc hcl p hp h1 h2
  have hsource : φ u=p.getVert 2 := hφ0.trans h2.symm
  let Q : G.Walk (p.getVert 2) (φ v) := (p.map φ.toHom).copy hsource rfl
  have hQgeo : Q.length=G.dist (p.getVert 2) (φ v) := by
    simpa only [Q,Walk.length_copy,hsource] using automorphism_map_geodesic G φ p hp
  have hQlen : Q.length=p.length := by simp [Q]
  have hcoords (i : ℕ) : Q.getVert i=φ (p.getVert i) :=
    (Walk.getVert_copy (p.map φ.toHom) i hsource rfl).trans (Walk.getVert_map φ.toHom p i)
  have hQ1 : Q.getVert 1=c.getVert 3 := by rw [hcoords,h1,hφ1]
  have hQ2 : Q.getVert 2=c.getVert 4 := by rw [hcoords,h2,hφ2]
  have havoid : ∀ j, 0<j → j≤2 → Q.getVert j∉p.support := by
    intro j hj hj2
    have hh : j=1 ∨ j=2 := by omega
    rcases hh with rfl | rfl
    · simpa only [hQ1] using h3out
    · simpa only [hQ2] using h4out
  have hshortcut : G.dist u (Q.getVert 2)<2*2 := by
    rw [hQ2]
    have hh : G.dist u (c.getVert 4)≤2 := by
      simpa [Walk.drop_length,hcl] using G.dist_le (c.drop 4).reverse
    omega
  have hout := geodesic_no_return_of_shortcut_after_disjoint_prefix p hp 2 (by omega) Q hQgeo
    (by omega) havoid hshortcut
  have hbadQ : ¬ (G.induce {s | s∉Q.support}).Connected := by
    have hs : Q.support=(p.map φ.toHom).support := Walk.support_copy (p.map φ.toHom) hsource rfl
    rw [hs]
    exact mt (connected_geodesic_complement_map_iff G φ p).mpr hbad
  exact minimum_bad_geodesics_cannot_leave_interior_without_return G hreg p hp 2
    (by omega) (by omega) hmin hbad Q hQgeo hQlen (fun j hj hjq => hout j (by omega) hjq) hbadQ

/-- Once the half-cycle is followed, its two-edge rotation meets the
original geodesic only in the shared initial matching edge. -/
theorem rotated_hexagon_half_geodesic_tail_avoids_original
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=6)
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hL : 2≤p.length)
    (h1 : p.getVert 1=c.getVert 1) (h2 : p.getVert 2=c.getVert 2)
    (q : G.Walk (p.getVert 2) w) (hq : q.length=G.dist (p.getVert 2) w)
    (hqL : 3≤q.length) (hq2 : q.getVert 2=c.getVert 4) (hq3 : q.getVert 3=c.getVert 5) :
    ∀ j, 2≤j → j≤q.length → q.getVert j∉p.support := by
  have h4out := hexagon_fourth_vertex_avoids_aligned_geodesic c hc hcl p hp h1 h2
  have h5out := hexagon_fifth_vertex_avoids_aligned_geodesic c hc hcl p hp h1
  have hshortcut : G.dist u (q.getVert 3)≤1 := by
    rw [hq3]
    simpa [Walk.drop_length,hcl] using G.dist_le (c.drop 5).reverse
  exact oriented_hexagon_tail_no_return_after_shared_edge p hp (by omega) q hq hqL
    (by simpa only [hq2] using h4out) (by simpa only [hq3] using h5out) hshortcut

theorem geodesic_vertex_survives_walk_with_only_two_shared_vertices
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hp3 : 3≤p.length)
    (q : G.Walk (p.getVert 2) w) (hq1 : q.getVert 1=p.getVert 3)
    (htail : ∀ j, 2≤j → j≤q.length → q.getVert j∉p.support)
    (k : ℕ) (hk : k≤p.length) (hk2 : k≠2) (hk3 : k≠3) :
    p.getVert k∉q.support := by
  intro hm
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hj0 : j=0
  · have he : p.getVert k=p.getVert 2 := by simpa only [hj0,Walk.getVert_zero] using hj.symm
    have hd := geodesic_dist_getVert p hp k 2 hk (by omega)
    rw [he,SimpleGraph.dist_self] at hd
    apply hk2
    by_cases hki : k≤2
    · rw [Nat.dist_eq_sub_of_le hki] at hd; omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : 2≤k)] at hd; omega
  by_cases hj1 : j=1
  · have he : p.getVert k=p.getVert 3 := by simpa only [hj1,hq1] using hj.symm
    have hd := geodesic_dist_getVert p hp k 3 hk (by omega)
    rw [he,SimpleGraph.dist_self] at hd
    apply hk3
    by_cases hki : k≤3
    · rw [Nat.dist_eq_sub_of_le hki] at hd; omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega : 3≤k)] at hd; omega
  apply htail j (by omega) hjl
  rw [hj]
  exact p.getVert_mem_support k

#print axioms minimum_bad_geodesic_must_follow_rotatable_hexagon_half
#print axioms rotated_hexagon_half_geodesic_tail_avoids_original
#print axioms geodesic_vertex_survives_walk_with_only_two_shared_vertices
end GillibertGeodesicDeletion
