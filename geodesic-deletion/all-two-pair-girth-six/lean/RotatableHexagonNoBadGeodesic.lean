import HalfHexagonComponentUncrossing
import EndpointNoReturnUncrossing
import AutomorphismComplementReachability
import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A globally two-step-rotatable real hexagon, together with an actual
avoiding route between the external ports at its first edge, excludes a
minimum bad geodesic following those first two edges. No group, orbit
classification, path-surgery badness, or vertex-transitivity is assumed. -/
theorem minimum_bad_geodesic_impossible_at_rotatable_hexagon
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ x, G.degree x=3)
    {u v y z : V} (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=6)
    (φ : G ≃g G) (hφ0 : φ u=c.getVert 2)
    (hφ1 : φ (c.getVert 1)=c.getVert 3) (hφ2 : φ (c.getVert 2)=c.getVert 4)
    (hφ3 : φ (c.getVert 3)=c.getVert 5) (hφ5 : φ (c.getVert 5)=c.getVert 1)
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hL : 2≤p.length)
    (h1 : p.getVert 1=c.getVert 1) (h2 : p.getVert 2=c.getVert 2)
    (hmin : ∀ {a b} (r : G.Walk a b), r.length=G.dist a b → r.length<p.length →
      (G.induce {s | s∉r.support}).Connected)
    (hbad : ¬ (G.induce {s | s∉p.support}).Connected)
    (huy : G.Adj u y) (hp1z : G.Adj (p.getVert 1) z) (hy5 : y≠c.getVert 5)
    (hy : y∉p.support) (hz : z∉p.support)
    (hroute : (G.induce {s | s∉p.support}).Reachable ⟨y,hy⟩ ⟨z,hz⟩) : False := by
  classical
  have hsource : φ u=p.getVert 2 := hφ0.trans h2.symm
  let Q : G.Walk (p.getVert 2) (φ v) := (p.map φ.toHom).copy hsource rfl
  have hQgeo : Q.length=G.dist (p.getVert 2) (φ v) := by
    simpa only [Q,Walk.length_copy,hsource] using automorphism_map_geodesic G φ p hp
  have hQlen : Q.length=p.length := by simp [Q]
  have hQsupport : Q.support=(p.map φ.toHom).support := Walk.support_copy (p.map φ.toHom) hsource rfl
  have hcoords (i : ℕ) : Q.getVert i=φ (p.getVert i) :=
    (Walk.getVert_copy (p.map φ.toHom) i hsource rfl).trans (Walk.getVert_map φ.toHom p i)
  have hQ1 : Q.getVert 1=c.getVert 3 := by rw [hcoords,h1,hφ1]
  have hQ2 : Q.getVert 2=c.getVert 4 := by rw [hcoords,h2,hφ2]
  have hbadQ : ¬ (G.induce {s | s∉Q.support}).Connected := by
    rw [hQsupport]
    exact mt (connected_geodesic_complement_map_iff G φ p).mpr hbad
  have h4out := hexagon_fourth_vertex_avoids_aligned_geodesic c hc hcl p hp h1 h2
  by_cases hL3 : 3≤p.length
  · have hp3 := minimum_bad_geodesic_must_follow_rotatable_hexagon_half G hreg c hc hcl
      φ hφ0 hφ1 hφ2 p hp hL3 h1 h2 hmin hbad
    have hQ1p : Q.getVert 1=p.getVert 3 := hQ1.trans hp3.symm
    have hQ3 : Q.getVert 3=c.getVert 5 := by rw [hcoords,hp3,hφ3]
    have htail := rotated_hexagon_half_geodesic_tail_avoids_original c hc hcl p hp hL
      h1 h2 Q hQgeo (by omega) hQ2 hQ3
    have hq2out := htail 2 (by omega) (by omega)
    have h5out := hexagon_fifth_vertex_avoids_aligned_geodesic c hc hcl p hp h1
    have hc6 : c.getVert 6=u := by simpa only [← hcl] using c.getVert_length
    have hu5 : G.Adj u (c.getVert 5) := by
      simpa only [hc6] using (c.adj_getVert_succ (by omega : 5<c.length)).symm
    have hseparate := minimal_failed_deletion_neighbours_not_reachable G p hp (by omega)
      (hreg u) hmin hbad huy hu5 hy5 hy h5out
    have hAdj52 : G.Adj (c.getVert 5) (Q.getVert 2) := by
      rw [hQ2]
      exact (c.adj_getVert_succ (by omega : 4<c.length)).symm
    have hReach52 : (G.induce {s | s∉p.support}).Reachable
        ⟨c.getVert 5,h5out⟩ ⟨Q.getVert 2,hq2out⟩ :=
      (show (G.induce {s | s∉p.support}).Adj
        ⟨c.getVert 5,h5out⟩ ⟨Q.getVert 2,hq2out⟩ from hAdj52).reachable
    obtain ⟨ht,hw,himage⟩ := automorphism_transports_complement_reachability G φ p Q
      hQsupport hy hz hroute
    let t := φ y
    let w := φ z
    have hadjt : G.Adj (p.getVert 2) t := by
      rw [← hsource]
      exact φ.toHom.map_adj huy
    have hp1image : p.getVert 1=φ (c.getVert 5) := h1.trans hφ5.symm
    have hneq : p.getVert 1≠t := by
      intro he
      have hh : φ (c.getVert 5)=φ y := hp1image.symm.trans he
      exact hy5 (φ.injective hh).symm
    have hWadj : G.Adj (c.getVert 3) w := by
      have hh := φ.toHom.map_adj hp1z
      change G.Adj (φ (p.getVert 1)) (φ z) at hh
      rw [h1,hφ1] at hh
      exact hh
    have hφp2 : φ (p.getVert 2)=c.getVert 4 := by rw [h2,hφ2]
    have hWneP2 : w≠p.getVert 2 := by
      intro he
      have hh : φ z=φ u := he.trans hsource.symm
      have hzroot : z=u := φ.injective hh
      exact hz (hzroot.symm ▸ p.start_mem_support)
    have hWne4 : w≠c.getVert 4 := by
      intro he
      have hh : φ z=φ (p.getVert 2) := he.trans hφp2.symm
      have hzroot : z=p.getVert 2 := φ.injective hh
      exact hz (hzroot.symm ▸ p.getVert_mem_support 2)
    have hAdj32 : G.Adj (c.getVert 3) (p.getVert 2) := by
      rw [h2]
      exact (c.adj_getVert_succ (by omega : 2<c.length)).symm
    have hAdj34 : G.Adj (c.getVert 3) (c.getVert 4) := c.adj_getVert_succ (by omega)
    have hP2ne4 : p.getVert 2≠c.getVert 4 := by
      intro he
      exact h4out (he ▸ p.getVert_mem_support 2)
    obtain ⟨r,hradj,hr2,hr4,hall⟩ := even_third_neighbour_of_degree_three
      G (c.getVert 3) (p.getVert 2) (c.getVert 4) (hreg _) hAdj32 hAdj34 hP2ne4
    have hrw : r=w := by
      rcases hall w hWadj with he | he | he
      · exact (hWneP2 he).elim
      · exact (hWne4 he).elim
      · exact he.symm
    have hall3 : ∀ s, G.Adj (c.getVert 3) s → s=p.getVert 2 ∨ s=c.getVert 4 ∨ s=w := by
      simpa only [hrw] using hall
    by_cases hL4 : 4≤p.length
    · have hp4w : p.getVert 4=w := by
        have hadj : G.Adj (c.getVert 3) (p.getVert 4) := by
          rw [← hp3]
          exact p.adj_getVert_succ (by omega)
        rcases hall3 _ hadj with he | he | he
        · have hd := geodesic_dist_getVert p hp 4 2 (by omega) (by omega)
          rw [he,SimpleGraph.dist_self] at hd
          norm_num [Nat.dist] at hd
        · exact (h4out (he ▸ p.getVert_mem_support 4)).elim
        · exact he
      have hImage : ∃ h4 : p.getVert 4∉Q.support,
          (G.induce {s | s∉Q.support}).Reachable ⟨p.getVert 4,h4⟩ ⟨t,ht⟩ := by
        refine ⟨by simpa only [hp4w] using hw,?_⟩
        simpa only [hp4w] using himage.symm
      exact minimum_bad_shared_half_hexagon_long_uncrossing G hreg p hp hL4 hmin Q hQgeo hQlen
        hQ1p htail hbadQ hy h5out hq2out hseparate hReach52 ht hadjt hneq hImage
    · have hpL3 : p.length=3 := by omega
      have hv3 : v=c.getVert 3 := by
        have hh := p.getVert_length
        rw [hpL3] at hh
        exact hh.symm.trans hp3
      have hallEnd : ∀ s, G.Adj v s → s∈p.support ∨ s=Q.getVert 2 ∨ s=w := by
        intro s hs
        have hs' : G.Adj (c.getVert 3) s := hv3 ▸ hs
        rcases hall3 s hs' with he | he | he
        · exact Or.inl (he.symm ▸ p.getVert_mem_support 2)
        · exact Or.inr (Or.inl (he.trans hQ2.symm))
        · exact Or.inr (Or.inr he)
      exact minimum_bad_shared_half_hexagon_terminal_uncrossing G hreg p hp hL3 hmin Q hQgeo hQlen
        hQ1p htail hbadQ hy h5out hq2out huy hseparate hReach52 hallEnd ht hadjt hneq
        ⟨hw,himage.symm⟩
  · have hpL2 : p.length=2 := by omega
    have h3out := hexagon_third_vertex_avoids_short_aligned_geodesic c hc hcl p hp (by omega) h1 h2
    have hQout : ∀ j, 1≤j → j≤Q.length → Q.getVert j∉p.support := by
      intro j hj hjQ
      have hh : j=1 ∨ j=2 := by omega
      rcases hh with rfl | rfl
      · simpa only [hQ1] using h3out
      · simpa only [hQ2] using h4out
    have hend : p.getVert 2=v := by simpa only [hpL2] using p.getVert_length
    let R : G.Walk v (φ v) := Q.copy hend rfl
    have hRgeo : R.length=G.dist v (φ v) := by
      simpa only [R,Walk.length_copy,hend] using hQgeo
    have hRlen : R.length=p.length := by simpa [R] using hQlen
    have hRout : ∀ j, 1≤j → j≤R.length → R.getVert j∉p.support := by
      intro j hj hjR
      rw [Walk.getVert_copy]
      exact hQout j hj (by simpa [R] using hjR)
    have hRbad : ¬ (G.induce {s | s∉R.support}).Connected := by
      have hs : R.support=Q.support := Walk.support_copy Q hend rfl
      rw [hs]
      exact hbadQ
    exact minimum_bad_geodesics_cannot_leave_endpoint_without_return G hreg p hp (by omega)
      hmin hbad R hRgeo hRlen hRout hRbad

#print axioms minimum_bad_geodesic_impossible_at_rotatable_hexagon
end GillibertGeodesicDeletion
