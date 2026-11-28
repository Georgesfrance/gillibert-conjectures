import MutualEdgeReversal
import AutomorphismGeodesicDeletion
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A mutual equivariant first edge of a square cannot begin a minimum bad
geodesic which immediately leaves the square factor. No girth or degree-two
factor hypothesis is needed once the actual square is supplied. -/
theorem minimum_bad_geodesic_cannot_have_mutual_square_arc_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀x,G.degree x=3) (hFG:F≤G)
    (hVT : ∀x y,∃φ:G≃gG,φ x=y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (f:V→V) (heq:∀ (φ : G ≃g G) x, φ (f x)=f (φ x)) {u v:V}
    (c:F.Walk u u) (hc:c.IsCycle) (hlen:c.length=4)
    (p:G.Walk u v) (hp:p.length=G.dist u v) (hL:2≤p.length)
    (hfirst:p.getVert 1=c.getVert 1) (hfu:f u=p.getVert 1) (hmut:f (f u)=u)
    (hsecond:¬F.Adj (p.getVert 1) (p.getVert 2))
    (hmin : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < p.length →
      (G.induce {s|s∉r.support}).Connected)
    (hbad:¬(G.induce {s|s∉p.support}).Connected) : False := by
  classical
  obtain ⟨φ,hφu⟩ := hVT u (p.getVert 1)
  have hφ1 : φ (p.getVert 1)=u := by
    calc
      φ (p.getVert 1)=φ (f u) := congrArg φ hfu.symm
      _=f (φ u) := heq φ u
      _=f (f u) := congrArg f (hφu.trans hfu.symm)
      _=u := hmut
  let Q:G.Walk (p.getVert 1) (φ v) := (p.map φ.toHom).copy hφu rfl
  have hQgeo : Q.length=G.dist (p.getVert 1) (φ v) := by
    have hh := automorphism_map_geodesic G φ p hp
    simpa only [Q,Walk.length_copy,hφu] using hh
  have hQlen : Q.length=p.length := by simp [Q]
  have hQback : Q.getVert 1=u := by simpa [Q] using hφ1
  have hbadQ : ¬(G.induce {s|s∉Q.support}).Connected := by
    have hh := mt (connected_geodesic_complement_map_iff G φ p).mpr hbad
    have hs : {s|s∉Q.support}={s|s∉(p.map φ.toHom).support} := by ext s; simp [Q]
    rw [hs]
    exact hh
  have hc4 : c.getVert 4=u := by rw [←hlen]; simp
  have hf01 : F.Adj u (c.getVert 1) := by
    simpa only [Walk.getVert_zero] using c.adj_getVert_succ (by omega : 0<c.length)
  have hf12 : F.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
  have hf23 : F.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
  have hf30 : F.Adj (c.getVert 3) u := by
    simpa only [hc4] using c.adj_getVert_succ (by omega : 3<c.length)
  have hidx : ∀i j,i<4→j<4→c.getVert i=c.getVert j→i=j := by
    intro i j hi hj he
    exact hc.getVert_injOn' (by change i≤c.length-1; omega) (by change j≤c.length-1; omega) he
  have hyP : c.getVert 3∉p.support := by
    intro hm
    obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have hd := geodesic_dist_getVert p hp 0 k (by omega) hkle
    have hd' : G.dist u (c.getVert 3)=k := by simpa [hk,Nat.dist_zero_left] using hd
    have he1 : G.dist u (c.getVert 3)=1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hFG hf30.symm)
    have hk1:k=1 := by omega
    have he13:c.getVert 1=c.getVert 3 := by simpa only [hk1,hfirst] using hk
    have := hidx 1 3 (by omega) (by omega) he13
    omega
  have hzP : c.getVert 2∉p.support := by
    intro hm
    obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have hd := geodesic_dist_getVert p hp 0 k (by omega) hkle
    have hd' : G.dist u (c.getVert 2)=k := by simpa [hk,Nat.dist_zero_left] using hd
    have hshort : G.dist u (c.getVert 2)≤2 := by
      simpa using G.dist_le ((hFG hf12).toWalk.cons (hFG hf01))
    have hk2:k≤2 := by omega
    rcases (show k=0∨k=1∨k=2 by omega) with hk0|hk1|hk2
    · have he02:c.getVert 0=c.getVert 2 := by simpa only [hk0,Walk.getVert_zero] using hk
      have := hidx 0 2 (by omega) (by omega) he02
      omega
    · have he12:c.getVert 1=c.getVert 2 := by simpa only [hk1,hfirst] using hk
      have := hidx 1 2 (by omega) (by omega) he12
      omega
    · apply hsecond
      have he : p.getVert 2=c.getVert 2 := by simpa only [hk2] using hk
      rw [hfirst,he]
      exact hf12
  have hQ2Ne : Q.getVert 2≠c.getVert 3 := by
    intro he
    have he' : φ (p.getVert 2)=c.getVert 3 := by simpa [Q] using he
    apply hsecond
    apply (hinv φ _ _).mp
    rw [hφ1,he']
    exact hf30.symm
  exact minimum_bad_geodesics_cannot_reverse_cycle_edge G hreg p hp hL hmin hbad
    Q hQgeo hQlen hQback hbadQ hyP hzP (hFG hf30.symm) (hFG hf23.symm)
      (by simpa only [hfirst] using hFG hf12) hQ2Ne

#print axioms minimum_bad_geodesic_cannot_have_mutual_square_arc_one
end GillibertGeodesicDeletion
