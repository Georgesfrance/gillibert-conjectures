import EndpointReturnUncrossing
import SquareHalfTurnReturn
import AutomorphismGeodesicDeletion
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A shortest bad geodesic cannot start with a half-square in an invariant
square factor and then continue. This does not assert goodness of paths of
length at most two or treat the mutual-orbit one-edge prefix case. -/
theorem minimum_bad_geodesic_cannot_have_continued_square_half_prefix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hreg : ∀x,G.degree x=3) (hFG : F≤G) (hdeg : ∀x,F.degree x=2)
    (hVT : ∀x y,∃φ:G≃gG,φ x=y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hg : 4≤G.girth) {u v : V}
    (c : F.Walk u u) (hc : c.IsCycle) (hlen : c.length=4)
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hcont : 2<p.length)
    (hfirst : p.getVert 1=c.getVert 1) (hsecond : p.getVert 2=c.getVert 2)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z|z∉r.support}).Connected)
    (hbad : ¬(G.induce {z|z∉p.support}).Connected) : False := by
  classical
  obtain ⟨χ,hχ0,hχ1,hχ2⟩ := square_half_turn_supplies_first_return G F hFG hdeg
    hVT hinv hg c hc hlen p hp hfirst hsecond
  let R := p.reverse
  have hRa : R.getVert (p.length-2)=p.getVert 2 := by
    simp only [R,Walk.getVert_reverse]
    congr 1
    omega
  have he : χ u=R.getVert (p.length-2) := hχ0.trans hRa.symm
  let Q : G.Walk (R.getVert (p.length-2)) (χ v) := (p.map χ.toHom).copy he rfl
  have hRgeo : R.length=G.dist v u := by simpa [R,SimpleGraph.dist_comm] using hp
  have hQgeo : Q.length=G.dist (R.getVert (p.length-2)) (χ v) := by
    have hh := automorphism_map_geodesic G χ p hp
    simpa only [Q,Walk.length_copy,he] using hh
  have hQlen : Q.length=R.length := by simp [Q,R]
  have hbadR : ¬(G.induce {z|z∉R.support}).Connected := by
    have hs : {z|z∉R.support}={z|z∉p.support} := by ext z; simp [R]
    rw [hs]
    exact hbad
  have hbadQ : ¬(G.induce {z|z∉Q.support}).Connected := by
    have hh := mt (connected_geodesic_complement_map_iff G χ p).mpr hbad
    have hs : {z|z∉Q.support}={z|z∉(p.map χ.toHom).support} := by
      ext z
      simp [Q]
    rw [hs]
    exact hh
  have hQ1 : Q.getVert 1∉R.support := by
    simpa [Q,R] using hχ1
  have hQ2 : Q.getVert 2=u := by simpa [Q] using hχ2
  have hminR : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < R.length →
      (G.induce {z|z∉r.support}).Connected := by
    intro x y r hr hrl
    exact hmin r hr (by simpa [R] using hrl)
  exact minimum_bad_geodesics_cannot_first_return_at_endpoint G hreg R hRgeo hminR
    hbadR (p.length-2) (by omega) (by simp only [R,Walk.length_reverse]; omega)
    Q hQgeo hQlen hbadQ hQ1 2 (by simpa [Q] using (Nat.le_of_lt hcont)) hQ2
    (fun j hj hj2 => by
      have hj1 : j=1 := by omega
      simpa only [hj1] using hQ1)

#print axioms minimum_bad_geodesic_cannot_have_continued_square_half_prefix
end GillibertGeodesicDeletion