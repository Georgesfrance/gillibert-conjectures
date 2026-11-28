import OrientedEvenFactorHalfTurn
import GeodesicNeighbourBound
import EndpointReturnUncrossing
import AutomorphismGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The interior of a half-cycle prefix moved by its half-turn avoids
the original geodesic. Only cycle length and geodesicity are used. -/
theorem even_cycle_half_turn_prefix_avoids_geodesic
    {V : Type*} (G F : SimpleGraph V) (hFG : F ≤ G)
    {u v : V} (c : F.Walk u u) (hc : c.IsCycle)
    (r : ℕ) (hlen : c.length = 2*r) (p : G.Walk u v)
    (hp : p.length = G.dist u v)
    (hprefix : ∀ i, i ≤ r → p.getVert i = c.getVert i)
    (χ : G ≃g G) (hχ : ∀ i, i ≤ r → χ (c.getVert i) = c.getVert (i+r)) :
    ∀ j, 0 < j → j < r → χ (p.getVert j) ∉ p.support := by
  intro j hj hjr hm
  have hχj : χ (p.getVert j) = c.getVert (r+j) := by
    rw [hprefix j (by omega),hχ j (by omega),Nat.add_comm j r]
  let ι : F →g G := { toFun := id, map_rel' := by intro a b h; exact hFG h }
  have hd : G.dist u (c.getVert (r+j)) ≤ r-j := by
    have hh := G.dist_le ((c.drop (r+j)).reverse.map ι)
    have hl : ((c.drop (r+j)).reverse.map ι).length ≤ r-j := by
      simp only [Walk.length_map,Walk.length_reverse,Walk.drop_length,hlen]
      omega
    exact hh.trans hl
  obtain ⟨k,hk,hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hdist := geodesic_dist_getVert p hp 0 k (by omega) hkl
  have hdk : G.dist u (c.getVert (r+j)) = k := by
    simpa only [Walk.getVert_zero,hk,hχj,Nat.dist_zero_left] using hdist
  have hkr : k ≤ r := by omega
  have he : c.getVert k = c.getVert (r+j) :=
    (hprefix k hkr).symm.trans (hk.trans hχj)
  have hinj := hc.getVert_injOn' (by omega : k ≤ c.length-1)
    (by omega : r+j ≤ c.length-1) he
  omega

/-- The first-return uncrossing argument applies to a half-cycle
prefix of every even length once a global half-turn is supplied. -/
theorem minimum_bad_geodesic_cannot_have_continued_half_cycle_with_half_turn
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hFG : F ≤ G)
    {u v : V} (c : F.Walk u u) (hc : c.IsCycle)
    (r : ℕ) (hlen : c.length = 2*r) (p : G.Walk u v)
    (hp : p.length = G.dist u v) (hcont : r < p.length)
    (hprefix : ∀ i, i ≤ r → p.getVert i = c.getVert i)
    (χ : G ≃g G) (hχ : ∀ i, i ≤ r → χ (c.getVert i) = c.getVert (i+r))
    (hmin : ∀ {x y} (q : G.Walk x y), q.length = G.dist x y → q.length < p.length →
      (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) : False := by
  have hthree := hc.three_le_length
  have hr : 2 ≤ r := by omega
  have hχ0 : χ u = p.getVert r := by
    have hh := hχ 0 (by omega)
    simpa only [Walk.getVert_zero,Nat.zero_add,← hprefix r (by omega)] using hh
  have hχr : χ (p.getVert r) = u := by
    rw [hprefix r (by omega)]
    have hh := hχ r (by omega)
    simpa only [← two_mul r,← hlen,Walk.getVert_length] using hh
  have havoid := even_cycle_half_turn_prefix_avoids_geodesic G F hFG c hc r hlen p hp hprefix χ hχ
  let R := p.reverse
  have hRa : R.getVert (p.length-r) = p.getVert r := by
    simp only [R,Walk.getVert_reverse]
    congr 1
    omega
  have he : χ u = R.getVert (p.length-r) := hχ0.trans hRa.symm
  let Q : G.Walk (R.getVert (p.length-r)) (χ v) := (p.map χ.toHom).copy he rfl
  have hRgeo : R.length = G.dist v u := by simpa [R,SimpleGraph.dist_comm] using hp
  have hQgeo : Q.length = G.dist (R.getVert (p.length-r)) (χ v) := by
    simpa only [Q,Walk.length_copy,he] using automorphism_map_geodesic G χ p hp
  have hQlen : Q.length = R.length := by simp [Q,R]
  have hbadR : ¬ (G.induce {z | z ∉ R.support}).Connected := by
    have hs : {z | z ∉ R.support} = {z | z ∉ p.support} := by ext z; simp [R]
    rw [hs]
    exact hbad
  have hbadQ : ¬ (G.induce {z | z ∉ Q.support}).Connected := by
    have hh := mt (connected_geodesic_complement_map_iff G χ p).mpr hbad
    have hs : {z | z ∉ Q.support} = {z | z ∉ (p.map χ.toHom).support} := by ext z; simp [Q]
    rw [hs]
    exact hh
  have hQ1 : Q.getVert 1 ∉ R.support := by
    simpa [Q,R] using havoid 1 (by omega) (by omega)
  have hQr : Q.getVert r = u := by simpa [Q] using hχr
  have hminR : ∀ {x y} (q : G.Walk x y), q.length = G.dist x y → q.length < R.length →
      (G.induce {z | z ∉ q.support}).Connected := by
    intro x y q hq hql
    exact hmin q hq (by simpa [R] using hql)
  exact minimum_bad_geodesics_cannot_first_return_at_endpoint G hreg R hRgeo hminR hbadR
    (p.length-r) (by omega) (by simp only [R,Walk.length_reverse]; omega)
    Q hQgeo hQlen hbadQ hQ1 r (by simpa [Q] using Nat.le_of_lt hcont) hQr
    (fun j hj hjr => by simpa [Q,R] using havoid j hj hjr)

#print axioms even_cycle_half_turn_prefix_avoids_geodesic
#print axioms minimum_bad_geodesic_cannot_have_continued_half_cycle_with_half_turn
end GillibertGeodesicDeletion
