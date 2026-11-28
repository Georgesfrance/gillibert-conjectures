import C4MutualSurvivingSource
import HalfSquarePrefixExclusion
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A surviving mutual factor-neighbour source is impossible for a minimum
bad path starting along an invariant square factor. All short-path, cycle
orientation and second-edge conditions are derived internally. -/
theorem minimum_bad_geodesic_has_no_mutual_square_source
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG:G.Connected) (hFG:F≤G) (hreg:∀x,G.degree x=3) (hdeg:∀x,F.degree x=2)
    (hg:4≤G.girth)
    (hlen:∀x (c:F.Walk x x),c.IsCycle→c.length=4)
    (hVT:∀x y,∃φ:G≃gG,φ x=y)
    (hinv:∀ (φ:G≃gG) x y,F.Adj (φ x) (φ y)↔F.Adj x y)
    (f:V→V) (hf:∀x,F.Adj x (f x))
    (heq:∀ (φ:G≃gG) x,f (φ x)=φ (f x)) {u v:V}
    (hmut:f (f u)=u)
    (p:G.Walk u v) (hp:p.length=G.dist u v)
    (hfirstF:F.Adj u (p.getVert 1)) (hfsurvive:f u∉p.support)
    (hmin:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < p.length →
      (G.induce {z|z∉r.support}).Connected)
    (hbad:¬(G.induce {z|z∉p.support}).Connected) : False := by
  classical
  have hne:p.getVert 1≠f u := by
    intro he
    exact hfsurvive (he ▸ p.getVert_mem_support 1)
  obtain ⟨q,hcq⟩ := degree_two_cycle_through_neighbour_pair F hdeg u (p.getVert 1)
    (f u) hfirstF (hf u) hne
  let c := (q.cons hfirstF).concat (hf u).symm
  have hc:c.IsCycle := hcq
  have hc1:c.getVert 1=p.getVert 1 := by simp [c,Walk.concat_cons]
  have hcLen:c.length=4 := hlen u c hc
  have hL:2≤p.length := by
    by_contra hh
    apply hbad
    exact connected_short_square_prefix_complement G F hG hFG hreg hdeg hg hlen
      hVT hinv c p (by omega) (fun _=>hc1.symm) (fun h=>by omega)
  have hsecond:¬F.Adj (p.getVert 1) (p.getVert 2) := by
    intro hF2
    have hu2:u≠p.getVert 2 := by
      intro he
      have hd:=geodesic_dist_getVert p hp 0 2 (by omega) hL
      have heq:p.getVert 0=p.getVert 2 := by simpa only [Walk.getVert_zero] using he
      rw [heq] at hd
      norm_num [Nat.dist_zero_left] at hd
    obtain ⟨d,hd,hd1,hd2⟩ := factor_two_step_extends_cycle F hdeg hfirstF hF2 hu2
    exact minimum_bad_geodesic_cannot_have_square_half_prefix G F hG hFG hreg hdeg hg hlen
      hVT hinv d hd p hp hd1.symm hd2.symm hmin hbad
  exact minimum_bad_geodesic_cannot_have_mutual_surviving_square_source G F hreg hFG hdeg
    hVT hinv f hf heq hmut c hc hcLen p hp hL hc1.symm hfsurvive hsecond hmin hbad

#print axioms minimum_bad_geodesic_has_no_mutual_square_source
end GillibertGeodesicDeletion