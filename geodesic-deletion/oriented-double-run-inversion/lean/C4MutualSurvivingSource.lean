import C4MutualArcOne
import ComplementaryMutualSelection
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The source-neighbour orbit may name the surviving factor neighbour.
Its complementary mutual choice is exactly the first edge of the path. -/
theorem minimum_bad_geodesic_cannot_have_mutual_surviving_square_source
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hreg:∀x,G.degree x=3) (hFG:F≤G) (hdeg:∀x,F.degree x=2)
    (hVT:∀x y,∃φ:G≃gG,φ x=y)
    (hinv:∀ (φ:G≃gG) x y,F.Adj (φ x) (φ y)↔F.Adj x y)
    (f:V→V) (hf:∀x,F.Adj x (f x))
    (heq:∀ (φ:G≃gG) x,f (φ x)=φ (f x)) {u v:V}
    (hmut:f (f u)=u)
    (c:F.Walk u u) (hc:c.IsCycle) (hlen:c.length=4)
    (p:G.Walk u v) (hp:p.length=G.dist u v) (hL:2≤p.length)
    (hfirst:p.getVert 1=c.getVert 1) (hfsurvive:f u∉p.support)
    (hsecond:¬F.Adj (p.getVert 1) (p.getVert 2))
    (hmin : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < p.length →
      (G.induce {s|s∉r.support}).Connected)
    (hbad:¬(G.induce {s|s∉p.support}).Connected) : False := by
  classical
  obtain ⟨g,hg,hgf,hgeq,hgmut⟩ := complementary_equivariant_mutual_selection G F hdeg
    hVT hinv f hf heq u hmut
  have hset : ({f u,g u}:Finset V)=F.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · simpa using hf u
      · simpa using hg u
    · simp [hdeg,(hgf u).symm]
  have hp1F:F.Adj u (p.getVert 1) := by
    rw [hfirst]
    simpa only [Walk.getVert_zero] using c.adj_getVert_succ (by omega : 0<c.length)
  have hp1mem:p.getVert 1∈({f u,g u}:Finset V) := by
    rw [hset]
    simpa using hp1F
  have hgu:g u=p.getVert 1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp1mem
    rcases hp1mem with hh|hh
    · exact False.elim (hfsurvive (hh ▸ p.getVert_mem_support 1))
    · exact hh.symm
  exact minimum_bad_geodesic_cannot_have_mutual_square_arc_one G F hreg hFG hVT hinv
    g (fun φ x=>(hgeq φ x).symm) c hc hlen p hp hL hfirst hgu (hgmut u)
    hsecond hmin hbad

#print axioms minimum_bad_geodesic_cannot_have_mutual_surviving_square_source
end GillibertGeodesicDeletion