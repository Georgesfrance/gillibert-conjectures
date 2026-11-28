import EndpointMatchingRestriction
import InvolutiveShortcut
namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem first_mate_of_minimum_bad_geodesic
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M:SimpleGraph V) [DecidableRel G.Adj]
    (hdecomp:G=F⊔M) (hreg:∀x,G.degree x=3) (hg:G.girth=4)
    (f:V→V) (hmate:∀x,M.Adj x (f x)) (hunique:∀x y,M.Adj x y→y=f x)
    (hMF:∀u x y,M.Adj u x→F.Adj u y→MinimumCyclePair G u x y)
    (hnonfull:∀u,¬(∀x y,G.Adj u x→G.Adj u y→x≠y→MinimumCyclePair G u x y))
    {u v:V} (p:G.Walk u v) (hp:p.length=G.dist u v) (hpos:0<p.length)
    (hmin:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < p.length →
      (G.induce {z|z∉r.support}).Connected)
    (hbad:¬(G.induce {z|z∉p.support}).Connected) : p.getVert 1=f u := by
  cases p with
  | nil => simp at hpos
  | cons hua q =>
    have hq:=SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons hua)
    have htail: (G.induce {z|z∉q.support}).Connected := hmin q hq (by simp)
    have hh:=first_edge_matching_of_failed_geodesic_deletion G F M hdecomp (hreg _)
      (f _) (hmate _) (hunique _) (hMF _) 2 (by omega) (by omega) (hnonfull _)
      hua q hp htail hbad
    simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using hunique _ _ hh

/-- A minimum bad geodesic cannot have length at least two when its forced
matching transition is given by an involutive graph automorphism. No vertex
transitivity is needed once the matching and local link facts are supplied. -/
theorem minimum_bad_geodesic_cannot_have_central_matching_endpoints
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M:SimpleGraph V) [DecidableRel G.Adj]
    (hdecomp:G=F⊔M) (hreg:∀x,G.degree x=3) (hg:G.girth=4)
    (φ:G≃gG) (hinv:Function.Involutive φ)
    (hmate:∀x,M.Adj x (φ x)) (hunique:∀x y,M.Adj x y→y=φ x)
    (hMF:∀u x y,M.Adj u x→F.Adj u y→MinimumCyclePair G u x y)
    (hnonfull:∀u,¬(∀x y,G.Adj u x→G.Adj u y→x≠y→MinimumCyclePair G u x y))
    {u v:V} (p:G.Walk u v) (hp:p.length=G.dist u v) (hL:2≤p.length)
    (hmin:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < p.length →
      (G.induce {z|z∉r.support}).Connected)
    (hbad:¬(G.induce {z|z∉p.support}).Connected) : False := by
  classical
  have hfirst:=first_mate_of_minimum_bad_geodesic G F M hdecomp hreg hg φ hmate hunique
    hMF hnonfull p hp (by omega) hmin hbad
  have hpr:p.reverse.length=G.dist v u := by simpa [SimpleGraph.dist_comm] using hp
  have hminR:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < p.reverse.length →
      (G.induce {z|z∉r.support}).Connected := by
    intro a b r hr hrl
    exact hmin r hr (by simpa using hrl)
  have hbadR:¬(G.induce {z|z∉p.reverse.support}).Connected := by
    have hs:{z|z∉p.reverse.support}={z|z∉p.support} := by ext z; simp
    rw [hs]
    exact hbad
  have hlast:=first_mate_of_minimum_bad_geodesic G F M hdecomp hreg hg φ hmate hunique
    hMF hnonfull p.reverse hpr (by simp; omega) hminR hbadR
  have hlast':p.getVert (p.length-1)=φ v := by simpa only [Walk.getVert_reverse] using hlast
  apply geodesic_cannot_repeat_involutive_transition p hp φ hinv 0 (p.length-1)
    (by omega) (by omega)
  · simpa only [Nat.zero_add,Walk.getVert_zero] using hfirst
  · rw [show p.length-1+1=p.length by omega,Walk.getVert_length,hlast',hinv v]

#print axioms minimum_bad_geodesic_cannot_have_central_matching_endpoints
end GillibertGeodesicDeletion