import CentralMatchingBadGeodesic
import MatchingFactorComponent
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The complete central-matching branch. Every auxiliary minimal-badness
and short-path obligation is discharged; canonical two-pair classification
is deliberately not assumed or hidden in this statement. -/
theorem hasGeodesicDeletion_of_central_matching_square_links
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M:SimpleGraph V) [DecidableRel G.Adj]
    (hG:G.Connected) (hdecomp:G=F⊔M) (hreg:∀x,G.degree x=3) (hg:G.girth=4)
    (hVT:∀x y,∃φ:G≃gG,φ x=y)
    (hinvM:∀ (ψ:G≃gG) x y,M.Adj (ψ x) (ψ y)↔M.Adj x y)
    (φ:G≃gG) (hinv:Function.Involutive φ)
    (hmate:∀x,M.Adj x (φ x)) (hunique:∀x y,M.Adj x y→y=φ x)
    (hMF:∀u x y,M.Adj u x→F.Adj u y→MinimumCyclePair G u x y)
    (hnonfull:∀u,¬(∀x y,G.Adj u x→G.Adj u y→x≠y→MinimumCyclePair G u x y)) :
    HasGeodesicDeletion G := by
  classical
  have hMG:M≤G := by
    intro x y hxy
    rw [hdecomp]
    exact Or.inr hxy
  have hsmall := connected_matching_factor_subset_complement G M hG hMG hreg hVT hinvM
    φ hmate hinv hunique
  have all:∀n,∀{u v}(p:G.Walk u v),p.length=n→p.length=G.dist u v→
      (G.induce {z|z∉p.support}).Connected := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v p hlen hp
      have hmin:∀ {a b} (r:G.Walk a b),r.length = G.dist a b → r.length < p.length →
          (G.induce {z|z∉r.support}).Connected := by
        intro a b r hr hrl
        exact ih r.length (by omega) r rfl hr
      by_contra hbad
      by_cases hL:2≤p.length
      · exact minimum_bad_geodesic_cannot_have_central_matching_endpoints G F M hdecomp hreg
          hg φ hinv hmate hunique hMF hnonfull p hp hL hmin hbad
      have hle:p.length≤1 := by omega
      cases p with
      | nil =>
        apply hbad
        apply hsmall u {z|z∈(Walk.nil:G.Walk u u).support}
        intro z hz
        change z∈(Walk.nil:G.Walk u u).support at hz
        exact Or.inl (by simpa only [Walk.support_nil,List.mem_singleton] using hz)
      | @cons u a v hua q =>
        cases q with
        | nil =>
          have hTail:(G.induce {z|z∉(Walk.nil:G.Walk v v).support}).Connected :=
            hmin Walk.nil (by simp) (by simp)
          have hMua:=first_edge_matching_of_failed_geodesic_deletion G F M hdecomp (hreg u)
            (φ u) (hmate u) (hunique u) (hMF u) 2 (by omega) (by omega)
            (hnonfull u) hua Walk.nil hp hTail hbad
          have ha:v=φ u := hunique u v hMua
          apply hbad
          apply hsmall u {z|z∈(Walk.nil.cons hua).support}
          intro z hz
          change z∈(Walk.nil.cons hua).support at hz
          simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with hz|hz
          · exact Or.inl hz
          · exact Or.inr (hz.trans ha)
        | cons h q => simp only [Walk.length_cons] at hle; omega
  intro u v p _ hp
  exact all p.length p rfl hp

#print axioms hasGeodesicDeletion_of_central_matching_square_links
end GillibertGeodesicDeletion