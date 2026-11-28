import MinimumFactorPathComparison
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Two actual factor paths in distinct components, joined by two ambient
edges, cannot form a short mixed detour when F contains every minimum cycle. -/
theorem distinct_factor_components_two_ports_length_bound
    {V : Type*} (G F : SimpleGraph V) (hFG : F ≤ G) (hmin : minimumCycleFactor G ≤ F)
    {x y x' y' : V} (p : F.Walk x y) (q : F.Walk x' y')
    (hp : p.IsPath) (hq : q.IsPath) (hxy : x ≠ y)
    (hcomp : ¬ F.Reachable x x') (hx : G.Adj x x') (hy : G.Adj y' y) :
    G.girth < p.length + q.length + 2 := by
  let ι : F →g G := {toFun := id, map_rel' := fun h => hFG h}
  have memreach {a b z : V} (s : F.Walk a b) (hz : z ∈ s.support) : F.Reachable a z := by
    obtain ⟨i,hi,_⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact ⟨(s.take i).copy rfl hi⟩
  have hxq : x ∉ q.support := by
    intro hh
    exact hcomp (memreach q hh).symm
  have hyq : y ∉ q.support := by
    intro hh
    exact hcomp ((show F.Reachable x y from ⟨p⟩).trans (memreach q hh).symm)
  have hxp : x' ∉ p.support := by
    intro hh
    exact hcomp (memreach p hh)
  have hxqm : x ∉ (q.map ι).support := by simpa [Walk.support_map,ι] using hxq
  have hyqm : y ∉ (q.map ι).support := by simpa [Walk.support_map,ι] using hyq
  let R : G.Walk x y := ((q.map ι).cons hx).concat hy
  have hRp : R.IsPath := by
    apply (Walk.concat_isPath_iff hy).mpr
    refine ⟨(Walk.cons_isPath_iff hx _).mpr ⟨hq.map (by intro a b h; exact h),hxqm⟩,?_⟩
    simpa only [Walk.support_cons,List.mem_cons,not_or] using And.intro hxy.symm hyqm
  have hPp : (p.map ι).IsPath := hp.map (by intro a b h; exact h)
  have hne : R ≠ p.map ι := by
    intro hh
    have hm : x' ∈ R.support := by simp [R,ι]
    rw [hh] at hm
    exact hxp (by simpa [Walk.support_map,ι] using hm)
  by_contra hh
  have hlen : R.length + (p.map ι).length ≤ G.girth := by
    simp only [R,Walk.length_concat,Walk.length_cons,Walk.length_map]
    omega
  have hF := short_distinct_paths_use_minimum_factor G R (p.map ι) hRp hPp hne hlen
  have he : s(x,x') ∈ R.edges := by simp [R,Walk.edges_concat]
  have hAdj : F.Adj x x' := hmin (hF _ he)
  exact hcomp hAdj.reachable

theorem distinct_factor_components_two_ports_half_girth_bound
    {V : Type*} (G F : SimpleGraph V) (hFG : F ≤ G) (hmin : minimumCycleFactor G ≤ F)
    {x y x' y' : V} (p : F.Walk x y) (q : F.Walk x' y')
    (hp : p.IsPath) (hq : q.IsPath) (hxy : x ≠ y)
    (hcomp : ¬ F.Reachable x x') (hx : G.Adj x x') (hy : G.Adj y' y)
    (r : ℕ) (hg : G.girth = 2*r) (hqlen : q.length ≤ r) : r-1 ≤ p.length := by
  have hh := distinct_factor_components_two_ports_length_bound G F hFG hmin p q hp hq hxy hcomp hx hy
  omega

#print axioms distinct_factor_components_two_ports_length_bound
#print axioms distinct_factor_components_two_ports_half_girth_bound
end GillibertGeodesicDeletion
