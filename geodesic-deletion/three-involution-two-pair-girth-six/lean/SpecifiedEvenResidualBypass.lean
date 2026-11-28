import EvenNonFullCycleAvoidance

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The residual endpoints are specified by an ACTUAL supplied minimum
cycle. Their avoidance of the entire geodesic is derived here. -/
theorem specified_minimum_even_cycle_residual_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w y z : V}
    (hdeg : G.degree v=3) (r : ℕ) (hr : 2 ≤ r) (hg : G.girth=2*r)
    (hnotfull : ¬ (∀ a b, G.Adj v a → G.Adj v b → a≠b → MinimumCyclePair G v a b))
    (hua : G.Adj u v) (q : G.Walk v w)
    (hp : (q.cons hua).length=G.dist u w)
    (huy : G.Adj u y) (R : G.Walk y z)
    (hz : G.Adj v z) (hza : z≠q.getVert 1)
    (hc : (((R.cons huy).cons hua.symm).concat hz.symm).IsCycle)
    (hcyclelen : (((R.cons huy).cons hua.symm).concat hz.symm).length=2*r) :
    ∃ hy : y∉(q.cons hua).support, ∃ hz : z∉(q.cons hua).support,
      (G.induce {s | s∉(q.cons hua).support}).Reachable ⟨y,hy⟩ ⟨z,hz⟩ := by
  classical
  let C : G.Walk v v := ((R.cons huy).cons hua.symm).concat hz.symm
  have hclen : C.length = 2*r := hcyclelen
  have hCycle : C.IsCycle := hc
  have htail : ((R.cons huy).concat hz.symm).IsPath := by
    simpa [C,Walk.concat_cons] using hCycle.isPath_tail
  have hpath : (R.cons huy).IsPath := ((Walk.concat_isPath_iff hz.symm).mp htail).1
  have hvR : v ∉ R.support := by
    have hh := ((Walk.concat_isPath_iff hz.symm).mp htail).2
    intro hm
    exact hh (by simp [hm])
  have huR : u ∉ R.support := ((Walk.cons_isPath_iff huy R).mp hpath).2
  have hRC : ∀ s ∈ R.support, s ∈ C.support := by
    intro s hs
    simp [C,hs]
  have hqgeo := SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons hua)
  have huq : u ∉ q.support :=
    ((Walk.cons_isPath_iff hua q).mp ((q.cons hua).isPath_of_length_eq_dist hp)).2
  have hRq : ∀ s ∈ R.support, s ∉ q.support := by
    intro s hs hm
    obtain ⟨i,hi,hiq⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    by_cases hi0 : i = 0
    · apply hvR
      have hh : q.getVert i ∈ R.support := hi.symm ▸ hs
      simpa only [hi0,Walk.getVert_zero] using hh
    have hfirstadj : G.Adj v (q.getVert 1) := by
      simpa using q.adj_getVert_succ (by omega : 0 < q.length)
    have hfirst : q.getVert 1 ∉ C.support := by
      intro hmem
      have hports := neighbour_on_minimum_even_cycle C hCycle r hclen
        (hclen.trans hg.symm) hfirstadj hmem
      have hCfirst : C.getVert 1 = u := by simp [C,Walk.concat_cons]
      have hClast : C.reverse.getVert 1 = z := by
        simp only [C,Walk.reverse_concat,Walk.getVert_cons_succ,Walk.getVert_zero]
      rcases hports with he | he
      · exact huq (by rw [← hCfirst,← he]; exact q.getVert_mem_support 1)
      · exact hza (he.trans hClast).symm
    have havoid := minimum_even_cycle_geodesic_avoids_nonfull_source G hdeg r hr hg hnotfull
      C hCycle hclen q hqgeo hfirst
    exact havoid i (by omega) hiq (hi.symm ▸ hRC s hs)
  have hsurvive : ∀ s ∈ R.support, s ∉ (q.cons hua).support := by
    intro s hs
    simp only [Walk.support_cons,List.mem_cons,not_or]
    exact ⟨fun he => huR (he ▸ hs),hRq s hs⟩
  refine ⟨hsurvive y R.start_mem_support,hsurvive z R.end_mem_support,?_⟩
  exact ⟨R.induce {s | s ∉ (q.cons hua).support} hsurvive⟩

#print axioms specified_minimum_even_cycle_residual_bypass
end GillibertGeodesicDeletion
