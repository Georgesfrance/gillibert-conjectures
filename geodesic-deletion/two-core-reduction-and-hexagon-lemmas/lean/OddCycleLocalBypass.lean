import OddGirthBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A minimum odd cycle through a surviving neighbour pair supplies a
local bypass without any assumption on other neighbour pairs. -/
theorem minimum_odd_cycle_neighbour_bypass
    {V : Type*} {G : SimpleGraph V} {u v s t : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (r : ℕ) (q : G.Walk s t)
    (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = 2*r+1)
    (hmin : ((q.cons hus).concat hut.symm).length = G.girth) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  let c := (q.cons hus).concat hut.symm
  have htail : (q.concat hut.symm).IsPath := by
    simpa [c,Walk.concat_cons] using hc.isPath_tail
  have huq : u ∉ q.support := (Walk.concat_isPath_iff hut.symm).mp htail |>.2
  have hsub : q.IsSubwalk c := (q.isSubwalk_cons hus).concat hut.symm
  have havoid : ∀ z ∈ q.support, z ∉ p.support := by
    intro z hz hzp
    by_cases hzero : p.length = 0
    · have hsup : p.support = [u] :=
        Walk.nil_iff_support_eq.mp (Walk.length_eq_zero_iff.mp hzero)
      have hzu : z = u := List.mem_singleton.mp (hsup ▸ hzp)
      exact huq (hzu ▸ hz)
    · have hfirst : p.getVert 1 ∉ c.support := by
        intro hm
        have hadj : G.Adj u (p.getVert 1) := by
          simpa using p.adj_getVert_succ (by omega : 0 < p.length)
        have hh := neighbour_on_minimum_odd_cycle c hc r hlen hmin hadj hm
        have hcs : c.getVert 1 = s := by simp [c,Walk.concat_cons]
        have hct : c.reverse.getVert 1 = t := by
          simp only [c,Walk.reverse_concat,Walk.getVert_cons_succ,Walk.getVert_zero]
        rcases hh with he | he
        · exact hsout ((he.trans hcs) ▸ p.getVert_mem_support 1)
        · exact htout ((he.trans hct) ▸ p.getVert_mem_support 1)
      obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      have hipos : 1 ≤ i := by
        by_contra hh
        have hi0 : i = 0 := by omega
        have hzu : z = u := by simpa [hi0] using hi.symm
        exact huq (hzu ▸ hz)
      apply geodesic_no_return_to_short_radius_set {z | z ∈ c.support} r
        (by omega) ?_ p hp hfirst i hipos hile
      · change p.getVert i ∈ c.support
        rw [hi]
        exact hsub.support_subset hz
      · intro w hw
        obtain ⟨a,ha,har,haC,_⟩ := odd_cycle_short_route c hc r hlen hw
        exact ⟨a,ha,har,haC⟩
  exact ⟨q.induce {z | z ∉ p.support} havoid⟩

#print axioms minimum_odd_cycle_neighbour_bypass
end GillibertGeodesicDeletion
