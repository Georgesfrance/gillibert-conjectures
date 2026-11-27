import EndpointMatchingRestriction
import TwoRegularCycleSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem factor_neighbour_on_geodesic_eq_first
    {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hz : G.Adj u z) (hm : z ∈ p.support) : z = p.getVert 1 := by
  obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hd := geodesic_dist_getVert p hp 0 i (by omega) hile
  have hdist : G.dist u z = i := by
    simpa [hi,Nat.dist_eq_sub_of_le (Nat.zero_le i)] using hd
  have hi1 : i = 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz] at hdist; omega
  simpa [hi1] using hi.symm

/-- If the two factor neighbours form a minimum-cycle pair at a
nonfull-link source, a failed deletion must begin along the factor. -/
theorem first_edge_factor_of_failed_geodesic_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hFG : F ≤ G) (hFdeg : ∀ x, F.degree x = 2)
    {u a v : V} (hdeg : G.degree u = 3)
    (hFF : ∀ s t, F.Adj u s → F.Adj u t → s ≠ t → MinimumCyclePair G u s t)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (hnotfull : ¬ (∀ x y, G.Adj u x → G.Adj u y → x ≠ y → MinimumCyclePair G u x y))
    (hua : G.Adj u a) (q : G.Walk a v)
    (hp : (q.cons hua).length = G.dist u v)
    (hTail : (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ (q.cons hua).support}).Connected) : F.Adj u a := by
  classical
  by_contra hna
  let p := q.cons hua
  obtain ⟨c,hc⟩ := exists_cycle_at_of_degree_two F hFdeg u
  obtain ⟨s,t,hus,hut,d,hst,_⟩ := even_cycle_two_arc_decomposition c hc
  have hsa : s ≠ a := by intro he; exact hna (he ▸ hus)
  have hta : t ≠ a := by intro he; exact hna (he ▸ hut)
  obtain ⟨m,_,hms,hmt,hall⟩ := even_third_neighbour_of_degree_three
    G u s t hdeg (hFG hus) (hFG hut) hst
  have ham : a = m := by
    rcases hall a hua with he | he | he
    · exact False.elim (hsa he.symm)
    · exact False.elim (hta he.symm)
    · exact he
  have hsout : s ∉ p.support := by
    intro hs
    have he := factor_neighbour_on_geodesic_eq_first p hp (hFG hus) hs
    exact hsa (by simpa [p] using he)
  have htout : t ∉ p.support := by
    intro ht
    have he := factor_neighbour_on_geodesic_eq_first p hp (hFG hut) ht
    exact hta (by simpa [p] using he)
  have hreach := minimum_even_cycle_pair_bypass_of_nonfull_source_link G hdeg r hr hg
    hnotfull p hp (hFG hus) (hFG hut) (hFF s t hus hut hst) hsout htout
  have hlocal : ∀ y : {z | z ∉ p.support}, G.Adj u y.val →
      (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ y := by
    intro y hy
    rcases hall y.val hy with he | he | he
    · have he' : y = ⟨s,hsout⟩ := Subtype.ext he
      rw [he']
    · have he' : y = ⟨t,htout⟩ := Subtype.ext he
      rw [he']
      exact hreach
    · exact False.elim (y.property ((he.trans ham.symm) ▸ (by simp [p])))
  have hu : u ∉ q.support :=
    ((Walk.cons_isPath_iff hua q).mp (p.isPath_of_length_eq_dist hp)).2
  have he : insert u {z | z ∉ p.support} = {z | z ∉ q.support} := by
    ext z
    simp only [Set.mem_insert_iff,Set.mem_ofPred,p,Walk.support_cons,List.mem_cons,not_or]
    constructor
    · rintro (rfl | ⟨_,hz⟩)
      · exact hu
      · exact hz
    · intro hz
      by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr ⟨hzu,hz⟩
  apply hbad
  apply connected_induce_of_insert_bypass G {z | z ∉ p.support} u
    (by simp [p]) ?_ ⟨s,hsout⟩ hlocal
  rw [he]
  exact hTail

#print axioms first_edge_factor_of_failed_geodesic_deletion
end GillibertGeodesicDeletion
