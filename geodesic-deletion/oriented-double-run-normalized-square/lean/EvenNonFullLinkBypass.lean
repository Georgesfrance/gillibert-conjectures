import MinimumCycleSourceBranches
import EvenGirthRigidity
import MixedCycleTheta
import ThetaSelectedGraph
import MinimumCyclePairSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem minimumCyclePair_of_equal_arms
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (a b : G.Walk u z) (ha : a.length = r) (hb : b.length = r)
    (hc : (a.append b.reverse).IsCycle) : MinimumCyclePair G u a.snd b.snd := by
  have han : ¬ a.Nil := by rw [← Walk.length_eq_zero_iff,ha]; omega
  have hbn : ¬ b.Nil := by rw [← Walk.length_eq_zero_iff,hb]; omega
  have hap : a.IsPath := hc.isPath_of_append_left (by simpa using hbn)
  have hbp : b.IsPath := by simpa using (hc.isPath_of_append_right han).reverse
  have hN : (a.append b.reverse).toSubgraph.neighborSet u = {a.snd,b.snd} := by
    rw [Walk.toSubgraph_append,Walk.toSubgraph_reverse,Subgraph.neighborSet_sup,
      hap.neighborSet_toSubgraph_startpoint han,hbp.neighborSet_toSubgraph_startpoint hbn]
    ext x
    simp [or_comm]
  have hne : a.snd ≠ b.snd := by
    intro he
    have hh := hc.ncard_neighborSet_toSubgraph_eq_two (a.append b.reverse).start_mem_support
    rw [hN,he] at hh
    simp at hh
  exact ⟨hne,a.append b.reverse,hc,by simp [ha,hb,hg,two_mul],hN⟩

/-- Failure of an even-girth bypass forces the source link to be full.
Only cubicity at the source is used; there is no symmetry hypothesis. -/
theorem even_no_bypass_forces_all_minimum_pairs_at_source
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v s t : V} (hdeg : G.degree u = 3)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hmin : ((q.cons hus).concat hut.symm).length = G.girth) :
    ∀ a b, G.Adj u a → G.Adj u b → a ≠ b → MinimumCyclePair G u a b := by
  have hlen : ((q.cons hus).concat hut.symm).length = 2*r := hmin.trans hg
  obtain ⟨hrp,hanti,havoid⟩ := minimum_even_cycle_antipode_of_no_bypass
    p hp hus hut hsout htout hno q hc r hlen hmin
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := antipodal_prefix_supplies_three_equal_arms
    r hr ((q.cons hus).concat hut.symm) hc hlen p hp hrp hanti havoid
  have hN := thetaSpanningGraph_neighborSet_start r hr a b c ha hb hc' hab hac
  have hfull := thetaSpanningGraph_neighborSet_start_eq_ambient r hr a b c
    ha hb hc' hab hac hbc hdeg
  have hall : ∀ x, G.Adj u x → x=a.snd ∨ x=b.snd ∨ x=c.snd := by
    intro x hx
    have hm : x ∈ (thetaSpanningGraph a b c).neighborSet u := by rw [hfull]; exact hx
    simpa only [hN,Set.mem_insert_iff,Set.mem_singleton_iff] using hm
  exact all_minimum_pairs_at_of_three_pairs G u a.snd b.snd c.snd hall
    (minimumCyclePair_of_equal_arms r hr hg a b ha hb hab)
    (minimumCyclePair_of_equal_arms r hr hg a c ha hc' hac)
    (minimumCyclePair_of_equal_arms r hr hg b c hb hc' hbc)

/-- Every surviving minimum-cycle pair at a cubic nonfull-link source
can be bypassed in even girth, including girth four. -/
theorem minimum_even_cycle_pair_bypass_of_nonfull_source_link
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v s t : V} (hdeg : G.degree u = 3)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (hnotfull : ¬ (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → MinimumCyclePair G u a b))
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hpair : MinimumCyclePair G u s t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  obtain ⟨q,hc,hmin⟩ := minimumCyclePair_supplies_path G u s t hus hut hpair
  exact hnotfull (even_no_bypass_forces_all_minimum_pairs_at_source G hdeg r hr hg
    p hp hus hut hsout htout hno q hc hmin)

#print axioms even_no_bypass_forces_all_minimum_pairs_at_source
#print axioms minimum_even_cycle_pair_bypass_of_nonfull_source_link
end GillibertGeodesicDeletion
